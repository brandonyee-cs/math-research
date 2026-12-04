#!/usr/bin/env python3
"""Adaptive cube-and-conquer driver for the 5R3E CNF (onehot encoding).

  cube.py BASE.cnf MAP.json WORKDIR [--k0 6] [--tlim 900] [--jobs 10] [--lrat]
          [--heur] [--jump 1]

A cube is a partial assignment view -> symbol, stored as a list of [view, symbol] pairs in the order
the views were fixed. Cubes are nodes of a tree: splitting node c on views w1..wj (all unfixed in c)
gives the 3^j children c + (w1,s1) + ... + (wj,sj). Because every view has an at-least-one clause
(OR_s x[v,s]), the children of a node cover it, so the leaves of the tree cover all assignments.
Each leaf is solved as BASE + unit clauses x[v,s] (one per fixed view).

Split views: by default the next view in map order (view id = depth), which is what the first run
used; with --heur, views chosen by split_heur.next_views. A cube that times out is split on --jump
views at once. (Splitting is a pure search choice; soundness is checked by cover_check.py.)

Journal WORKDIR/journal.jsonl, one line per finished node:
  {"cube": [[v, s], ...], "result": "UNSAT"|"SAT"|"SPLIT", "secs": t, "split": [w1, ...]}
("split" present for SPLIT nodes; absent in lines from the first run, where it was [len(cube)]).
Restart: the tree is rebuilt from the journal; every unjournalled child of a SPLIT node, and every
unjournalled node of depth k0 not under a closed node, is queued.
"""
import argparse, itertools, json, os, subprocess, sys, time, glob
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait

ap = argparse.ArgumentParser()
ap.add_argument('base'); ap.add_argument('map'); ap.add_argument('work')
ap.add_argument('--k0', type=int, default=6)
ap.add_argument('--tlim', type=int, default=900)
ap.add_argument('--jobs', type=int, default=10)
ap.add_argument('--lrat', action='store_true')
ap.add_argument('--heur', action='store_true')
ap.add_argument('--jump', type=int, default=1)
a = ap.parse_args()

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from split_heur import next_views

CAD = sorted(glob.glob(os.path.expanduser('~/.elan/toolchains/*/bin/cadical')))[0]
m = json.load(open(a.map))
X = m['X']
NS = m['symbols']
os.makedirs(os.path.join(a.work, 'proofs'), exist_ok=True)
os.makedirs(os.path.join(a.work, 'tmp'), exist_ok=True)
with open(a.base) as f:
    header = f.readline().split()
    body = f.read()
nv, nc = int(header[2]), int(header[3])
jpath = os.path.join(a.work, 'journal.jsonl')
done = {}
if os.path.exists(jpath):
    for line in open(jpath):
        r = json.loads(line)
        c = tuple(map(tuple, r['cube']))
        done[c] = (r['result'], r.get('split', [len(c)]))


def name(cube):
    """file name of a cube; old-style 'c<symbols>' when the views are 0,1,..,d-1 in order."""
    if all(v == i for i, (v, _) in enumerate(cube)):
        return 'c' + ''.join('%d' % s for _, s in cube) if cube else 'root'
    return 'h' + '_'.join('%dx%d' % (v, s) for v, s in cube)


def solve(cube):
    nm = name(cube)
    cnf = os.path.join(a.work, 'tmp', nm + '.cnf')
    with open(cnf, 'w') as f:
        f.write('p cnf %d %d\n' % (nv, nc + len(cube)))
        f.write(body)
        for v, s in cube:
            f.write('%d 0\n' % X[v][s])
    proof = os.path.join(a.work, 'proofs', nm + '.lrat')
    cmd = [CAD, '-q', '-t', str(a.tlim)]
    cmd += (['--lrat=true', '--binary=false', cnf, proof] if a.lrat else [cnf])
    t0 = time.time()
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    dt = time.time() - t0
    os.remove(cnf)
    if p.returncode == 20:
        res = 'UNSAT'
        if a.lrat:
            subprocess.run(['zstd', '-q', '-3', '--rm', '-f', proof], check=True)
    elif p.returncode == 10:
        res = 'SAT'
        open(os.path.join(a.work, nm + '.model'), 'w').write(p.stdout)
    else:
        res = 'SPLIT'
        if os.path.exists(proof):
            os.remove(proof)
    return cube, res, dt


def split_views(cube, j):
    if a.heur:
        return next_views(cube, j, a.map)
    fixed = {v for v, _ in cube}
    return [v for v in range(len(X)) if v not in fixed][:j]


def children(cube, views):
    return [cube + tuple(zip(views, ss)) for ss in itertools.product(range(NS), repeat=len(views))]


# rebuild the frontier from the journal
queue = []
stack = [()]
while stack:
    c = stack.pop()
    if c in done:
        res, sv = done[c]
        if res == 'SPLIT':
            stack.extend(children(c, sv))
        continue                      # UNSAT / SAT: closed
    if len(c) < a.k0:
        stack.extend(children(c, split_views(c, 1)))
    else:
        queue.append(c)
queue.sort()
print('base vars=%d clauses=%d; %d cubes queued (%d journalled), heur=%s jump=%d tlim=%d'
      % (nv, nc, len(queue), len(done), a.heur, a.jump, a.tlim), flush=True)

found_sat = False
counts = {'UNSAT': 0, 'SAT': 0, 'SPLIT': 0}
with ThreadPoolExecutor(a.jobs) as ex, open(jpath, 'a') as J:
    running = set()
    while (queue or running) and not found_sat:
        while queue and len(running) < a.jobs:
            running.add(ex.submit(solve, queue.pop(0)))
        fin, running = wait(running, return_when=FIRST_COMPLETED)
        for fu in fin:
            cube, res, dt = fu.result()
            counts[res] += 1
            rec = {'cube': [list(t) for t in cube], 'result': res, 'secs': round(dt, 2)}
            if res == 'SPLIT':
                sv = split_views(cube, a.jump)
                rec['split'] = sv
                queue.extend(children(cube, sv))
            J.write(json.dumps(rec) + '\n')
            J.flush()
            if res == 'SAT':
                found_sat = True
                print('SAT in cube %s' % name(cube), flush=True)
            if sum(counts.values()) % 50 == 0 or res != 'UNSAT':
                print('%s %s %.0fs | totals %s | queue %d' % (name(cube), res, dt, counts, len(queue)),
                      flush=True)
    if found_sat:
        for fu in running:
            fu.cancel()
print('FINISHED', counts, 'SAT' if found_sat else ('ALL-UNSAT' if not queue else 'INCOMPLETE'),
      flush=True)
