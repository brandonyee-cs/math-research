#!/usr/bin/env python3
"""check_proofs.py BASE.cnf MAP.json WORKDIR [--jobs 2]

For every UNSAT leaf in WORKDIR/journal.jsonl not yet in WORKDIR/proofcheck.jsonl: rebuild the
cube CNF (BASE with header clause count + k, then the k unit clauses x[v,s] in cube order), decompress
WORKDIR/proofs/<name>.lrat.zst, and check it with BOTH
  cake_lpr  (~/checkers/cake_lpr, CakeML-verified; it exits 0 even on failure, so success is the
             exact stdout line 's VERIFIED UNSAT')
  lrat-check (~/checkers/drat-trim; success = exit 0 and a 'c VERIFIED' line).
A leaf counts as checked only if both succeed. Results appended to WORKDIR/proofcheck.jsonl.
BASE's sha256 must match WORKDIR/BASE.sha256.
"""
import argparse, hashlib, json, os, subprocess, tempfile
from concurrent.futures import ThreadPoolExecutor

ap = argparse.ArgumentParser()
ap.add_argument('base'); ap.add_argument('map'); ap.add_argument('work')
ap.add_argument('--jobs', type=int, default=2)
a = ap.parse_args()
CAKE = os.path.expanduser('~/checkers/cake_lpr/cake_lpr')
LRC = os.path.expanduser('~/checkers/drat-trim/lrat-check')

h = hashlib.sha256(open(a.base, 'rb').read()).hexdigest()
assert h == open(os.path.join(a.work, 'BASE.sha256')).read().split()[0], 'BASE hash mismatch'
X = json.load(open(a.map))['X']
raw = open(a.base).read()
first, body = raw.split('\n', 1)
_, _, nv, nc = first.split()
tmpdir = os.path.join(a.work, 'tmp')
os.makedirs(tmpdir, exist_ok=True)

leaves = [json.loads(l)['cube'] for l in open(os.path.join(a.work, 'journal.jsonl'))
          if json.loads(l)['result'] == 'UNSAT']
pc = os.path.join(a.work, 'proofcheck.jsonl')
seen = set()
if os.path.exists(pc):
    seen = {tuple(map(tuple, json.loads(l)['cube'])) for l in open(pc) if json.loads(l)['ok']}
todo = [c for c in leaves if tuple(map(tuple, c)) not in seen]


def check(cube):
    if all(v == i for i, (v, _) in enumerate(cube)):          # naming rule of cube.py
        nm = 'c' + ''.join(str(s) for _, s in cube)
    else:
        nm = 'h' + '_'.join('%dx%d' % (v, s) for v, s in cube)
    fd, cnf = tempfile.mkstemp(suffix='.cnf', dir=tmpdir)
    with os.fdopen(fd, 'w') as f:
        f.write('p cnf %s %d\n' % (nv, int(nc) + len(cube)))
        f.write(body)
        for v, s in cube:
            f.write('%d 0\n' % X[v][s])
    fd, prf = tempfile.mkstemp(suffix='.lrat', dir=tmpdir)
    os.close(fd)
    subprocess.run(['zstd', '-q', '-d', '-f', '-o', prf,
                    os.path.join(a.work, 'proofs', nm + '.lrat.zst')], check=True)
    c = subprocess.run([CAKE, cnf, prf], capture_output=True, text=True)
    cake_ok = 's VERIFIED UNSAT' in c.stdout.splitlines()
    l = subprocess.run([LRC, cnf, prf], capture_output=True, text=True)
    lrc_ok = l.returncode == 0 and 'c VERIFIED' in l.stdout.splitlines()
    os.remove(cnf); os.remove(prf)
    return cube, cake_ok, lrc_ok


n_ok = n_bad = 0
with ThreadPoolExecutor(a.jobs) as ex, open(pc, 'a') as P:
    for cube, ck, lk in ex.map(check, todo):
        ok = ck and lk
        n_ok += ok; n_bad += not ok
        P.write(json.dumps({'cube': cube, 'cake_lpr': ck, 'lrat_check': lk, 'ok': ok}) + '\n')
        P.flush()
        if not ok:
            print('FAILED', cube, ck, lk, flush=True)
print('checked %d: ok %d, failed %d (previously ok: %d)' % (len(todo), n_ok, n_bad, len(seen)))
