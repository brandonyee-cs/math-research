"""Combine the checker logs of all parts: every part must end with CHECK OK and exit codes 0,
and every subtree a part skipped (SKIP line) must be checked in full by some part (FULL line)."""
import sys, glob, re
d = sys.argv[1]
logs = sorted(glob.glob(d + "/check_*.log"))
skip, full, bad = set(), {}, []
nodes = 0
params = set()
for f in logs:
    ok = False
    for line in open(f):
        if line.startswith("SKIP ") and line.endswith("\n"): skip.add(line.split(None, 1)[1].strip())
        elif line.startswith("FULL ") and line.endswith("\n"): full.setdefault(line.split(None, 1)[1].strip(), []).append(f)
        elif line.startswith("CHECK OK"):
            ok = True; nodes += int(re.search(r"nodes=(\d+)", line).group(1)); params.add(line.split(None, 3)[3].strip())
        elif line.startswith("prover_exit"):
            if line.split()[1] != "0" or line.split()[3] != "0": bad.append(f + ": " + line.strip())
        elif line.startswith(("CHECK FAIL", "COVER")): bad.append(f + ": " + line.strip())
    if not ok: bad.append(f + ": no CHECK OK line")
missing = skip - set(full)
if len(params) != 1: bad.append("parts disagree on parameters: %s" % params)
print(f"parts {len(logs)}, checked nodes {nodes}, FULL paths {len(full)}, SKIP paths {len(skip)}, "
      f"SKIP without FULL {len(missing)}, problems {len(bad)}")
for b in bad[:20]: print("  " + b)
for m in sorted(missing)[:20]: print("  missing " + m)
print("parameters:", *params)
print("ALL PARTS VERIFIED" if logs and not bad and not missing else "NOT VERIFIED")
