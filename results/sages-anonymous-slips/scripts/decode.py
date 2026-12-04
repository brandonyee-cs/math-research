#!/usr/bin/env python3
"""decode.py MAP.json SOLVER_OUTPUT OUT_RULE.json : turn a SAT model into a check_rule.py rule file."""
import json, sys
m = json.load(open(sys.argv[1]))
val = set()
for line in open(sys.argv[2]):
    if line.startswith('v '):
        val.update(int(t) for t in line.split()[1:] if int(t) > 0)
rule = {}
for i, v in enumerate(m['views']):
    if 'X' in m:
        ss = [s for s, var in enumerate(m['X'][i]) if var in val]
        assert len(ss) == 1
        s = ss[0]
    else:
        s = sum(1 << b for b, var in enumerate(m['Y'][i]) if var in val)
        assert s < m['symbols']
    rule[','.join(str(t) for t in v)] = s + 1
json.dump({'model': m['model'], 'n_symbols': m['symbols'], 'rule': rule}, open(sys.argv[3], 'w'),
          indent=0, sort_keys=True)
print('decoded %d views' % len(rule))
