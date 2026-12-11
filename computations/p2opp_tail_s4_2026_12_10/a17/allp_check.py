import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
"""All-cubic model (p on all 32 steps): float constants incl. edge (1.5 kappa1) and E via block_comb_mixed with Se=Si=3."""
import json, math, subprocess
from explore_p import *
HERE = os.path.dirname(os.path.abspath(__file__))
o = json.load(open(os.path.join(HERE, 'opt_E.json'))); c = np.array(o['c'])
cs = consts(c, kaps=(1.5, 2.25, 3.0)); print(json.dumps(cs))
from mk_consts import up
v3 = max(cs['cls+3.00'], cs['cls-3.00'])
C = {"Se": "3", "Si": "3", "v": {"3": up(v3)}, "eps": {"3": up(cs['eps'])}, "epsL1": {"3": up(cs['L1'])},
     "edge": up(max(cs['cls+1.50'], cs['cls-1.50'])), "end2": up(max(cs['cls+2.25'], cs['cls-2.25'])), "v2": {"3,3": up(cs['g2'])}}
json.dump(C, open(os.path.join(HERE, 'c33_allp.json'), 'w'), indent=1); print(C)
