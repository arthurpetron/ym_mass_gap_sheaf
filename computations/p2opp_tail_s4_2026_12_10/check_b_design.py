"""Float re-check of a b-knot design at finer N (usage: check_b_design.py S km sgn N knots(comma) gammas(comma)). NUMERIC (design aid only)."""
import numpy as np, sys
src = open('design_b_block.py').read().split('lo=float')[0].replace("N=int(sys.argv[6]) if len(sys.argv)>6 else 2048", "N=int(sys.argv[4])")
exec(src)
bk = np.array([float(x) for x in sys.argv[5].split(',')])
for g in [float(x) for x in sys.argv[6].split(',')]: print(sys.argv[4], g, a0(g, bk), flush=True)
