"""A162: check rebuilt k12 psi-cache (3pi/4+pi/64, pi/32) against stored A117 Gt12 transported matrices and A111 G_12. U(1)-false."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a114_lib import *
import json
o = {}
for j in (0, 1, 2, 4, 6, 8):
    dl = j * PI / 16; T = Gt('/tmp/ym35/a162/k12', dl); R = ld(f'/tmp/ym35/a117/Gt12_{dl:+.6f}.bin')
    o[str(j)] = float(np.abs(T - R).max()); del T, R
G = Gp('/tmp/ym35/a162/k12', PI / 2); o['j0_vs_a111_G12'] = float(np.abs(G - ld('/tmp/ym35/a111/G_12.bin')).max())
json.dump(o, open('a162_gtchk.json', 'w'), indent=1); print(o)
