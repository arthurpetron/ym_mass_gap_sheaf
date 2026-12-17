"""A159 (a160_basis.py): C1+ analogue of the a122_dft1d.py 'basis' stage: E = eigenbasis of the equal-weight average of the four psi = pi/2 C1+ corners
A_c = G_c + sym(L_c), c in {10, 20, 11, 21} (t0 = 3pi/4 + pi/64 / + pi/32, t1 = 0 / pi/64), with the A157 all-ADMM witnesses (/tmp/ym35/a158/best), rank r = #{w < 5e-5}
(a116_lib.basis, unchanged).  Writes /tmp/ym35/a160/E.bin (float64 n x n) and E.json.  rigorous* (float64) basis (only its orthogonality enters A147 via the orth stage).  U(1)-false."""
import numpy as np, os, sys, json
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a116_lib import basis, S0, S1, S3
W = '/tmp/ym35/a158/best'; SC = '/tmp/ym35/a160'; os.makedirs(SC, exist_ok=True)
C = {'10': (f'{S0}/G_10.bin', f'{W}/w100.bin', 1.0), '20': (f'{S1}/G_20.bin', f'{W}/w200.bin', 1.0), '11': (f'{S0}/G_11.bin', f'{W}/w11_0.bin', 1.0), '21': (f'{S3}/G21.bin', f'{W}/w21_0.bin', 1.0)}
E, r = basis(C); np.ascontiguousarray(E).tofile(f'{SC}/E.bin')
json.dump(dict(rank=r, corners={k: [v[0], os.path.realpath(v[1])] for k, v in C.items()}, orth_dev=float(np.abs(E.T @ E - np.eye(E.shape[0])).max())), open(f'{SC}/E.json', 'w'))
print('basis rank', r, flush=True)

