"""A116 (a116_psivar.py): psi-variation of the transported t0/t1 curvature across the fundamental psi-domain [pi/2, pi] (NUMERIC curvature: second differences, step pi/64;
block norms of each FD matrix Cholesky-certified by the A115 SPD lemma, rigorous* (float64) FOR THE FD MATRIX).  For psi_j = pi/2 + j pi/16, j in {0,2,4,6,8}:
  d11 = (G~(3pi/4, 0) + G~(3pi/4, pi/32; psi_j) - 2 G~(3pi/4, pi/64; psi_j)) / s^2     (centre t1 = pi/64, t0 = 3pi/4)
  d00 = (G~(3pi/4, pi/64; psi_j) + G~(3pi/4 + pi/32, pi/64; psi_j) - 2 G~(3pi/4 + pi/64, pi/64; psi_j)) / s^2   (centre t0 = 3pi/4 + pi/64, t1 = pi/64)
(t1 = 0 rows psi-independent in the transported frame, Thm J), projected into the per-psi common P/Q basis of the 4 corners {(3pi/4,0), (3pi/4+pi/64,0), (3pi/4,pi/64;psi_j), (3pi/4+pi/64,pi/64;psi_j)}
(weights 2,2,1,1, P = span{w < 5e-5}, as a115_cell.py).  U(1)-false."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a116_lib import *
out = dict(psi={}); 
for j in (0, 2, 4, 6, 8):
    C = {'000': (f'{S0}/G_00.bin', f'{S0}/n00/L.bin', 2.0), '100': (f'{S0}/G_10.bin', N10, 2.0), '01': (gt('01', j), wit('01', j), 1.0), '11': (gt('11', j), wit('11', j), 1.0)}
    E, r = basis(C); rec = dict(psi=PI / 2 + j * PI / 16, rank=r)
    for nm, (a, b, c) in (('d11', (f'{S0}/G_00.bin', gt('02', j), gt('01', j))), ('d00', (gt('01', j), gt('21', j), gt('11', j)))):
        X = fd(a, b, c); rec[nm + '_full_fro'] = float(np.linalg.norm(X)); X = proj(X, E); rec[nm] = blk(X, r); del X; gc.collect()
    del E; gc.collect(); out['psi'][str(j)] = rec; print(j, json.dumps(rec), round(time.time() - t00), mem(), flush=True)
for nm in ('d11', 'd00'):
    for b in ('PP', 'PQ', 'QQ'):
        v = [out['psi'][str(j)][nm][b] for j in (0, 2, 4, 6, 8)]; out[f'{nm}_{b}_ratio_max_over_psi_pi2'] = max(v) / v[0]; out[f'{nm}_{b}_ratio_min_over_psi_pi2'] = min(v) / v[0]
finish(out, 'a116_psivar.json')
