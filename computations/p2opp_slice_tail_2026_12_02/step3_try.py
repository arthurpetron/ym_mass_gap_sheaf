"""k=3 attempt: free links {0,1,2}, link 3 on slice (gauge-fixed: covers ALL x with link 3 on the slice). SCS indirect, capped. NUMERIC."""
import numpy as np, sys, json, time, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from elimk import *
import scipy.sparse as sp
th = (np.pi / 2, np.pi / 2); K = Kern([th] * 7, cut=1e-7); W, sig = mode_tensor(K, 1.0); tail = K.cut * K.NORM2
xh = np.array(json.load(open('/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01/results/lmax_c.json'))['xhat']).reshape(4, 4)
xh[:, :2] = 0; xh /= np.linalg.norm(xh, axis=1)[:, None]
GN, GD = Gmats(W, sig, tail, {3: xh[3]}, [0, 1, 2]); print('imag rel', np.abs(GN.imag).max() / np.abs(GN).max(), flush=True)
del W
t = time.time(); E = ElimK(3); print('built m', E.m, 'L', E.L, 'nnz', E.Apsd.nnz, 'secs', time.time() - t, flush=True); res('build')
cN = E.lin(GN); cD = E.lin(GD); res('lin')
A = sp.vstack([sp.csr_matrix(cD[None, :]), E.Apsd]).tocsc(); b = np.zeros(A.shape[0]); b[0] = 1
it = int(sys.argv[1]) if len(sys.argv) > 1 else 300
t = time.time()
solver = scs.SCS(dict(A=A, b=b, c=-cN), dict(z=1, s=E.cones), eps_abs=1e-6, eps_rel=1e-6, verbose=True, max_iters=it, use_indirect=True, time_limit_secs=900)
sol = solver.solve()
print('status', sol['info']['status'], 'pobj', -sol['info']['pobj'], 'dobj', -sol['info']['dobj'], 'iters', sol['info']['iter'], 'secs', time.time() - t, flush=True)
np.savez('results/step3_warm.npz', x=sol['x'], y=sol['y'], s=sol['s']); res('end')
