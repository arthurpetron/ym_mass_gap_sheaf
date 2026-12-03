import numpy as np, sys, time, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from famsdp import *
th = (np.pi / 2, np.pi / 2); K = Kern([th] * 7, cut=1e-7); W, sig = mode_tensor(K, 1.0); tail = (K.cut + 1e-8) * K.NORM2
F = Fam(['free', 'free', 'circ']); GN, GD = family_G(W, sig, tail, {2: slice_q(0.0)}, [3], [0, 1]); del W
cN, cD = F.lin(GN), F.lin(GD)
A = sp.vstack([sp.csr_matrix(cD[None, :]), F.Apsd]).tocsc(); b = np.zeros(A.shape[0]); b[0] = 1
for ls in [scs.LinearSolver.CPU_INDIRECT]:
    t = time.time(); sol = scs.SCS(dict(A=A, b=b, c=-cN), dict(z=1, s=F.cones), eps_abs=1e-5, eps_rel=1e-5, verbose=True, max_iters=3000, linear_solver=ls, acceleration_lookback=20).solve()
    print('sup', -sol['info']['pobj'], sol['info']['status'], sol['info']['iter'], time.time() - t, flush=True)
res('end')
