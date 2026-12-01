"""True (direct-kernel) 4-point log cross-ratio on slice points vs KB sample points: sharper LOWER estimate of Delta.
NUMERIC.  static (pi/2,pi/2) unless argv given."""
import numpy as np, sys, json, time
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_cert_2026_12_01')
import svd_sup as SS, fastphi as FP
from two_step_birkhoff import logcr_max
th = tuple(json.loads(sys.argv[1])) if len(sys.argv) > 1 else (np.pi / 2, np.pi / 2)
traj = [(th, None)] * 7; ops = SS.C_ops(traj)
from scipy.sparse.linalg import LinearOperator, svds
A = LinearOperator((SS.n, SS.n), matvec=lambda v: SS.apply(ops, v), rmatvec=lambda v: SS.apply(ops, v, True), dtype=complex)
U, s, Vh = svds(A, k=30, tol=1e-9); o = np.argsort(-s); s, U = s[o], U[:, o]
g = SS.make_g(s, U); S = SS.slice_pts(24); gs = g(S)
pick = list(np.argsort(-gs)[:60]) + list(np.random.default_rng(3).choice(len(S), 60, replace=False))
pts = [S[i].reshape(4, 4) for i in pick] + [np.array(x) for x in SS.KB.points(60)]
pts = [p / np.linalg.norm(p, axis=1)[:, None] for p in pts]
t = time.time(); B = SS.KB.kernel(traj, pts, pts); print('kernel min', B.min(), f'{time.time()-t:.0f}s')
if B.min() > 0:
    L = np.log(B); D, arg = logcr_max(L); print('direct-kernel sampled Delta >=', D, 'slice-only', logcr_max(L[:120, :120])[0], 'KB-only', logcr_max(L[120:, 120:])[0])
gd = np.array([B[i, i] for i in range(len(pts))])
print('slice max g (24^3 grid):', gs.max())
SS.res('end')
