"""(a) static pinned spectrum of P2opp, full space and collective-singlet sectors, with sector labels (collective Casimirs)."""
import numpy as np, sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from p2opp_net import *
from scipy.sparse.linalg import LinearOperator, eigsh
P = P2(2); d = P.d; n = d ** 4
rng = np.random.default_rng(0)
# sanity: commutation of the collective rotation with M at t1 = 0 / pi, and its failure at t1 = pi/2
x = rng.normal(size=(d,) * 4)
for t1 in [0, np.pi, np.pi / 2]:
    P.setM(0, t1); a = P.rot(P.M(x), [0.7, 0.2, 0.1], 'R'); b = P.M(P.rot(x, [0.7, 0.2, 0.1], 'R'))
    print(f't1={t1:.3f}: |[M, R_coll]| / |M x| = {np.linalg.norm(a - b) / np.linalg.norm(a):.2e}', flush=True)
t = time.time(); P.setM(0, 0); P.Sop(x); print(f'matvec {time.time()-t:.2f}s', flush=True)
for t0, t1 in [(0, 0), (np.pi, np.pi), (0, np.pi), (np.pi / 2, np.pi / 2)]:
    P.setM(t0, t1); cplx = not (t0 in (0, np.pi) and t1 in (0, np.pi)); dt = complex if cplx else float
    op = LinearOperator((n, n), matvec=lambda v: P.Sop(v.reshape((d,) * 4)).ravel().astype(dt), dtype=dt)
    ev, V = eigsh(op, k=10, which='LA', tol=1e-8); o = np.argsort(-ev); ev, V = ev[o], V[:, o]
    labs = []
    for i in range(len(ev)):
        v = V[:, i].reshape((d,) * 4)
        cR = np.vdot(v, P.cas(v, 'R')).real / np.vdot(v, v).real; cL = np.vdot(v, P.cas(v, 'L')).real / np.vdot(v, v).real
        labs.append((cR, cL))
    gaps = -np.log(ev[1:] / ev[0])
    sing = [i for i in range(1, len(ev)) if labs[i][0] < 1e-6 and labs[i][1] < 1e-6]
    print(f'(t0,t1)=({t0:.2f},{t1:.2f}): ground C_R,C_L = ({labs[0][0]:.3f},{labs[0][1]:.3f}); full gap m_full = {gaps[0]:.4f}; '
          f'levels (m, C_R, C_L): ' + ', '.join(f'({g:.3f},{c[0]:.2f},{c[1]:.2f})' for g, c in zip(gaps, labs[1:])), flush=True)
    print(f'   first collective-singlet excitation among top 10: ' + (f'm_sing = {gaps[sing[0]-1]:.4f}' if sing else 'none in top 10 (m_sing > ' + f'{gaps[-1]:.3f})'), flush=True)
    res(f'{t0:.2f},{t1:.2f}')
