"""N-P1(a): static full-space gap of P2opp on the 17x17 twist grid (t0,t1) = (i pi/16, j pi/16), PW s<=S per link.
Same model as ladder_wt p2opp_net (S_th = K^1/2 M_th K^1/2, Hermitian-symmetrised compressed M).  NUMERIC, U(1)-true.
Stores lambda_0..2 and the Perron vector (complex64, phase fixed by <const,e> > 0) per grid point.
usage: p2opp_grid.py S i0 i1   (rows i0 <= i < i1)"""
import numpy as np, sys, os, time, json
L = '/workspace/ladder_wt/scripts/pinned_half_2026_11_30/base'
sys.path[:0] = [os.path.join(L, 'p2opp'), L]
from p2opp_net import *
from scipy.sparse.linalg import LinearOperator, eigsh
S = int(sys.argv[1]); i0, i1 = int(sys.argv[2]), int(sys.argv[3])
P = P2(S); d = P.d; n = d ** 4
G = 17; th = np.arange(G) * np.pi / (G - 1)
os.makedirs('results/p2opp_grid', exist_ok=True)
for i in range(i0, i1):
    out = f'results/p2opp_grid/S{S}_row{i:02d}.npz'
    if os.path.exists(out): continue
    lam = np.zeros((G, 3)); V = np.zeros((G, n), np.complex64); t = time.time()
    for j in range(G):
        t0, t1 = th[i], th[j]; P.setM(t0, t1); P.cache.clear() if len(P.cache) > 4 else None
        op = LinearOperator((n, n), matvec=lambda v: P.Sop(v.reshape((d,) * 4).astype(complex)).ravel(), dtype=complex)
        v0 = np.ones(n, complex) * 1e-3; v0[0] = 1
        ev, X = eigsh(op, k=3, which='LA', tol=1e-9, v0=v0); o = np.argsort(-ev); ev, X = ev[o], X[:, o]
        e = X[:, 0]; e = e * np.exp(-1j * np.angle(e[0])); lam[j] = ev; V[j] = e
    np.savez(out, lam=lam, V=V, th0=th[i], th1=th)
    gaps = np.log(lam[:, 0] / lam[:, 1])
    print(f'row {i} t0={th[i]/np.pi:.4f}pi: gaps ' + ' '.join(f'{g:.4f}' for g in gaps) + f'  ({time.time()-t:.0f}s)', flush=True)
    res(f'row{i}')
