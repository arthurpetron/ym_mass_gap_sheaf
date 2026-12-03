"""Pilot: pair (links 1,2 -> eliminated) relaxation tightness at fixed (q3,q4). NUMERIC."""
import numpy as np, sys, json, time, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from sdp2 import PairRelax
from scipy.optimize import minimize
c = float(sys.argv[1]) if len(sys.argv) > 1 else 0.9178
th = (np.pi / 2, np.pi / 2); K = Kern([th] * 7, cut=1e-7); W, sig = mode_tensor(K, c); tail = K.cut * K.NORM2
t = time.time(); PR = PairRelax(); print('pair relax built', PR.A.shape, PR.A.nnz, time.time() - t, flush=True); res('built')
def Gmat(q34):
    p3, p4 = phis_q(q34[0])[0], phis_q(q34[1])[0]
    x = np.einsum('abcdk,c,d->abk', W, p3, p4).reshape(196, -1)
    return np.einsum('ak,k,bk->ab', x, sig, x.conj()) - tail * np.eye(196) / 196
def gtrue(G, rng=np.random.default_rng(5), starts=12):
    def f(q):
        p = np.kron(phis_q(q[:4])[0], phis_q(q[4:])[0]); return np.real(p.conj() @ G @ p)
    Q = rng.normal(size=(6000, 8)); P = np.einsum('ni,nj->nij', phis_q(Q[:, :4]), phis_q(Q[:, 4:])).reshape(6000, -1)
    vals = np.real(np.einsum('ni,ij,nj->n', P.conj(), G, P)); best = np.inf
    for i in np.argsort(vals)[:starts]:
        best = min(best, minimize(f, Q[i], method='BFGS').fun)
    return best
xh = np.array(json.load(open('/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01/results/lmax_c.json'))['xhat']).reshape(4, 4)
rng = np.random.default_rng(1); rows = []
for nm, x in [('xhat', xh)] + [('rand%d' % i, rng.normal(size=(4, 4))) for i in range(4)]:
    G = Gmat(x[2:]); t = time.time(); pv, dv, st, _ = PR.solve(G); ts = time.time() - t; tv = gtrue(G)
    rows.append(dict(pt=nm, relax_p=pv, relax_d=dv, true=tv, status=st, secs=ts)); print(rows[-1], flush=True); res(nm)
json.dump(dict(c=c, rows=rows), open(f'results/elim2_pilot_c{c}.json', 'w'), indent=1)
