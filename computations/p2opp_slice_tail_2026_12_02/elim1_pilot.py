"""Pilot: single-link moment relaxation tightness. For fixed (q2,q3,q4), g(q1) = phi(q1)^* G phi(q1) with
G = c c0 c0^* - sum sigma_k c_k c_k^* - tail*I/14.  Relaxation: min tr(G Z), Z in span{phi phi^*}, Z>=0, tr Z/14 = 1.
Compare with true min over q1 (multistart). NUMERIC."""
import numpy as np, sys, json, time
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from common import *
import scs
from scipy.optimize import minimize
c = float(sys.argv[1]) if len(sys.argv) > 1 else 0.9178
th = (np.pi / 2, np.pi / 2); K = Kern([th] * 7, cut=1e-7); W, sig = mode_tensor(K, c)
tail = K.cut * K.NORM2; print('modes', W.shape[-1], 'tail', tail, flush=True); res('kern')
B, r = moment_basis(); print('moment rank', r)
def realemb(Z): return np.block([[Z.real, -Z.imag], [Z.imag, Z.real]])
n2 = 28; iu = np.tril_indices(n2)
def svec(M):
    S = M * np.sqrt(2); S[np.diag_indices(n2)] = np.diag(M); return S.T[np.triu_indices(n2)]  # column-major lower = row-major upper of transpose
Apsd = np.array([-svec(realemb(b)) for b in B]).T
Aeq = np.array([[np.trace(b).real / 14 for b in B]])
def relax(G):
    cobj = np.array([np.trace(G @ b).real for b in B])
    A = np.vstack([Aeq, Apsd]); bb = np.concatenate([[1.0], np.zeros(Apsd.shape[0])])
    import scipy.sparse as sp
    sol = scs.SCS(dict(A=sp.csc_matrix(A), b=bb, c=cobj), dict(z=1, s=[n2]), eps_abs=1e-9, eps_rel=1e-9, verbose=False, max_iters=200000).solve()
    return sol['info']['pobj'], sol['info']['status']
def Gmat(q234):
    p = [phis_q(q)[0] for q in q234]
    x = np.einsum('abcdk,b,c,d->ak', W, p[0], p[1], p[2])
    return np.einsum('ak,k,bk->ab', x, sig, x.conj()) - tail * np.eye(14) / 14
def gtrue(G, starts=40, rng=np.random.default_rng(5)):
    f = lambda q: np.real(phis_q(q)[0].conj() @ G @ phis_q(q)[0])
    best = np.inf
    Q = rng.normal(size=(4000, 4)); P = phis_q(Q); vals = np.real(np.einsum('ni,ij,nj->n', P.conj(), G, P))
    for i in np.argsort(vals)[:starts]:
        rr = minimize(f, Q[i], method='BFGS'); best = min(best, rr.fun)
    return best
xh = np.array(json.load(open('/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01/results/lmax_c.json'))['xhat']).reshape(4, 4)
rng = np.random.default_rng(1); out = []
tests = [('xhat', xh)] + [('rand%d' % i, rng.normal(size=(4, 4))) for i in range(8)]
for nm, x in tests:
    for drop in range(1):
        G = Gmat(x[1:]); t = time.time(); rv, st = relax(G); tv = gtrue(G)
        # D at the q1 of x for scale
        out.append(dict(pt=nm, relax=rv, true=tv, gap=tv - rv, status=st, secs=time.time() - t)); print(out[-1], flush=True)
json.dump(dict(c=c, rows=out), open(f'results/elim1_pilot_c{c}.json', 'w'), indent=1); res('end')
