"""P2opp 8-step block, PW s<=2 model.  Gram/Cauchy-Schwarz reduction of the Birkhoff diameter (exact lemma, see note):
static twist th:  B = K^1/2 T^7 K^1/2,  T = K^1/2 M_th K^1/2 Hermitian, T = sum_k lam_k e_k e_k^*,
v_k(x) = Phi(x)^T K^1/2 e_k,  E(x,y) = B(x,y)/(lam_0^7 v_0(x) conj v_0(y)) - 1,
|E(x,y)| <= sqrt(g(x) g(y)),  g(x) = sum_{k>=1} |lam_k/lam_0|^7 |v_k(x)|^2 / |v_0(x)|^2,
=> Delta(B) <= 4 artanh(sup_x g)  if sup_x g < 1.   Target Delta <= 6.30  <=>  sup_x g <= tanh(6.30/4) = 0.9178.
Here sup_x g is ESTIMATED (multistart local maximisation over x in SU(2)^4), not certified.  m modes kept, tail
|lam_{m}/lam_0|^7 * sup_x |K^1/2 Phi(x)|^2 (= 4.1110^4 = 285.6) / |v_0(x)|^2 added.  NUMERIC, U(1)-true structure."""
import numpy as np, sys, time, json
H = '/workspace/ladder_wt/scripts/pinned_half_2026_11_30/base/p2opp'; sys.path[:0] = [H]
import kstep_birkhoff as KB
from p2opp_net import res
from scipy.sparse.linalg import LinearOperator, eigsh
from scipy.optimize import minimize
P = KB.P; d = P.d; n = d ** 4; m = 40
kh = (P.net.w ** (P.net.diagK / 2)).ravel()
KPHI2 = (sum((s + 1) ** 2 * KB.P.net.w ** (s * (s + 2)) for s in range(3))) ** 4
def spectral(th):
    P.setM(*th)
    op = LinearOperator((n, n), matvec=lambda v: P.Sop(v.reshape((d,) * 4)).ravel(), dtype=complex)
    ev, V = eigsh(op, k=m, which='LM', tol=1e-10); o = np.argsort(-np.abs(ev)); return ev[o], V[:, o]
def make_g(ev, V):
    W = (kh[:, None] * V).reshape((d,) * 4 + (m,)); r7 = np.abs(ev / ev[0]) ** 7
    tail = r7[-1] * KPHI2
    def g(q):
        q = q.reshape(4, 4); q = q / np.linalg.norm(q, axis=1)[:, None]
        p = [KB.phi(2, KB.q2m(qq)) for qq in q]
        v = np.einsum('abcdk,a,b,c,d->k', W, *p, optimize=True)
        a0 = abs(v[0]) ** 2
        return (np.sum(r7[1:-1] * np.abs(v[1:-1]) ** 2) + tail) / a0, a0
    return g, r7
def run(th, nstart):
    t = time.time(); ev, V = spectral(th); g, r7 = make_g(ev, V)
    starts = [np.array(x).ravel() for x in KB.points(3 * nstart)]
    vals = sorted(((g(s)[0], i) for i, s in enumerate(starts)), reverse=True)[:nstart]
    best = (-1, None)
    for val, i in vals:
        f = lambda q: -g(q)[0]
        rr = minimize(f, starts[i], method='Nelder-Mead', options=dict(maxfev=3000, xatol=1e-6, fatol=1e-9))
        rr = minimize(f, rr.x, method='Powell', options=dict(maxfev=3000))
        if -rr.fun > best[0]: best = (-rr.fun, rr.x)
    gs = best[0]
    out = dict(theta=list(th), lam_ratio=[float(x) for x in (ev[:8] / ev[0]).real], tail=float(r7[-1] * KPHI2),
               sampled_g_max=float(vals[0][0]), sup_g_est=float(gs), argmax=[float(x) for x in best[1]],
               Delta_bound_est=float(4 * np.arctanh(gs)) if gs < 1 else None, secs=time.time() - t)
    print(json.dumps(out), flush=True); res(str(th)); return out
if __name__ == '__main__':
    pts = json.loads(sys.argv[1]); res_ = [run(tuple(th), 12) for th in pts]
    json.dump(res_, open(f'results/gram_sup_{sys.argv[2] if len(sys.argv)>2 else "run"}.json', 'w'), indent=1)
