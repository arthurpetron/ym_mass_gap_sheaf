"""P2opp 8-step block B (PW s<=2), general twist/steering sequence.  Exact CS reduction (see note):
B = Kh C Kh,  C = sum_k s_k U_k V_k^*  (SVD),  u_k(x) = Phi(x)^T Kh U_k,  w_k(y) = Phi(y)^T Kh conj?(V_k) (moduli only),
|B(x,y)/(s_0 u_0(x) w_0(y)) - 1| <= sqrt(gU(x) gV(y)),
gU(x) = [sum_{1<=k<m} (s_k/s_0)|u_k(x)|^2 + (s_m/s_0) |Kh Phi(x)|^2] / |u_0(x)|^2,  |Kh Phi(x)|^2 = 4.1110^4 = 285.6 exactly,
=> Delta(B) <= 4 artanh(sqrt(sup gU * sup gV)).  Target 6.30 <=> sqrt(sup gU sup gV) <= 0.9178.
sup gU, sup gV ESTIMATED by multistart local maximisation over SU(2)^4 (not certified).  NUMERIC, U(1)-true structure."""
import numpy as np, sys, time, json
H = '/workspace/ladder_wt/scripts/pinned_half_2026_11_30/base/p2opp'; sys.path[:0] = [H]
import kstep_birkhoff as KB
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_cert_2026_12_01'); import fastphi as FP
from p2opp_net import res
from scipy.sparse.linalg import LinearOperator, svds
from scipy.optimize import minimize
P = KB.P; d = P.d; n = d ** 4; m = int(sys.argv[3]) if len(sys.argv) > 3 else 30
kh = (P.net.w ** (P.net.diagK / 2)).ravel(); khT = kh.reshape((d,) * 4)
KPHI2 = (sum((s + 1) ** 2 * P.net.w ** (s * (s + 2)) for s in range(3))) ** 4
def C_ops(traj):
    """C = Kh^-1 B Kh^-1 as an ordered list of elementary ops (applied left to right to the y-side vector),
    B = Kfull o prod (Kfull M_th R_r) as in kstep_birkhoff.block."""
    ops = [('Kh',)]
    for th, r in reversed(traj):
        if r is not None: ops.append(('R', r))
        ops.append(('M', th)); ops.append(('K',))
    ops[-1] = ('Kh',)
    return ops
def apply(ops, v, adj=False):
    x = v.reshape((d,) * 4).astype(complex)
    seq = reversed(ops) if adj else ops
    for o in seq:
        if o[0] == 'Kh': x = x * khT
        elif o[0] == 'K': x = x * khT ** 2
        elif o[0] == 'M': P.setM(*o[1]); x = P.M(x)
        elif o[0] == 'R':
            ang = o[1][0] if adj else [-a for a in o[1][0]]; x = P.rot(x, ang, o[1][1])
    return x.ravel()
def make_g(s, W):
    Wt = (kh[:, None] * W).reshape((d,) * 4 + (W.shape[1],)); r = s / s[0]; tail = r[-1] * KPHI2
    def gv(Q):          # Q (N,16) -> g values (N,)
        Q = np.atleast_2d(Q); out = []
        for i in range(0, len(Q), 150):
            v = FP.vals(Wt, Q[i:i + 150].reshape(-1, 4, 4))
            out.append((np.abs(v[:, 1:-1]) ** 2 @ r[1:-1] + tail) / np.abs(v[:, 0]) ** 2)
        return np.concatenate(out)
    return gv
NG = 40
def slice_pts(ng=NG):
    """off-diagonal slice z_a = [[0,-e^{-i phi_a}],[e^{i phi_a},0]] (where all optimiser maxima sat), phi_1 = 0 (collective U(1))"""
    ph = np.arange(ng) * 2 * np.pi / ng; A = np.array(np.meshgrid(ph, ph, ph, indexing='ij')).reshape(3, -1).T
    A = np.concatenate([np.zeros((len(A), 1)), A], 1); Q = np.zeros((len(A), 4, 4)); Q[:, :, 2] = np.cos(A); Q[:, :, 3] = np.sin(A)
    return Q.reshape(len(A), 16)
rngs = np.random.default_rng(7)
def supg(g, nstart=16):
    S = slice_pts(); gs = g(S); top = np.argsort(-gs)[:nstart // 2]
    R = rngs.normal(size=(600, 16)); gr = g(R); topr = np.argsort(-gr)[:nstart // 2]
    starts = [S[i] for i in top] + [R[i] for i in topr]; best = (-1, None)
    for x0 in starts:
        f = lambda q: -g(q)[0]
        rr = minimize(f, x0, method='Nelder-Mead', options=dict(maxfev=4000, xatol=1e-7, fatol=1e-10))
        rr = minimize(f, rr.x, method='Powell', options=dict(maxfev=4000))
        if -rr.fun > best[0]: best = (-rr.fun, rr.x)
    return best, float(gs.max()), float(gr.max())
def run(name, traj):
    t = time.time(); ops = C_ops(traj); static = all(r is None and th == traj[0][0] for th, r in traj)
    A = LinearOperator((n, n), matvec=lambda v: apply(ops, v), rmatvec=lambda v: apply(ops, v, True), dtype=complex)
    U, s, Vh = svds(A, k=m, tol=1e-9); o = np.argsort(-s); s, U, V = s[o], U[:, o], Vh[o].conj().T
    # B(x,y) = Phi(x)^T Kh C Kh conj Phi(y) = sum s_k (Phi(x)^T Kh U_k) (V_k^* Kh conj Phi(y)); |.| of 2nd = |Phi(y)^T Kh conj V_k|
    gu, gv = make_g(s, U), make_g(s, V.conj())
    bu, su_, ru_ = supg(gu)
    if static: bv, sv_, rv_ = bu, su_, ru_
    else: bv, sv_, rv_ = supg(gv)
    e = np.sqrt(bu[0] * bv[0])
    out = dict(name=name, traj=[[list(th), r] for th, r in traj], s_ratio=[float(x) for x in s[:8] / s[0]], s_tail=float(s[-1] / s[0]),
               slice_grid_max_U=su_, random600_max_U=ru_, slice_grid_max_V=sv_, random600_max_V=rv_, sup_gU_est=float(bu[0]), sup_gV_est=float(bv[0]), e_est=float(e), Delta_bound_est=float(4 * np.arctanh(e)) if e < 1 else None,
               argmax_U=[float(x) for x in bu[1]], argmax_V=[float(x) for x in bv[1]], secs=time.time() - t)
    print(json.dumps(out), flush=True); res(name); return out
if __name__ == '__main__':
    spec = json.loads(open(sys.argv[1]).read()); outs = []
    for nm, tr in spec.items():
        outs.append(run(nm, [((float(a), float(b)), (r if r is None else (r[0], r[1]))) for (a, b), r in tr]))
        json.dump(outs, open(f'results/svd_sup_{sys.argv[2]}.json', 'w'), indent=1)
