"""Phase 2 (1): full-mode CS bound at truncation S (default 3), static twist.  Charge blocks, sparse block restriction of the
four 2-link factors, eigsh per block until |lambda| < cut^{1/7} lambda0 (all modes with |s_k| >= cut s0 kept).
h(x) = sum_{k>=1}|s_k||u_k|^2/(s0|u0|^2) + cut NORM2_S/|u0|^2 ; H by slice grid + random + local opt.  NUMERIC."""
import numpy as np, sys, json, time
H_ = '/workspace/ladder_wt/scripts/pinned_half_2026_11_30/base/p2opp'; sys.path[:0] = [H_, H_ + '/..']
from p2opp_net import P2, res
from dmat import phi
import scipy.sparse as sp
from scipy.sparse.linalg import LinearOperator, eigsh
from scipy.optimize import minimize
a, b, S, tag = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
cut = 1e-7; th = (np.pi / 2 + a, np.pi / 2 + b); t0 = time.time()
P = P2(S); d = P.d; n = d ** 4; idx = P.net.idx
q1L = np.array([2 * x - s for s, x, y in idx]); q1R = np.array([2 * y - s for s, x, y in idx])
IDX4 = np.array(np.unravel_index(np.arange(n), (d,) * 4))
QL = sum(q1L[IDX4[k]] for k in range(4)); QR = sum(q1R[IDX4[k]] for k in range(4))
kh = (P.net.w ** (P.net.diagK / 2)).ravel()
AX = [(0, 1), (1, 2), (2, 3), (0, 3)]
P.setM(*th)
def pair_mat(op, ax):
    sh = [1, 1, 1, 1]; sh[ax[0]] = d; sh[ax[1]] = d
    parts = []
    for c0 in range(0, d * d, 256):
        m = min(256, d * d - c0); E = np.zeros((d * d, m), complex); E[c0 + np.arange(m), np.arange(m)] = 1
        parts.append(sp.csc_matrix(op(E.reshape(sh + [m])).reshape(d * d, m))); del E
    return sp.hstack(parts).tocsr()
A4 = []
for k in range(4): A4.append(pair_mat(P.base[k] if k < 3 else P.tw, AX[k])); res(f'pair{k}')
def srestrict(A, ax, I):
    p, q = ax; o = [k for k in range(4) if k not in ax]
    key = IDX4[o[0], I] * d + IDX4[o[1], I]; r = IDX4[p, I] * d + IDX4[q, I]
    order = np.argsort(key, kind='stable'); ks = key[order]; cuts = np.flatnonzero(np.diff(ks)) + 1
    R = []; C = []; V = []
    for g in np.split(order, cuts):
        sub = A[r[g]][:, r[g]].tocoo()
        R.append(g[sub.row]); C.append(g[sub.col]); V.append(sub.data)
    return sp.csr_matrix((np.concatenate(V), (np.concatenate(R), np.concatenate(C))), shape=(len(I), len(I)))
keys = sorted(set(zip(QL.tolist(), QR.tolist())), key=lambda k: abs(k[0]) + abs(k[1]))
MAXNNZ = 0; lam0 = None; modes = []; nkept = 0; info = []
for key in keys:
    I = np.flatnonzero((QL == key[0]) & (QR == key[1])); nb = len(I); kb = kh[I]
    Bs = [srestrict(A4[k], AX[k], I) for k in range(4)]; MAXNNZ = max(MAXNNZ, sum(B.nnz for B in Bs))
    def T(x):
        x = kb * x if x.ndim == 1 else kb[:, None] * x
        y = Bs[3] @ (Bs[2] @ (Bs[1] @ (Bs[0] @ x))); z = Bs[0] @ (Bs[1] @ (Bs[2] @ (Bs[3] @ x)))
        r = 0.5 * (y + z); return kb * r if r.ndim == 1 else kb[:, None] * r
    if nb <= 400:
        Td = T(np.eye(nb, dtype=complex)); lam, V = np.linalg.eigh(0.5 * (Td + Td.conj().T))
    else:
        k = 8; Lop = LinearOperator((nb, nb), matvec=T, matmat=T, dtype=complex)
        if lam0 is None: lam0 = np.abs(eigsh(Lop, k=1, which='LM', tol=1e-12)[0]).max()
        while True:
            lam, V = eigsh(Lop, k=min(k, nb - 2), which='LM', tol=1e-10)
            if np.abs(lam).min() < lam0 * cut ** (1 / 7) or k >= 128: break
            k *= 2
    o = np.argsort(-np.abs(lam)); lam = lam[o]; V = V[:, o]
    if lam0 is None: lam0 = lam[0]
    thr = lam0 * cut ** (1 / 7)
    keep = np.abs(lam) >= thr
    info.append((key, nb, float(np.abs(lam[0]) / lam0), int(keep.sum()), float(np.abs(lam).min() / lam0)))
    if keep.any(): modes.append((key, I, kb[:, None] * V[:, keep], lam[keep] ** 7)); nkept += keep.sum()
    del Bs
s0 = lam0 ** 7
assert all(x[2] <= 1 + 1e-9 for x in info)
unresolved = [x for x in info if x[4] >= cut ** (1 / 7) and x[1] > 400]
print('S', S, 'th', th, 'max nnz', MAXNNZ, 'blocks', len(info), 'kept', nkept, 'secs %.0f' % (time.time() - t0), 'unresolved', unresolved, flush=True)
top = sorted(info, key=lambda x: -x[2])[:8]; print('top block ratios', [(x[0], round(x[2], 6)) for x in top]); res('spec')
CH = 400 if S <= 3 else 40
NORM2 = float(np.sum(kh.reshape((d,) * 4)[:, 0, 0, 0] ** 2 / kh[0] ** 6 * 0 + 0) if False else (sum((s + 1) ** 2 * P.net.w ** (s * (s + 2)) for s in range(S + 1))) ** 4)
def q2m(q): a_, b_, c_, dd = q; return np.array([[a_ + 1j * b_, -c_ + 1j * dd], [c_ + 1j * dd, a_ - 1j * b_]])
def hval(ph):   # ph: list of 4 arrays (N, d)
    acc = 0; u0 = None
    for key, I, U, s in modes:
        Pb = ph[0][:, IDX4[0, I]] * ph[1][:, IDX4[1, I]] * ph[2][:, IDX4[2, I]] * ph[3][:, IDX4[3, I]]
        a_ = Pb @ U
        if key == (0, 0): u0 = a_[:, 0]; a_ = a_[:, 1:]; ss = s[1:]
        else: ss = s
        acc = acc + np.abs(a_) ** 2 @ (np.abs(ss) / s0)
    u2 = np.abs(u0) ** 2; return acc / u2 + cut * NORM2 / u2, u2
def h_pts(Q):
    Q = Q.reshape(-1, 4, 4); Q = Q / np.linalg.norm(Q, axis=2)[:, :, None]
    out = [hval([np.array([phi(S, q2m(x)) for x in Q[c:c + 40, k]]) for k in range(4)]) for c in range(0, len(Q), 40)]
    return np.concatenate([o[0] for o in out]), np.concatenate([o[1] for o in out])
G = 24; ang = np.arange(G) * 2 * np.pi / G
PH = np.array([phi(S, q2m([0, 0, np.cos(t), np.sin(t)])) for t in ang])
grid = np.array(np.meshgrid(np.arange(G), np.arange(G), np.arange(G), indexing='ij')).reshape(3, -1).T
hs = []; us = []
CH = 400 if S <= 3 else 40
for c0 in range(0, len(grid), CH):
    g = grid[c0:c0 + CH]; ph = [np.repeat(PH[:1], len(g), 0), PH[g[:, 0]], PH[g[:, 1]], PH[g[:, 2]]]
    hh, u2 = hval(ph); hs.append(hh); us.append(u2)
hs = np.concatenate(hs); us = np.concatenate(us)
R = np.random.default_rng(3).normal(size=(300, 16)); hR = h_pts(R)[0]
def sl(gi): q = np.zeros((4, 4)); q[0, 2] = 1; q[1:, 2] = np.cos(ang[gi]); q[1:, 3] = np.sin(ang[gi]); return q.ravel()
best = (-1, None)
for x0 in [sl(grid[i]) for i in np.argsort(-hs)[:3]] + [R[i] for i in np.argsort(-hR)[:2]]:
    r = minimize(lambda q: -h_pts(q)[0][0], x0, method='L-BFGS-B', options=dict(maxiter=200))
    if -r.fun > best[0]: best = (-r.fun, r.x)
q = best[1].reshape(4, 4); q = q / np.linalg.norm(q, axis=1)[:, None]
Hh = float(best[0]); out = dict(S=S, th=th, H=Hh, Delta_CS=float(4 * np.arctanh(Hh)) if Hh < 1 else None, slice_grid_max=float(hs.max()),
    random_max=float(hR.max()), dist_slice=float(np.abs(q[:, :2]).max()), u0sq_min_slice=float(us.min()), nkept=int(nkept), NORM2=NORM2,
    gap_ratio=float(top[1][2] ** (1)), blocks=[(list(x[0]), x[1], x[2], x[3]) for x in sorted(info, key=lambda x: -x[2])[:20]], secs=time.time() - t0)
print(json.dumps({k: v for k, v in out.items() if k != 'blocks'}), flush=True); json.dump(out, open(f'results/s{S}_{tag}.json', 'w'), indent=1); res('end')
