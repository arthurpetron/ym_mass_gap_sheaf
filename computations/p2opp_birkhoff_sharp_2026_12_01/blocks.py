"""Dense charge-block assembly of T_theta = K^1/2 M_theta K^1/2 (P2opp, PW s<=2, w=0.779), same model as
ladder_wt kstep_birkhoff / p2opp_net.  T conserves collective charges (Q_L, Q_R) = (sum 2a-s, sum 2b-s) over the 4 links."""
import numpy as np, sys, time
H = '/workspace/ladder_wt/scripts/pinned_half_2026_11_30/base/p2opp'; sys.path[:0] = [H]
import kstep_birkhoff as KB
from p2opp_net import res
P = KB.P; d = P.d; n = d ** 4
idx = P.net.idx
qL1 = np.array([2 * a - s for s, a, b in idx]); qR1 = np.array([2 * b - s for s, a, b in idx])
def tot(q1): return (q1[:, None, None, None] + q1[None, :, None, None] + q1[None, None, :, None] + q1[None, None, None, :]).ravel()
QL, QR = tot(qL1), tot(qR1)
kh = (P.net.w ** (P.net.diagK / 2)).ravel()
keys = sorted(set(zip(QL.tolist(), QR.tolist())))
BLK = {k: np.nonzero((QL == k[0]) & (QR == k[1]))[0] for k in keys}
def pair_mat(op, ax):
    """196x196 matrix of a 2-link operator acting on axes ax=(p,q), p<q; index ip*d+iq."""
    sh = [1, 1, 1, 1]; sh[ax[0]] = d; sh[ax[1]] = d
    E = np.eye(d * d, dtype=complex).reshape(sh + [d * d])
    return op(E).reshape(d * d, d * d)
IDX4 = np.array(np.unravel_index(np.arange(n), (d,) * 4))     # (4, n)
def restrict(A, ax, I):
    p, q = ax; o = [k for k in range(4) if k not in ax]
    r = IDX4[p, I] * d + IDX4[q, I]
    same = (IDX4[o[0], I][:, None] == IDX4[o[0], I][None, :]) & (IDX4[o[1], I][:, None] == IDX4[o[1], I][None, :])
    return A[r[:, None], r[None, :]] * same
AX = [(0, 1), (1, 2), (2, 3), (0, 3)]
def pair_mats(th):
    P.setM(*th); return [pair_mat(P.base[k], AX[k]) for k in range(3)] + [pair_mat(P.tw, AX[3])]
def Mblock(A4, I):
    """M restricted to block I: (Tw B2 B1 B0 + B0 B1 B2 Tw)/2, matching p2opp_net.P2.M."""
    Bs = [restrict(A4[k], AX[k], I) for k in range(4)]
    y = Bs[3] @ Bs[2] @ Bs[1] @ Bs[0]; z = Bs[0] @ Bs[1] @ Bs[2] @ Bs[3]
    return 0.5 * (y + z)
def Tblock(A4, I): return kh[I][:, None] * Mblock(A4, I) * kh[I][None, :]
def Mbatch(X, th):
    P.setM(*th); Y = P.M(X.reshape((d,) * 4 + (X.shape[1],)))
    return Y.reshape(n, X.shape[1])
if __name__ == '__main__':
    print('blocks', len(keys), 'max size', max(len(I) for I in BLK.values()))
    th = (np.pi / 2 - .25, np.pi / 2 + .25)
    t = time.time(); A4 = pair_mats(th); print('pair mats', time.time() - t)
    rng = np.random.default_rng(0); x = rng.normal(size=n) + 1j * rng.normal(size=n)
    y = Mbatch(x[:, None], th)[:, 0]; y2 = np.zeros(n, complex); t = time.time(); herm = 0
    for k, I in BLK.items():
        Mb = Mblock(A4, I); y2[I] = Mb @ x[I]; herm = max(herm, np.abs(Mb - Mb.conj().T).max())
    print('block assembly', time.time() - t, 'max |M x - blocks x|', np.abs(y - y2).max(), '|y|max', np.abs(y).max(), 'herm defect', herm)
    res('b')
