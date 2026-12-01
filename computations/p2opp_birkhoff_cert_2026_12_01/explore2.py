import numpy as np, sys, time, itertools
H = '/workspace/ladder_wt/scripts/pinned_half_2026_11_30/base/p2opp'; sys.path[:0] = [H]
import kstep_birkhoff as KB
from p2opp_net import res
from rotor import basis, W779
from scipy.sparse.linalg import LinearOperator, eigsh
P = KB.P; d = P.d; n = d ** 4
th = (np.pi / 2, np.pi / 2); P.setM(*th)
kh = (P.net.w ** (P.net.diagK / 2)).ravel()
op = LinearOperator((n, n), matvec=lambda v: P.Sop(v.reshape((d,) * 4)).ravel(), dtype=complex)
ev, V = eigsh(op, k=12, which='LM', tol=1e-10); o = np.argsort(-np.abs(ev)); ev, V = ev[o], V[:, o]
np.save('results/eig12.npy', V); np.save('results/ev12.npy', ev)
idx, _ = basis(2); sp_ = np.array([s for s, a, b in idx])
blocks = [np.where(sp_ == s)[0] for s in range(3)]
def secnorms(W):   # W: (n, r) -> dict J -> op norm of W restricted to sector J (rows), times n_J w^{c_J/2}
    Wt = (kh[:, None] * W).reshape((d,) * 4 + (W.shape[1],)); tot = 0; out = {}
    for J in itertools.product(range(3), repeat=4):
        sub = Wt[np.ix_(*[blocks[j] for j in J])].reshape(-1, W.shape[1])
        nJ = np.prod([j + 1 for j in J]); val = nJ * np.linalg.norm(sub, 2); out[J] = val
    return out
s0 = secnorms(V[:, :1]); c0 = s0[(0, 0, 0, 0)]; rest0 = sum(v for J, v in s0.items() if J != (0, 0, 0, 0))
print('v0: const part', c0, 'rest triangle', rest0, '-> inf|v0| >=', c0 - rest0)
for grp in [(1, 3), (3, 5), (5, 9), (9, 12)]:
    s = secnorms(V[:, grp[0]:grp[1]]); print('modes', grp, 'ev/ev0', ev[grp[0]] / ev[0], 'sup ||E^T K^1/2 Phi|| <=', sum(s.values()))
res('end')
