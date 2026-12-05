import numpy as np, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from rotor import *
S = 6
X = Xmat(S).toarray()
X2 = sum(Ymat(S, 1, a, a) for a in range(2)).toarray()
print('chi_1 via Y vs X', np.abs(X - X2).max())
ch = chis(S, 4)
for t in range(5):
    Yt = sum(Ymat(S, t, a, a) for a in range(t + 1)).toarray()
    print('chi_%d' % t, np.abs(Yt - ch[t].toarray()).max())
# unitarity of D: sum_b D_ab conj(D_cb) = delta_ac  ->  sum_b Y_ab Y_cb^T = delta on low spins (compression error at edge)
t = 1; P = sum(Ymat(S + 2, t, 0, b) @ Ymat(S + 2, t, 0, b).T for b in range(2)).toarray()
idx, _ = basis(S + 2); low = [i for i, (s, a, b) in enumerate(idx) if s <= S]
print('unitarity on low block', np.abs(P[np.ix_(low, low)] - np.eye(len(low))).max())
