import numpy as np, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0]); sys.path.insert(0, __file__.rsplit('/', 2)[0])
from dmat import *
S = 4; X = Xmat(S + 1).toarray(); idx, _ = basis(S + 1); low = [i for i, t in enumerate(idx) if t[0] <= S]
rng = np.random.default_rng(5)
for conv in ('id', 'T', 'C', 'CT'):
    errs = []; errY = []
    for U in rand_su2(rng, 5):
        p = phi(S + 1, U, conv)
        # chi_1 * phi_i = sum_k X_ki phi_k
        lhs = np.real(np.trace(U)) * p[low]; rhs = (X.T @ p)[low]
        errs.append(np.abs(lhs - rhs).max())
        Y = Ymat(S + 1, 1, 0, 1).toarray(); d = Dj(1, U, conv)[0, 1]
        errY.append(np.abs(d * p[low] - (Y.T @ p)[low]).max())
    print(conv, 'X check', max(errs), 'Y check', max(errY))
