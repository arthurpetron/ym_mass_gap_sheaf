import numpy as np
from su2 import *
rng = np.random.default_rng(1)
err = 0
for J in range(0, 9):
    q = qrand(rng); D = Dmat(J, q); E = eps(J)
    err = max(err, np.abs(D.conj() - E @ D @ E.T).max())
    q2 = qrand(rng)  # homomorphism
    err = max(err, np.abs(Dmat(J, qmul(q, q2)) - Dmat(J, q) @ Dmat(J, q2)).max())
print("eps / homomorphism err", err)
# Dmat(1, q) equals the quaternion's SU(2) matrix up to basis: check character
q = qrand(rng); print("char check", np.trace(Dmat(1, q)).real, 2 * q[0])
# 3j invariance
e = 0
for (a, b, c) in [(1, 1, 2), (2, 3, 1), (4, 4, 4), (5, 3, 4), (6, 2, 6)]:
    T = threej(a, b, c); q = qrand(rng)
    T2 = np.einsum('ia,jb,kc,abc->ijk', Dmat(a, q), Dmat(b, q), Dmat(c, q), T)
    e = max(e, np.abs(T2 - T).max(), abs(np.sum(T**2) - 1))
print("3j invariance/norm err", e)
# CG orthonormality
e = 0
for (a, b) in [(1, 1), (3, 2), (4, 5)]:
    for J in range(abs(a-b), a+b+1, 2):
        C = cg_tensor(a, b, J); e = max(e, np.abs(np.einsum('ijk,ijl->kl', C, C) - np.eye(J+1)).max())
print("CG orth err", e)
