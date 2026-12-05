import numpy as np, itertools
from cube import *
rng = np.random.default_rng(2)
nets = networks(46); print("C=46 networks:", len(nets))
# explicit gauge invariance + orthonormality by MC is slow; check invariance exactly at random points
sig = [s for s in nets if sum(1 for x in s if x) >= 9][0]; print("test net", sig)
qs = [qrand(rng) for _ in range(12)]
Ds = [{S: Dmat(S, q) for S in range(0, 7)} for q in qs]
g = [qrand(rng) for _ in range(8)]
qs2 = [qmul(qmul(g[E[e][0]], qs[e]), qinv(g[E[e][1]])) for e in range(12)]
Ds2 = [{S: Dmat(S, q) for S in range(0, 7)} for q in qs2]
print("gauge invariance:", psi(sig, Ds), psi(sig, Ds2))
