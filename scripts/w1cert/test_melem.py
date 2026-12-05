import numpy as np, itertools, time
from cube import *
rng = np.random.default_rng(3)
nets = networks(46)
# 1. orthonormality
t0=time.time(); G = np.array([[melem(s, t, (0,)*6) for t in nets[:60]] for s in nets[:60]])
print("orthonormality err (60x60):", np.abs(G - np.eye(60)).max(), "%.1fs"%(time.time()-t0))
# 2. <1|prod chi_x|1> = d^-4
for X in range(0, 7):
    print("X=%d  <1|prod chi|1>=%.15f  d^-4=%.15f" % (X, melem((0,)*12, (0,)*12, (X,)*6), (X+1)**-4.))
# 3. pointwise function identity chi_x(U_p) chi_y(U_q) psi_tau = sum_sigma <sigma|..|tau> psi_sigma
def allnets_near(tau, X):
    # candidates: networks whose edge spins are within the k-ranges
    rngs = []
    for e in range(12):
        p, q = edge_faces[e]; d = X[p] + X[q]
        rngs.append([s for s in range(max(0, tau[e]-d), tau[e]+d+1) if (s + tau[e] + d) % 2 == 0])
    out = []
    for s in itertools.product(*rngs):
        if all(ok_vertex([s[e] for e in inc[v]]) for v in range(8)): out.append(s)
    return out
for trial in range(4):
    tau = nets[rng.integers(len(nets))]
    X = [0]*6; ps = rng.choice(6, size=1 + trial % 2, replace=False)
    for p in ps: X[p] = int(rng.integers(1, 3))
    X = tuple(X)
    cands = allnets_near(tau, X)
    coef = {s: melem(s, tau, X) for s in cands}
    worst = 0
    for _ in range(3):
        qs = [qrand(rng) for _ in range(12)]
        Ds = [{S: Dmat(S, q) for S in range(0, 9)} for q in qs]
        lhs = psi(tau, Ds)
        for p in range(6):
            if X[p]:
                h = face_holonomy(p, qs); lhs *= np.trace(Dmat(X[p], h))
        rhs = sum(c * psi(s, Ds) for s, c in coef.items() if abs(c) > 0)
        worst = max(worst, abs(lhs - rhs))
    print("tau", tau, "X", X, "#cands", len(cands), "pointwise err", worst)
