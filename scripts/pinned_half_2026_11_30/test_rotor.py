import numpy as np, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
sys.path.insert(0, __file__.rsplit("/", 1)[0]); from rotor import *
S = 6
X = Xmat(S).toarray(); print("X sym", np.abs(X - X.T).max())
# Monte Carlo/quadrature check of X: <e|X|e'> via random Haar points
def D(s, W):
    # explicit D^{s/2}(W) via symmetric tensor power in basis |a> ~ x^{s-a} y^{a}? use exp of generators instead
    from scipy.linalg import expm
    J = spin_gens(s)
    # W = exp(i theta n.sigma) -> D = exp(i 2theta n.J)
    return None
Gr, Gc = gens(S)
# commutation [G_x,G_y] = eps G_z check for both
for G in (Gr, Gc):
    c = (G[0] @ G[1] - G[1] @ G[0]).toarray()
    print("comm", np.abs(c - G[2].toarray()).max())
idx, pos = basis(S)
Cr = casimir_of(Gr).toarray(); print('row casimir ok', np.abs(np.diag(Cr) - np.array([s/2*(s/2+1) for s,a,b in idx])).max(), np.abs(Cr - np.diag(np.diag(Cr))).max())
# chi_t checks: <0|chi_t chi_t|0> = 1, chi_1 chi_1 = chi_2 + 1
ch = chis(S, 4)
e0 = np.zeros(len(idx)); e0[0] = 1
for t in range(5): print('norm chi_t', t, e0 @ ch[t] @ ch[t] @ e0)
# f is conj-invariant: commutes with Gr+Gc (diagonal conjugation on one link)
F = fmat(S)
Gd = [(Gr[a] + Gc[a]).toarray() for a in range(3)]
print('[F, Gconj]', max(np.abs(F @ g - g @ F).max() for g in Gd))
print('[F, Grow] (should be nonzero)', np.abs(F @ Gr[0].toarray() - Gr[0].toarray() @ F).max())
ev = np.linalg.eigvalsh(F); print('f spectrum', ev.min(), ev.max(), 'exact fmin~0.0087555 fmax', sum(fcoef(t)*(t+1) for t in range(13)))
