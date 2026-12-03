"""S-fixed transport of the ψ=0 (link 0 on the slice) family dual to link 0 at q(ψ) = (sin ψ, 0, cos ψ, 0), ψ > 0 (3 free links).
For ANY L ⊥ V_full (V_full = span{Φ_F Φ_F^*} = span_C{Y_a ⊗ Y_b ⊗ Y_c}) one has g_c(q(ψ), x_F) = Φ_F^*(G_c(ψ) + L)Φ_F.  The ψ=0 block-diagonal
dual S gives L(ψ) := P_perp(S - G_c(ψ)), so G_c(ψ) + L(ψ) = S + P_V(G_c(ψ) - S).  If λ_min > allowance, h <= c holds for EVERY x with link 0 at
q(ψ) (and, by the reduction lemma, for every x whose link 0 is at distance ψ from the slice).  rigorous* at each sampled ψ (s<=2 float model).
P_V = Π1⊗Π1⊗Π1 (per-link orthogonal projector onto span{Y_m}, 55 of 196), so V_full is never stored.
Usage: psi_transport.py tag psi1,psi2,...   (tag gives c and the ψ=0 dual checkpoint)."""
import numpy as np, sys, os, json, time
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
tag, psis = sys.argv[1], [float(x) for x in sys.argv[2].split(',')]
sys.argv = [sys.argv[0], 'noop2', tag]
import k3admm as A
from famsdp import Kern, mode_tensor, phis_q
from elimk import single_Y
st = A.structure(); boff = A.layout(st); n = st['n']; d = A.D(tag); c = float(np.load(os.path.join(d, 'lin.npz'))['c'])
w = np.load(os.path.join(d, 'admm_ckpt.npz')); Sv = -float(w['rho']) * w['U']; del w
Sb = [0.5 * (B + B.conj().T) for B in A.blocks_of(Sv, st, boff)]; del Sv; blocks = st['blocks']
Ys = single_Y()[0]; Bm = np.array([Y.toarray().ravel() for Y in Ys]).astype(complex)
Bm /= np.linalg.norm(Bm, axis=1)[:, None]; gram = Bm.conj() @ Bm.T
print('per-link Y basis: max |offdiag gram|', np.abs(gram - np.eye(len(Bm))).max(), flush=True)
Pi1 = Bm.T @ Bm.conj()                                   # complex-linear orthogonal projector on vec(14x14), onto span{Y_m}
def to_T(Am): return np.ascontiguousarray(Am.reshape(14, 14, 14, 14, 14, 14).transpose(0, 3, 1, 4, 2, 5)).reshape(196, -1)
def from_T(T): return np.ascontiguousarray(T.reshape(14, 14, 14, 14, 14, 14).transpose(0, 2, 4, 1, 3, 5)).reshape(n, n)
def PVt(T):
    """apply Π1 on each of the three 196-axes of T (196, 196*196); consumes T."""
    T = Pi1 @ T                                                         # axis 0
    T = np.ascontiguousarray(T.reshape(196, 196, 196).transpose(1, 0, 2)).reshape(196, -1); T = Pi1 @ T   # axis 1 (now leading)
    T = np.ascontiguousarray(T.reshape(196, 196, 196).transpose(2, 1, 0)).reshape(196, -1); T = Pi1 @ T   # axis 2 (leading; order k,i,j)
    return np.ascontiguousarray(T.reshape(196, 196, 196).transpose(1, 2, 0)).reshape(196, -1)             # back to (i,j,k)
S0 = int(np.load(os.path.join(d, 'X.npz'))['S0']); print('S0', S0, flush=True)
K = Kern([(np.pi / 2, np.pi / 2)] * 7, cut=1e-7); W, sig = mode_tensor(K, 1.0); tail = (K.cut + 1e-8) * K.NORM2; del K
Xs = {ps: np.tensordot(W, phis_q(np.array([np.sin(ps), 0, np.cos(ps), 0]))[0], axes=([S0], [0])).reshape(n, -1) for ps in psis}; del W; A.res('kern+X')
sigc = np.where(sig > 0, c, sig); out = dict(tag=tag, c=c, pts=[])
for ps in psis:
    t = time.time(); X = Xs.pop(ps)
    Dm = (X * sigc) @ X.conj().T; del X; Dm = 0.5 * (Dm + Dm.conj().T); Dm[np.diag_indices(n)] -= tail / n
    for B, I in zip(Sb, blocks): Dm[np.ix_(I, I)] -= B                 # Dm = G(ψ) - S
    T = to_T(Dm); del Dm; E = PVt(T)                                     # E = P_V(G - S) in T-layout
    rv = float(np.linalg.norm(PVt(E.copy()) - E))                        # ||P_V L||_F, L = (S - G) + P_V(G - S): float idempotency defect
    F = from_T(E); del E
    for B, I in zip(Sb, blocks): F[np.ix_(I, I)] += B                    # F = S + P_V(G(ψ) - S) = G(ψ) + L(ψ)
    F = 0.5 * (F + F.conj().T); ev = np.linalg.eigvalsh(F); del F
    lm = float(ev[0]); er = float(10 * n * np.finfo(float).eps * np.abs(ev).max())
    gl = n * (lm - er - rv); out['pts'].append(dict(psi=ps, lmin=lm, eig_err=er, resid_F=rv, g_lower=gl, certified=bool(gl > 0), secs=time.time() - t))
    print(out['pts'][-1], flush=True); A.res(f'psi{ps}')
json.dump(out, open(os.path.join(d, f'psi_transport_{sys.argv[2]}.json'), 'w'), indent=1)
