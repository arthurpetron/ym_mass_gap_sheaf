"""S-fixed transport of the ψ=0 (link 0 on the slice) family dual to link 0 at q(ψ) = (sin ψ, 0, cos ψ, 0), ψ > 0 (3 free links).
For ANY L ⊥ V_full (V_full = span{Φ_F Φ_F^*} = span_C{Y_a ⊗ Y_b ⊗ Y_c}) one has g_c(q(ψ), x_F) = Φ_F^*(G_c(ψ) + L)Φ_F.  The ψ=0 block-diagonal
dual S gives L(ψ) := P_perp(S - G_c(ψ)), so G_c(ψ) + L(ψ) = S + P_V(G_c(ψ) - S).  If λ_min > allowance, h <= c holds for EVERY x with link 0 at
q(ψ) (and, by the reduction lemma, for every x whose link 0 is at distance ψ from the slice).  rigorous* at each sampled ψ (s<=2 float model).
P_V = Π1⊗Π1⊗Π1 (per-link orthogonal projector onto span{Y_m}, 55 of 196), so V_full is never stored.
Usage: psi_transport.py tag psi1,psi2,...   (tag gives c and the ψ=0 dual checkpoint)."""
import numpy as np, sys, os, json, time
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
tag, psik, lo_target = sys.argv[1], float(sys.argv[2]), float(sys.argv[3]); dualf = sys.argv[4]
sys.argv = [sys.argv[0], 'noop2', tag]
import k3admm as A
from famsdp import Kern, mode_tensor, phis_q
from elimk import single_Y
st = A.structure(); boff = A.layout(st); n = st['n']; d = A.D(tag); c = float(np.load(os.path.join(d, 'lin.npz'))['c'])
w = np.load(dualf); Sfull = (-float(w['rho']) * w['U']).astype(np.complex64); del w; Sfull = (0.5 * (Sfull + Sfull.conj().T)).astype(np.complex64)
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
S0 = int(np.load(os.path.join(d, 'X.npz'))['S0']); LF = float(json.load(open(os.path.join(d, 'psi_lip.json')))['Lambda_F'])
K = Kern([(np.pi / 2, np.pi / 2)] * 7, cut=1e-7); W, sig = mode_tensor(K, 1.0); tail = (K.cut + 1e-8) * K.NORM2; del K
sigc = np.where(sig > 0, c, sig); A.res('kern')
def lam(ps):
    X = np.tensordot(W, phis_q(np.array([np.sin(ps), 0, np.cos(ps), 0]))[0], axes=([S0], [0])).reshape(n, -1)
    Dm = (X * sigc) @ X.conj().T; del X; Dm = 0.5 * (Dm + Dm.conj().T); Dm[np.diag_indices(n)] -= tail / n
    Dm -= Sfull
    T = to_T(Dm); del Dm; E = PVt(T); rv = float(np.linalg.norm(PVt(E.copy()) - E)); F = from_T(E); del E
    F += Sfull
    F = 0.5 * (F + F.conj().T); ev = np.linalg.eigvalsh(F); del F
    er = float(10 * n * np.finfo(float).eps * np.abs(ev).max()); return float(ev[0]), er, rv
"""Bidirectional rigorous* cover around ψ_k from a full-space dual: down to lo_target, then up until failure (radius r = (λ - err)/Λ_F)."""
def march(start, sgn, stop):
    ps = start; edge = start; pts = []
    while True:
        lm, er, rv = lam(ps); r = (lm - er - rv) / LF; pts.append(dict(psi=ps, lmin=lm, eig_err=er, resid=rv, radius=r)); print(pts[-1], flush=True)
        if r <= 0 or sgn * (edge - (ps - sgn * r)) < -1e-15: return edge, pts, False
        edge = ps + sgn * r
        if (sgn < 0 and edge <= stop) or (sgn > 0 and edge >= stop): return edge, pts, True
        ps = ps + sgn * 1.9 * max(r, 1e-4)
lo, p1, okd = march(psik, -1, lo_target); hi, p2, oku = march(psik, +1, np.pi / 2)
out = dict(tag=tag, c=c, S0=S0, psik=psik, dual=dualf, Lambda_F=LF, reached_low=bool(okd), interval=[max(lo, lo_target), hi], pts=p1 + p2)
print('INTERVAL', out['interval'], 'reached_low', okd, flush=True)
json.dump(out, open(os.path.join(d, f'psi_cover2_{psik}.json'), 'w'), indent=1); A.res('end')
