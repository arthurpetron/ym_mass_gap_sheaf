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
Sfull = np.zeros((n, n), complex)
for b, I in enumerate(st['blocks']):
    Sb = Sv[boff[b]:boff[b + 1]].reshape(len(I), len(I)); Sfull[np.ix_(I, I)] = 0.5 * (Sb + Sb.conj().T)
del Sv
Ys = single_Y()[0]; Bm = np.array([Y.toarray().ravel() for Y in Ys]).astype(complex)
nr = np.linalg.norm(Bm, axis=1); Bm /= nr[:, None]; gram = Bm.conj() @ Bm.T
print('per-link Y basis: max |offdiag gram|', np.abs(gram - np.eye(len(Bm))).max(), flush=True)
Pi1 = Bm.T @ Bm.conj()                                   # vec(M) -> sum_m <B_m, M> B_m  (complex-linear projector, 196x196)
def PV(Am):
    T = Am.reshape(14, 14, 14, 14, 14, 14).transpose(0, 3, 1, 4, 2, 5).reshape(196, 196, 196)
    T = np.einsum('ab,bjk->ajk', Pi1, T); T = np.einsum('ab,ibk->iak', Pi1, T); T = np.einsum('ab,ijb->ija', Pi1, T)
    return T.reshape(14, 14, 14, 14, 14, 14).transpose(0, 2, 4, 1, 3, 5).reshape(n, n)
K = Kern([(np.pi / 2, np.pi / 2)] * 7, cut=1e-7); W, sig = mode_tensor(K, 1.0); tail = (K.cut + 1e-8) * K.NORM2; del K; A.res('kern')
sigc = np.where(sig > 0, c, sig); out = dict(tag=tag, c=c, pts=[])
for ps in psis:
    t = time.time(); q = np.array([np.sin(ps), 0, np.cos(ps), 0])
    X = np.tensordot(W, phis_q(q)[0], axes=([0], [0])).reshape(n, -1)
    G = (X * sigc) @ X.conj().T - tail / n * np.eye(n); G = 0.5 * (G + G.conj().T); del X
    F = Sfull + PV(G - Sfull); F = 0.5 * (F + F.conj().T)
    Lm = F - G; rv = float(np.linalg.norm(PV(Lm)))                               # ||P_V L||_F (should be ~1e-15 relative)
    del G
    ev = np.linalg.eigvalsh(F); lm = float(ev[0]); er = float(10 * n * np.finfo(float).eps * np.abs(ev).max()); del F, Lm
    gl = n * (lm - er - rv); out['pts'].append(dict(psi=ps, lmin=lm, eig_err=er, resid_F=rv, g_lower=gl, certified=bool(gl > 0), secs=time.time() - t))
    print(out['pts'][-1], flush=True); A.res(f'psi{ps}')
json.dump(out, open(os.path.join(d, f'psi_transport_{sys.argv[2]}.json'), 'w'), indent=1)
