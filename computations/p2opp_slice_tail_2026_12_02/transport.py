"""θ-transport of ONE family certificate (centre, S0=0, c): L fixed from the centre ADMM dual; at other static twists θ compute
λ_min(G_c(θ) + L) blockwise (rigorous* at each sampled θ: L ⊥ V_F unchanged, G_c(θ) recomputed, Weyl allowance) and ||G_c(θ) - G_c(θc)||_op.
Usage: transport.py tag 'a1,b1;a2,b2;...'  (offsets from π/2)."""
import numpy as np, sys, os, json
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
tag, pts = sys.argv[1], sys.argv[2]
sys.argv = [sys.argv[0], 'verify_noop', tag]
import k3admm as A                                            # module-level: cmd 'verify_noop' does nothing
from famsdp import Kern, mode_tensor, phis_q, slice_q
st = A.structure(); boff = A.layout(st); n = st['n']; d = A.D(tag)
Gb, c, tail, Z = A.gc_blocks(st); C = A.flat(Gb); Vm, dg = A.load_V()
w = np.load(os.path.join(d, 'admm_ckpt.npz')); S = -float(w['rho']) * w['U']; S = A.flat([0.5 * (b + b.conj().T) for b in A.blocks_of(S, st, boff)])
R = S - C; L = R - Vm @ A.coef(Vm, dg, R); del R
L = A.flat([0.5 * (b + b.conj().T) for b in A.blocks_of(L, st, boff)])
resid = float(np.linalg.norm(np.real(Vm.T @ np.conj(L))) / np.sqrt(dg.min() * 0.999))
lb0 = A.lmin_blocks(C + L, st, boff); out = dict(tag=tag, c=c, centre_lmin=min(x[0] for x in lb0), resid=resid, pts=[])
print('centre', out['centre_lmin'], flush=True)
for p in pts.split(';'):
    a, b = [float(x) for x in p.split(',')]; th = (np.pi / 2 + a, np.pi / 2 + b)
    K = Kern([th] * 7, cut=1e-7); W, sig = mode_tensor(K, 1.0); tl = (K.cut + 1e-8) * K.NORM2
    Wt = np.tensordot(W, phis_q(slice_q(0.0))[0], axes=([0], [0])); X = Wt.reshape(-1, Wt.shape[-1]); del W, Wt, K
    sigc = np.where(sig > 0, c, sig)
    Gt = A.flat([0.5 * (g + g.conj().T) for g in [np.einsum('ik,k,jk->ij', X[I], sigc, X[I].conj()) - tl / n * np.eye(len(I)) for I in st['blocks']]])
    lb = A.lmin_blocks(Gt + L, st, boff); dG = max(float(np.abs(np.linalg.eigvalsh(b)).max()) for b in A.blocks_of(Gt - C, st, boff))
    lm = min(x[0] for x in lb); er = max(x[1] for x in lb); gl = n * (lm - er - resid)
    # S-fixed transport: L(θ) = P_perp(S - G(θ)),  G(θ) + L(θ) = S + P_V(G(θ) - S)
    Lt = (S - Gt); Lt = Lt - Vm @ A.coef(Vm, dg, Lt); Lt = A.flat([0.5 * (b_ + b_.conj().T) for b_ in A.blocks_of(Lt, st, boff)])
    rs = float(np.linalg.norm(np.real(Vm.T @ np.conj(Lt))) / np.sqrt(dg.min() * 0.999)); lbs = A.lmin_blocks(Gt + Lt, st, boff)
    PdG = Vm @ A.coef(Vm, dg, Gt - C); pdg = max(float(np.abs(np.linalg.eigvalsh(0.5 * (b_ + b_.conj().T))).max()) for b_ in A.blocks_of(PdG, st, boff))
    lms = min(x[0] for x in lbs); gls = n * (lms - max(x[1] for x in lbs) - rs)
    out['pts'].append(dict(off=[a, b], lmin_Lfixed=lm, g_lower_Lfixed=gl, dG_op=dG, lmin_Sfixed=lms, g_lower_Sfixed=gls, certified_Sfixed=bool(gls > 0), PV_dG_op=pdg)); print(out['pts'][-1], flush=True); A.res(p)
json.dump(out, open(os.path.join(d, 'transport_S.json'), 'w'), indent=1)
