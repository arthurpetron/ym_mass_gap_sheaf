"""A25 goal 1: exact-structure checks behind the mirror symmetry (supports the algebraic proof in Addendum 25; NUMERIC checks, float).
 (1) phis_q(q(psi)) is real on the psi-line q = (sin psi, 0, cos psi, 0)  [Wigner d-functions of a real SU(2) matrix];
 (2) Ymat real; R1 Y^t_{ab} R1^T = eps * Y^t_{t-a,t-b} (S = 2, t <= 4): conjugation by j reverses both U(1) charges;
 (3) Pi1 real and (R1 (x) R1) Pi1 (R1 (x) R1)^T = Pi1 (P_V commutes with g1 and with conj, hence with K = g1 o conj);
 (4) T_ex block level: T_ex(a1, a2) = conj T_ex(-a1, -a2) (texb data, off-diagonal (rho, 3 rho));
 (5) G level at the off-diagonal twist: K = g1 o conj commutes with G, g1 / conj / g2 separately fail, G_{-a} = conj G_a = g1 G_a g1.
usage: sym25.py c psi1,psi2,..."""
import numpy as np, sys, os, json, resource
H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H); HERE = os.path.dirname(os.path.abspath(__file__))
argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']
from famsdp import Kern, mode_tensor, phis_q
import kern as KM
from elimk import single_Y
sys.argv = argv
sys.path.insert(0, '/workspace/ladder_wt/scripts/pinned_half_2026_11_30'); import rotor
R = 0.028166; OFF = dict(od=((R, 3 * R), 'data25/od'), odm=((-R, -3 * R), 'data25/odm'))
def _ex_block(key, th):
    for tag, (aa, dd_) in OFF.items():
        if abs(th[0] - np.pi / 2 - aa[0]) < 1e-12 and abs(th[1] - np.pi / 2 - aa[1]) < 1e-12:
            D_ = os.path.join(HERE, dd_); off = np.load(os.path.join(D_, 'texb_SP4_off.npy')); tot = int(off[-1]); b = KM.keys.index(key); m = len(KM.BLK[key])
            with open(os.path.join(D_, 'texb_SP4.bin'), 'rb') as f:
                f.seek((tot + int(off[b])) * 16); return np.frombuffer(f.read(m * m * 16), np.complex128).reshape(m, m).copy()
    raise KeyError(th)
KM.ex_block = _ex_block
c = float(argv[1]); ps = [float(x) for x in argv[2].split(',')]; info = dict(c=c, offsets={k: v[0] for k, v in OFF.items()})
n = 14 ** 3
# (1)
gp = np.linspace(0, 2 * np.pi, 97); Ph = phis_q(np.stack([np.sin(gp), 0 * gp, np.cos(gp), 0 * gp], 1))
info['phis_imag_max'] = float(np.abs(np.imag(Ph)).max()); info['phis_abs_max'] = float(np.abs(Ph).max())
# (2)
def qmul(a, b):
    a0, a1, a2, a3 = np.moveaxis(a, -1, 0); b0, b1, b2, b3 = np.moveaxis(b, -1, 0)
    return np.stack([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0], -1)
rng = np.random.default_rng(3); qs = rng.normal(size=(300, 4)); qs /= np.linalg.norm(qs, axis=1)[:, None]; Pq = phis_q(qs)
def Rmat(a, b):
    q2 = qmul(qmul(np.broadcast_to(a, qs.shape), qs), np.broadcast_to(b, qs.shape)); Rt, *_ = np.linalg.lstsq(Pq, phis_q(q2), rcond=None); return Rt.T
R1c = Rmat(np.array([0, 0, 1., 0]), np.array([0, 0, -1., 0])); R2c = Rmat(np.array([0, 1., 0, 0]), np.array([0, 1., 0, 0]))
info['R1_imag'] = float(np.abs(R1c.imag).max()); R1 = R1c.real; R2 = R2c.real
info['R1_entries'] = sorted(set(np.round(R1[np.abs(R1) > 1e-9], 12).tolist()))
info['R1_orth_invol'] = [float(np.abs(R1 @ R1.T - np.eye(14)).max()), float(np.abs(R1 @ R1 - np.eye(14)).max())]
yres = 0.0; yim = 0.0; eps = {}
for t in range(5):
    for a in range(t + 1):
        for b in range(t + 1):
            Y = rotor.Ymat(2, t, a, b).toarray(); yim = max(yim, float(np.abs(np.imag(Y)).max())); Y = np.real(Y)
            Z = R1 @ Y @ R1.T; Yp = np.real(rotor.Ymat(2, t, t - a, t - b).toarray())
            s = np.sign(np.sum(Z * Yp)) if np.abs(Yp).max() > 0 else 1.0; eps[f'{t}{a}{b}'] = int(s)
            yres = max(yres, float(np.abs(Z - s * Yp).max()))
info['Ymat_imag_max'] = yim; info['R1_Y_R1T_minus_epsY_flip'] = yres; info['eps_signs_all_pm1'] = sorted(set(eps.values()))
info['ph_identity'] = 'conj(e^{i t1(2b-t)} e^{i t0(2a-t)}) = e^{i(pi-t1)(2b-t)} e^{i(pi-t0)(2a-t)} since e^{i pi (2a+2b-2t)} = 1'
# (3)
Ys = single_Y()[0]; Bc = np.array([Y.toarray().ravel() for Y in Ys]); info['singleY_imag_max'] = float(np.abs(np.imag(Bc)).max())
Bm = np.real(Bc) / np.linalg.norm(np.real(Bc), axis=1)[:, None]; Pi1 = Bm.T @ Bm
RR = np.kron(R1, R1); info['Pi1_g1_commutator'] = float(np.abs(RR @ Pi1 @ RR.T - Pi1).max()); info['Pi1_rank'] = int(round(np.trace(Pi1)))
# (4)
offs = np.load(os.path.join(HERE, 'data25/od/texb_SP4_off.npy')); tot = int(offs[-1]); blk = 0.0; rel = 0.0; imag = 0.0
for b, key in enumerate(KM.keys):
    m = len(KM.BLK[key]); vals = []
    for tag in ('od', 'odm'):
        with open(os.path.join(HERE, OFF[tag][1], 'texb_SP4.bin'), 'rb') as f:
            f.seek((tot + int(offs[b])) * 16); vals.append(np.frombuffer(f.read(m * m * 16), np.complex128).reshape(m, m))
    blk = max(blk, float(np.abs(vals[0] - vals[1].conj()).max())); imag = max(imag, float(np.abs(vals[0].imag).max())); rel = max(rel, float(np.abs(vals[0]).max()))
info['Tex_od_minus_conj_odm_max'] = blk; info['Tex_od_imag_max'] = imag; info['Tex_abs_max'] = rel
print(json.dumps(info), flush=True)
# (5)
S0 = int(np.load(os.path.join(H, 'results/k3/ex9149/X.npz'))['S0']); Xs = {}; taus = {}
for tag, (aa, _) in OFF.items():
    K = Kern([(np.pi / 2 + aa[0], np.pi / 2 + aa[1])] * 7, cut=1e-7); W, sig = mode_tensor(K, 1.0); taus[tag] = (K.cut + 1e-8) * K.NORM2
    info.setdefault('lam0', {})[tag] = float(K.s0); del K
    for p in ps: Xs[tag, p] = np.ascontiguousarray(np.tensordot(W, phis_q(np.array([np.sin(p), 0, np.cos(p), 0]))[0], axes=([S0], [0])).reshape(n, -1))
    info.setdefault('m_modes', {})[tag] = int(W.shape[-1]); del W
def dw(X): w = -np.ones(X.shape[1]); w[0] = c; return w
def g1(X): T = X.reshape(14, 14, 14, -1); return np.einsum('ia,jb,kc,abcm->ijkm', R1, R1, R1, T, optimize=True).reshape(n, -1)
def g2(X): T = X.reshape(14, 14, 14, -1); return np.einsum('ia,jb,kc,cbam->ijkm', R2, R2, R2, T, optimize=True).reshape(n, -1)
def inner(A, B):
    (XA, wA, tA), (XB, wB, tB) = A, B; C = XA.conj().T @ XB
    t = np.real(np.trace((wA[:, None] * C) @ (wB[:, None] * C.conj().T)))
    return t - tB * np.real(np.sum(wA * np.sum(np.abs(XA) ** 2, 0))) - tA * np.real(np.sum(wB * np.sum(np.abs(XB) ** 2, 0))) + tA * tB * n
def rdist(A, B): aa = inner(A, A); return float(np.sqrt(max(aa + inner(B, B) - 2 * inner(A, B), 0) / aa))
rows = []
for p in ps:
    A = {t: (Xs[t, p], dw(Xs[t, p]), taus[t]) for t in OFF}; X, w, t = A['od']
    row = dict(psi=p, K_g1conj=rdist(A['od'], (g1(X).conj(), w, t)), g1=rdist(A['od'], (g1(X), w, t)), conj=rdist(A['od'], (X.conj(), w, t)),
               g2=rdist(A['od'], (g2(X), w, t)), g2conj=rdist(A['od'], (g2(X).conj(), w, t)), g12=rdist(A['od'], (g1(g2(X)), w, t)),
               odm_vs_conj_od=rdist(A['odm'], (X.conj(), w, t)), odm_vs_g1_od=rdist(A['odm'], (g1(X), w, t)))
    rows.append(row); print(json.dumps(row), flush=True)
info['G_level'] = rows
r_ = resource.getrusage(resource.RUSAGE_SELF); info.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024)
json.dump(info, open(os.path.join(HERE, 'sym25.json'), 'w'), indent=1); print('done', info['cpu_s'], info['maxrss_MiB'])
