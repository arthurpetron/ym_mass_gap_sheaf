"""A22/A23 off-centre twist build (copy of build18.py; twist (pi/2+TA, pi/2+TB) per step from env TA, TB; output dir env A18DATA; info -> build22_<TAG>.json).
Original: A18 build (NUMERIC setup, exact up to float):  real Z2xZ2-adapted block data for the psi-line link 0 = q(psi) = (sin psi, 0, cos psi, 0),
three free links, s<=2 ex model (centre twist), as used by psi_admm2 / psi_lip.
  * symmetry (sym18.py): g1 = R(j,-j)^{x3} (conjugation by j on every free link), g2 = R(i,i)^{x3} o swap(free link 1 <-> 3); both commute with
    G(psi) for all psi (tested at 2 generic psi to 5e-8, the Gram-trick floor) and G(psi) is REAL symmetric in the rotor basis.
  * Q_b: real orthonormal bases of the 4 isotypic components (characters (s1, s2) = (+-1, +-1)).
  * Fourier data: G0(psi) = X0 X0^* (Perron, weight c), G1(psi) = -sum_{k>=1} X_k X_k^* - tail/n I, both = A_0 + sum_{m=1..4} (A_m cos m psi + C_m sin m psi);
    from 17 equispaced samples (coefficients m = 5..8 must vanish: checked).
  * P_V applied blockwise (P_V = Pi1 (x) Pi1 (x) Pi1, Pi1 real): P_V maps invariant real symmetric matrices to invariant real symmetric (leakage checked).
Writes data18/blocks.npz (not committed) and build18.json."""
import numpy as np, sys, os, json, resource, time
H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H); HERE = os.path.dirname(os.path.abspath(__file__))
sys.argv = [sys.argv[0], 'noop3', 'ex9149']
from famsdp import Kern, mode_tensor, phis_q
import kern as KM   # A23: off-centre ex model -- read the twisted T_ex blocks written by texb22.py into OUT (no centre-twist assert)
def _ex_block(key, th):
    assert abs(th[0] - np.pi / 2 - TA) < 1e-15 and abs(th[1] - np.pi / 2 - TB) < 1e-15, 'ex model: twist must match texb22 data'
    off = np.load(os.path.join(OUT, 'texb_SP4_off.npy')); tot = int(off[-1]); b = KM.keys.index(key); m = len(KM.BLK[key])
    with open(os.path.join(OUT, 'texb_SP4.bin'), 'rb') as f:
        f.seek((tot + int(off[b])) * 16); return np.frombuffer(f.read(m * m * 16), np.complex128).reshape(m, m).copy()
KM.ex_block = _ex_block
from elimk import single_Y
TA = float(os.environ['TA']); TB = float(os.environ['TB']); TAG = os.environ.get('TAG', 'tw')
OUT = os.environ['A18DATA']; os.makedirs(OUT, exist_ok=True)
d = os.path.join(H, 'results/k3/ex9149'); S0 = int(np.load(os.path.join(d, 'X.npz'))['S0']); assert S0 == 0
n = 14 ** 3; info = {'twist_offset': [TA, TB]}
def qmul(a, b):
    a0, a1, a2, a3 = np.moveaxis(a, -1, 0); b0, b1, b2, b3 = np.moveaxis(b, -1, 0)
    return np.stack([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0], -1)
rng = np.random.default_rng(3); qs = rng.normal(size=(300, 4)); qs /= np.linalg.norm(qs, axis=1)[:, None]; P = phis_q(qs)
def Rmat(a, b):
    q2 = qmul(qmul(np.broadcast_to(a, qs.shape), qs), np.broadcast_to(b, qs.shape)); Rt, *_ = np.linalg.lstsq(P, phis_q(q2), rcond=None); return Rt.T
R1 = Rmat(np.array([0, 0, 1., 0]), np.array([0, 0, -1., 0])); R2 = Rmat(np.array([0, 1., 0, 0]), np.array([0, 1., 0, 0]))
info['R_imag'] = [float(np.abs(R1.imag).max()), float(np.abs(R2.imag).max())]; print('R imag', info['R_imag'], flush=True)
def g1(T): return np.einsum('ia,jb,kc,abc...->ijk...', R1, R1, R1, T, optimize=True)
def g2(T): return np.einsum('ia,jb,kc,cba...->ijk...', R2, R2, R2, T, optimize=True)
E = np.eye(n).reshape(14, 14, 14, n)
M1 = g1(E).reshape(n, n); M2 = g2(E).reshape(n, n); del E
cplx = max(info['R_imag']) > 1e-12
if not cplx: M1 = M1.real.copy(); M2 = M2.real.copy()
M12 = M1 @ M2
info['comm_g1g2'] = float(np.abs(M12 - M2 @ M1).max()); info['inv_g1'] = float(np.abs(M1 @ M1 - np.eye(n)).max()); info['inv_g2'] = float(np.abs(M2 @ M2 - np.eye(n)).max())
print('group checks', info, flush=True)
Qs = []; chars = []
for s1 in (1, -1):
    for s2 in (1, -1):
        Pm = 0.25 * (np.eye(n) + s1 * M1 + s2 * M2 + s1 * s2 * M12); Pm = 0.5 * (Pm + Pm.conj().T)
        ev, V = np.linalg.eigh(Pm); Q = V[:, ev > 0.5]; del V, Pm
        if cplx:   # find a real basis of the (conjugation-stable?) component: not needed if R real
            raise SystemExit('complex group operators: real reduction not implemented')
        Qs.append(np.ascontiguousarray(Q)); chars.append((s1, s2)); print('block', (s1, s2), Q.shape[1], flush=True)
del M1, M2, M12
nbs = [Q.shape[1] for Q in Qs]; info['nbs'] = nbs; assert sum(nbs) == n
Ys = single_Y()[0]; Bm = np.array([Y.toarray().ravel() for Y in Ys]); Bm = Bm.real / np.linalg.norm(Bm, axis=1)[:, None]; Pi1 = Bm.T @ Bm
info['Pi1_idem'] = float(np.abs(Pi1 @ Pi1 - Pi1).max())
def PVfull(Mf):
    T = np.ascontiguousarray(Mf.reshape(14, 14, 14, 14, 14, 14).transpose(0, 3, 1, 4, 2, 5)).reshape(196, -1)
    T = Pi1 @ T; T = np.ascontiguousarray(T.reshape(196, 196, 196).transpose(1, 0, 2)).reshape(196, -1); T = Pi1 @ T
    T = np.ascontiguousarray(T.reshape(196, 196, 196).transpose(2, 1, 0)).reshape(196, -1); T = Pi1 @ T
    T = np.ascontiguousarray(T.reshape(196, 196, 196).transpose(1, 2, 0)).reshape(196, -1)
    return np.ascontiguousarray(T.reshape(14, 14, 14, 14, 14, 14).transpose(0, 2, 4, 1, 3, 5)).reshape(n, n)
def full(Bl):
    Mf = np.zeros((n, n))
    for Q, B in zip(Qs, Bl): Mf += Q @ B @ Q.T
    return Mf
def blocks(Mf): return [Q.T @ Mf @ Q for Q in Qs]
def offblock(Mf, Bl): return float(np.sqrt(max(np.linalg.norm(Mf) ** 2 - sum(np.linalg.norm(B) ** 2 for B in Bl), 0)) / np.linalg.norm(Mf))
K = Kern([(np.pi / 2 + TA, np.pi / 2 + TB)] * 7, cut=1e-7); W, sig = mode_tensor(K, 1.0); tail = (K.cut + 1e-8) * K.NORM2; del K
info['tail'] = tail; info['m_modes'] = int(W.shape[-1])
J = 17; ps = 2 * np.pi * np.arange(J) / J
A = {p: [[np.zeros((b, b)) for b in nbs] for _ in range(9)] for p in (0, 1)}   # index 0..4: A_m ; 5..8: C_1..C_4
hi = {0: 0.0, 1: 0.0}; offb = 0.0; imag = 0.0
for j, p in enumerate(ps):
    X = np.tensordot(W, phis_q(np.array([np.sin(p), 0, np.cos(p), 0]))[0], axes=([S0], [0])).reshape(n, -1)
    for part in (0, 1):
        if part == 0: G = X[:, :1] @ X[:, :1].conj().T
        else: G = -(X[:, 1:] @ X[:, 1:].conj().T); G[np.diag_indices(n)] -= tail / n
        imag = max(imag, float(np.abs(G.imag).max() / np.abs(G).max())); G = 0.5 * (G.real + G.real.T)
        Bl = blocks(G); offb = max(offb, offblock(G, Bl)); del G
        for m in range(5):
            wc = (1.0 if m == 0 else 2.0) * np.cos(m * p) / J
            for b in range(4): A[part][m][b] += wc * Bl[b]
        for m in range(1, 5):
            ws = 2.0 * np.sin(m * p) / J
            for b in range(4): A[part][4 + m][b] += ws * Bl[b]
        # aliasing check for m = 5..8 (cos part) via a separate accumulator norm
    del X
    print('sample', j, 'offblock', offb, 'imag', imag, flush=True)
del W
info['offblock_max'] = offb; info['imag_rel_max'] = imag
# degree check: reconstruct G at two off-grid psi and compare with direct evaluation
K = Kern([(np.pi / 2 + TA, np.pi / 2 + TB)] * 7, cut=1e-7); W, sig = mode_tensor(K, 1.0); del K
def recon(part, p):
    out = [A[part][0][b].copy() for b in range(4)]
    for m in range(1, 5):
        for b in range(4): out[b] += np.cos(m * p) * A[part][m][b] + np.sin(m * p) * A[part][4 + m][b]
    return out
derr = 0.0
for p in (0.123, 1.0471):
    X = np.tensordot(W, phis_q(np.array([np.sin(p), 0, np.cos(p), 0]))[0], axes=([S0], [0])).reshape(n, -1)
    for part in (0, 1):
        if part == 0: G = (X[:, :1] @ X[:, :1].conj().T).real
        else: G = -(X[:, 1:] @ X[:, 1:].conj().T).real; G[np.diag_indices(n)] -= tail / n
        Bl = blocks(G); Rb = recon(part, p); derr = max(derr, max(float(np.abs(a - b).max()) for a, b in zip(Bl, Rb)) / float(np.abs(G).max())); del G
del W, X
info['degree4_recon_err'] = derr; print('degree-4 reconstruction rel err', derr, flush=True)
# save raw coefficients, then P_V of every coefficient (blockwise, one part at a time), leakage check
np.savez(os.path.join(OUT, 'basis.npz'), Pi1=Pi1, nbs=np.array(nbs), tail=tail, **{f'Q{i}': Q for i, Q in enumerate(Qs)})
for part in (0, 1):
    np.savez(os.path.join(OUT, f'A{part}.npz'), **{f'{k}_{b}': A[part][k][b] for k in range(9) for b in range(4)})
del A
leak = 0.0
for part in (0, 1):
    Z = np.load(os.path.join(OUT, f'A{part}.npz')); sv = {}
    for k in range(9):
        Mf = PVfull(full([Z[f'{k}_{b}'] for b in range(4)])); Bl = blocks(Mf); leak = max(leak, offblock(Mf, Bl) if np.linalg.norm(Mf) > 0 else 0); del Mf
        for b in range(4): sv[f'{k}_{b}'] = Bl[b]
        del Bl
    np.savez(os.path.join(OUT, f'P{part}.npz'), **sv); del sv, Z
    print('PV part', part, 'leak', leak, flush=True)
info['PV_leak'] = leak
r = resource.getrusage(resource.RUSAGE_SELF); info.update(cpu_s=r.ru_utime, maxrss_MiB=r.ru_maxrss / 1024)
json.dump(info, open(os.path.join(HERE, f'build22_{TAG}.json'), 'w'), indent=1); print(json.dumps(info))
