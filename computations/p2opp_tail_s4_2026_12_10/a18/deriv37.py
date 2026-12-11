"""A37: exact t0-derivative of G'(t0, 0) (S = 2, c0 = 0.715, psi = pi/2, K-real n = 2744) at t0 = pi/4, and the ingredients of an analytic
Lipschitz bound.  Structure (proved by construction from build25.py / kern.py / mgap.py):
  T(t0) = T_ex(t0) block-diagonal over charge blocks b, T_ex(t0) = sum_{|q|<=6} e^{i q t0} T_q   (twist enters ONLY via e^{i t0 (2a - t)}, t <= 6)
  M(t0) = (c+1) P_0 - |T|^7 / lam0^7       (P_0 Perron projector of block (0,0), lam0 = top eigenvalue = ||T||; modes |lam/lam0|^7 < cut dropped)
  H(t0) = Phi D M D Phi^*  - (tau/n) I,   G'(t0) = kreal(P_V Re H, P_V Im H)     (Phi = contraction with phi(q), D = diag(kh): t0-INDEPENDENT)
  => dG' = kreal(P_V Re dH, P_V Im dH), dH = Phi D dM D Phi^*, and
  dM = (c+1) (R_0 dT P_0 + P_0 dT R_0) + 7 (dlam0/lam0) |T|^7/lam0^7 - V (F o V^* dT V) V^* / lam0^7,
  dlam0 = v0^* dT v0 (Hellmann-Feynman), R_0 = sum_{k != 0} v_k v_k^*/(lam0 - lam_k) (block (0,0)), F_jk = divided difference of |x|^7 (Daleckii-Krein).
Inputs: texb T(pi/4) (rebuilt with texb22.py in /tmp/ym35/tq37; the A34 data34/tq40 texb file is no longer on disk), dT(pi/4) (texd37 build, /tmp/ym35/td37), T(pi/4 +- h) (/tmp/ym35/tp37, tm37), nodes 0, pi/2, pi (data27/tc00, tch0, tcp0).
NUMERIC (float) checks; writes deriv37.json.  Nothing binary committed."""
import numpy as np, scipy.linalg as sl, scipy.sparse as sp, sys, os, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); t00 = time.time()
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01'); import blocks as BL
sys.path.insert(0, '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'); from common import phis_q
sys.path.insert(0, HERE); os.environ.setdefault('DATA25', os.path.join(HERE, 'data27', 'kc00')); os.environ.setdefault('BTAG', 'kc00')
from common25 import dd, kreal, n, res
c = 0.715; h = float(os.environ.get('H37', '1e-4')); cut = 1e-7; keys = BL.keys; d = 14
def rdr(D, row=1):
    off = np.load(os.path.join(D, 'texb_SP4_off.npy')); tot = int(off[-1]); f = open(os.path.join(D, 'texb_SP4.bin'), 'rb')
    def g(b):
        m = len(BL.BLK[keys[b]]); f.seek((row * tot + int(off[b])) * 16); A = np.frombuffer(f.read(m * m * 16), np.complex128).reshape(m, m).copy(); return 0.5 * (A + A.conj().T)
    return g
Tq, dTq, Tp, Tm = rdr('/tmp/ym35/tq37'), rdr('/tmp/ym35/td37'), rdr('/tmp/ym35/tp37'), rdr('/tmp/ym35/tm37')
b00 = keys.index((0, 0)); nb = len(keys); out = dict(c=c, h=h, cut=cut, twist='(pi/4, 0)', psi=np.pi / 2)
def f7(x): return np.abs(x) ** 7
def dd7(a, b):     # divided difference of |x|^7
    D = a[:, None] - b[None, :]; same = np.abs(D) < 1e-12 * (np.abs(a[:, None]) + np.abs(b[None, :]) + 1e-300)
    return np.where(same, 7 * np.abs(a[:, None]) ** 6 * np.sign(a[:, None]), (f7(a)[:, None] - f7(b)[None, :]) / np.where(same, 1, D))
# pass 1: spectra at pi/4, Perron data
lamP, VP = np.linalg.eigh(Tq(b00)); lam0 = float(lamP[-1]); v0 = VP[:, -1]; del VP     # eigvecs of other blocks recomputed in pass 2 (memory)
gap = float(lamP[-1] - lamP[-2]); dist = float(np.min(np.abs(lamP[-1] - lamP[:-1])))
out.update(lam0=lam0, perron_gap=gap, perron_dist_min=dist, lam1_over_lam0=float(lamP[-2] / lam0))
dT00 = dTq(b00); dlam0 = float(np.real(v0.conj() @ dT00 @ v0))
l0p = float(np.linalg.eigvalsh(Tp(b00))[-1]); l0m = float(np.linalg.eigvalsh(Tm(b00))[-1])
out.update(dlam0_HF=dlam0, dlam0_FD=(l0p - l0m) / (2 * h))
# pass 2: dT checks, dM per block, Phi D (.) D Phi^* accumulation
S0 = int(np.load('/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02/results/k3/ex9149/X.npz')['S0'])
ph = phis_q(np.array([1.0, 0, 0, 0]))[0]; out['phi_norm2'] = float(np.sum(np.abs(ph) ** 2)); out['S0'] = S0
kh = BL.kh; out['kh_max'] = float(np.abs(kh).max())
Hd = np.zeros((n, n), complex); Hm = np.zeros((n, n), complex)
normT = 0.0; nneg = 0; dT_op = 0; dT_fro = 0; dT_fd_rel = 0; dM_op = 0; dMfd = []; terms = dict(perron=0.0, lam=0.0, dk=0.0)
order = sorted(range(nb), key=lambda b: -len(BL.BLK[keys[b]])); fdset = set([b00] + [b for b in order if len(BL.BLK[keys[b]]) <= 400][:3])   # FD checks: Perron block + 3 blocks of size <= 400 (memory, 1 GiB cap)
def Mof(lam, V, isP, l0, keepcut):
    w = -f7(lam) / l0 ** 7
    if keepcut: w = np.where(np.abs(w) >= cut, w, 0.0)
    if isP: w[-1] = c   # Perron column: weight +c, i.e. (c+1) P0 - |T|^7/lam0^7 on the Perron line
    return (V * w) @ V.conj().T
for b in range(nb):
    I = BL.BLK[keys[b]]; lam, V = np.linalg.eigh(Tq(b)); dT = dTq(b); normT = max(normT, float(np.abs(lam).max())); nneg += int((lam < 0).sum())
    ev = np.linalg.eigvalsh(dT); dT_op = max(dT_op, float(np.abs(ev).max())); dT_fro = max(dT_fro, float(np.linalg.norm(dT)))
    if b in fdset:
        fd = (Tp(b) - Tm(b)) / (2 * h); dT_fd_rel = max(dT_fd_rel, float(np.abs(fd - dT).max() / np.abs(dT).max())); del fd
    Vd = V.conj().T @ dT @ V
    F = dd7(lam, lam) / lam0 ** 7
    DK = V @ (F * Vd) @ V.conj().T; del F, Vd; terms['dk'] = max(terms['dk'], float(np.abs(np.linalg.eigvalsh(DK)).max()))
    dM = 7 * (dlam0 / lam0) * ((V * (f7(lam) / lam0 ** 7)) @ V.conj().T); dM -= DK; del DK
    terms['lam'] = max(terms['lam'], 7 * abs(dlam0) / lam0 * float((f7(lam) / lam0 ** 7).max()))
    if b == b00:
        R0 = (V[:, :-1] / (lam0 - lam[:-1])) @ V[:, :-1].conj().T; x = R0 @ (dT @ v0); dP = np.outer(x, v0.conj()) + np.outer(v0, x.conj())
        dM += (c + 1) * dP; terms['perron'] = (c + 1) * float(np.abs(np.linalg.eigvalsh(dP)).max()); out['dP0_op'] = terms['perron'] / (c + 1)
    dM = 0.5 * (dM + dM.conj().T); dM_op = max(dM_op, float(np.abs(np.linalg.eigvalsh(dM)).max()))
    if b == b00:     # Perron block (large): FD of the Perron projector only (top eigenvector via subset eigh; memory)
        Pp = []
        for Tf in (Tp, Tm):
            _, vv = sl.eigh(Tf(b), subset_by_index=[len(I) - 1, len(I) - 1]); vv = vv[:, 0]; Pp.append(np.outer(vv, vv.conj()))
        fdP = (Pp[0] - Pp[1]) / (2 * h); dMfd.append(dict(block=list(keys[b]), m=len(I), what='dP0', dP0_absmax=float(np.abs(dP).max()), fd_err_absmax=float(np.abs(fdP - dP).max()))); del Pp, fdP
    elif b in fdset:
        Mp = []
        for Tf, l0f in ((Tp, l0p), (Tm, l0m)):
            lf, Vf = np.linalg.eigh(Tf(b)); Mp.append(Mof(lf, Vf, False, l0f, False))
        fdM = (Mp[0] - Mp[1]) / (2 * h); dMfd.append(dict(block=list(keys[b]), m=len(I), what='dM', dM_absmax=float(np.abs(dM).max()), fd_err_absmax=float(np.abs(fdM - dM).max())))
    # Phi D on block b: column (a0..a3) -> row = ravel of the other three axes, value phi[a_S0] kh
    A4 = np.array(np.unravel_index(I, (d,) * 4)); rest = [a for a in range(4) if a != S0]
    rows = np.ravel_multi_index(A4[rest], (d,) * 3); vals = ph[A4[S0]] * kh[I]
    np.add.at(Hd, (rows[:, None], rows[None, :]), vals[:, None] * dM * vals.conj()[None, :])     # X dM X^*: X has one nonzero per column (scatter-add)
    Mb = Mof(lam, V, b == b00, lam0, True); np.add.at(Hm, (rows[:, None], rows[None, :]), vals[:, None] * Mb * vals.conj()[None, :]); del Mb, dM
    if b % 20 == 0: print('block', b, len(I), round(time.time() - t00), flush=True)
np.save('/tmp/ym35/Hd37.npy', Hd); np.save('/tmp/ym35/Hm37.npy', Hm); del Hd, Hm, V, lam, dT; import gc; gc.collect()   # scratch only (not committed)
out.update(normT=normT, lam0_is_normT=bool(abs(normT - lam0) < 1e-12 * lam0), n_neg_eigs=nneg, dT_op_max=dT_op, dT_fro_max=dT_fro, dT_FD_relerr=dT_fd_rel, dM_op=dM_op, dM_terms_op=terms, dM_FD=dMfd); res('blocks')
tau = float(json.load(open(os.path.join(HERE, 'build25_kc00.json')))['tau'])   # (cut + 1e-8) NORM2, t0-independent (static NORM2)
def toG(path, sub):
    Hc = np.load(path); Hr = np.ascontiguousarray(Hc.real); Hi = np.ascontiguousarray(Hc.imag); del Hc
    if sub: Hr[np.diag_indices(n)] -= tau / n
    Hr = 0.5 * (Hr + Hr.T); Hi = 0.5 * (Hi - Hi.T)
    Gr = dd.PVfull(Hr); del Hr; Gi = dd.PVfull(Hi); del Hi; Gp, lk = kreal(Gr, Gi); del Gr, Gi; return 0.5 * (Gp + Gp.T), lk
Gm, lkm = toG('/tmp/ym35/Hm37.npy', True)
G1 = np.fromfile('/tmp/ym35/G1.bin').reshape(n, n); out['recon_G1_absmax_err'] = float(np.abs(Gm - G1).max()); out['G1_absmax'] = float(np.abs(G1).max()); del Gm
dG, lkd = toG('/tmp/ym35/Hd37.npy', False); out['K_leak_dG'] = lkd
e = np.linalg.eigvalsh(dG); out['dG_op'] = float(max(abs(e[0]), abs(e[-1]))); out['dG_spec'] = [float(e[0]), float(e[-1])]; out['dG_fro'] = float(np.linalg.norm(dG)); del e
G0 = np.fromfile('/tmp/ym35/G0.bin').reshape(n, n); G2 = np.fromfile('/tmp/ym35/G2.bin').reshape(n, n)
sec = (G2 - G0) / (np.pi / 2); e = np.linalg.eigvalsh(sec); out['secant_0_pi2_op'] = float(max(abs(e[0]), abs(e[-1])))
cd = (G2 - G0) / (np.pi / 2) - dG; e = np.linalg.eigvalsh(cd); out['secant_minus_dG_op'] = float(max(abs(e[0]), abs(e[-1]))); del cd, G0, G2, sec, e
out['bound_crude'] = dict(PhiD_op2=out['phi_norm2'] * out['kh_max'] ** 2, dM_op=dM_op, bound=out['phi_norm2'] * out['kh_max'] ** 2 * dM_op)
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'deriv37.json'), 'w'), indent=1); print(json.dumps(out)); res('end')
