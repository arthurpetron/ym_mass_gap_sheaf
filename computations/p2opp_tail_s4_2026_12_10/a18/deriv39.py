"""A39: (2a) the M = c P_0 - R split of dG'/dt0 at (pi/4, 0) through P_V, and (2b) a numeric second derivative d^2 G'/dt0^2 at (pi/4, 0)
for the chord-interpolation Weyl bound (S = 2, c0 = 0.715, psi = pi/2, K-real n = 2744).  NUMERIC (float) unless noted.
Proved identity (A38): |T|^7/lam0^7 = P_0 + R, R = sum_{k>=1} (lam_k/lam0)^7 P_k (|lam_k|^7 for every block), so M = c P_0 - R and dM = c dP_0 - dR,
  dP_0 = x v0^* + v0 x^*, x = R_0 dT v0;  dR = DK - 7 (dlam0/lam0) |T|^7/lam0^7 - [b = (0,0)] dP_0  (DK = V (F o V^* dT V) V^* / lam0^7, Daleckii-Krein).
  dH_cP0 = c (a b^* + b a^*) (a = X x, b = X v0, X = Phi D), dH_R = dH_cP0 - dH, and P_V-images via kreal(P_V Re, P_V Im) (linear).
(2b) G'_full(t0) = kreal(P_V Phi D M_full(t0) D Phi^*) with M_full = c P_0 - R WITHOUT the 1e-7 mode cut and without the tau shift (the cut family is
  not C^2 in t0; the smooth family differs from the certified one by <= cut-level terms, reported).  Central second differences at delta = 1e-4, 2e-4
  from texb builds at pi/4 + {0, +-1e-4 (A37 tp37/tm37), +-2e-4 (A39 tp39/tm39)}.  Scratch in /tmp/ym35 only.  Writes deriv39.json."""
import numpy as np, sys, os, json, time, resource, gc, math
HERE = os.path.dirname(os.path.abspath(__file__)); t00 = time.time()
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01'); import blocks as BL
sys.path.insert(0, '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'); from common import phis_q
sys.path.insert(0, HERE); os.environ.setdefault('DATA25', os.path.join(HERE, 'data27', 'kc00')); os.environ.setdefault('BTAG', 'kc00')
from common25 import dd, kreal, n, res
c = 0.715; keys = BL.keys; d = 14; b00 = keys.index((0, 0)); nb = len(keys); dl = 1e-4; out = dict(c=c, twist='(pi/4, 0)', psi=np.pi / 2, delta=[dl, 2 * dl])
def rdr(D, row=1):
    off = np.load(os.path.join(D, 'texb_SP4_off.npy')); tot = int(off[-1]); f = open(os.path.join(D, 'texb_SP4.bin'), 'rb')
    def g(b):
        m = len(BL.BLK[keys[b]]); f.seek((row * tot + int(off[b])) * 16); A = np.frombuffer(f.read(m * m * 16), np.complex128).reshape(m, m).copy(); return 0.5 * (A + A.conj().T)
    return g
S0 = int(np.load('/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02/results/k3/ex9149/X.npz')['S0'])
ph = phis_q(np.array([1.0, 0, 0, 0]))[0]; kh = BL.kh
def Xmap(b):
    I = BL.BLK[keys[b]]; A4 = np.array(np.unravel_index(I, (d,) * 4)); rest = [a for a in range(4) if a != S0]
    return np.ravel_multi_index(A4[rest], (d,) * 3), ph[A4[S0]] * kh[I]
rows0, vals0 = Xmap(b00)
def Xv(y): z = np.zeros(n, complex); np.add.at(z, rows0, vals0 * y); return z
def op(A): e = np.linalg.eigvalsh(A); return float(max(abs(e[0]), abs(e[-1])))
def toG(H):
    Hr = np.ascontiguousarray(H.real); Hi = np.ascontiguousarray(H.imag); Hr = 0.5 * (Hr + Hr.T); Hi = 0.5 * (Hi - Hi.T)
    Gr = dd.PVfull(Hr); del Hr; Gi = dd.PVfull(Hi); del Hi; G, lk = kreal(Gr, Gi); del Gr, Gi; return 0.5 * (G + G.T), lk
def f7(x): return np.abs(x) ** 7
def dd7(a, b):
    D = a[:, None] - b[None, :]; same = np.abs(D) < 1e-12 * (np.abs(a[:, None]) + np.abs(b[None, :]) + 1e-300)
    return np.where(same, 7 * np.abs(a[:, None]) ** 6 * np.sign(a[:, None]), (f7(a)[:, None] - f7(b)[None, :]) / np.where(same, 1, D))
# ---------------- (2a) ----------------
Tq, dTq = rdr('/tmp/ym35/tq37'), rdr('/tmp/ym35/td37')
lam, V = np.linalg.eigh(Tq(b00)); lam0 = float(lam[-1]); v0 = V[:, -1].copy(); dT0 = dTq(b00); dlam0 = float(np.real(v0.conj() @ dT0 @ v0))
R0 = (V[:, :-1] / (lam0 - lam[:-1])) @ V[:, :-1].conj().T; x = R0 @ (dT0 @ v0); del R0, V, dT0; gc.collect()
dP0 = np.outer(x, v0.conj()) + np.outer(v0, x.conj()); out['perron'] = dict(lam0=lam0, gap=float(lam0 - lam[-2]), dlam0=dlam0, dx0=float(np.linalg.norm(x)), dP0_op=op(dP0)); del dP0
Rop = 0.0; dRop = 0.0; dRop_b00 = 0.0; R_arg = None; dT7op = 0.0
for b in range(nb):
    lb, Vb = np.linalg.eigh(Tq(b)); dT = dTq(b); w = f7(lb) / lam0 ** 7
    Vd = Vb.conj().T @ dT @ Vb; DK = Vb @ ((dd7(lb, lb) / lam0 ** 7) * Vd) @ Vb.conj().T; del Vd, dT
    dT7 = DK - 7 * (dlam0 / lam0) * ((Vb * w) @ Vb.conj().T); del DK; dT7 = 0.5 * (dT7 + dT7.conj().T); dT7op = max(dT7op, op(dT7))
    if b == b00:
        w[-1] = 0.0; dR = dT7 - (np.outer(x, v0.conj()) + np.outer(v0, x.conj()))
    else: dR = dT7
    del dT7
    if w.max() > Rop: Rop = float(w.max()); R_arg = [list(keys[b]), float(lb[np.argmax(w)] / lam0)]
    o_ = op(dR); dRop = max(dRop, o_)
    if b == b00: dRop_b00 = o_
    del dR, Vb, lb
    if b % 40 == 0: print('block', b, round(time.time() - t00), flush=True)
out['R'] = dict(R_op=Rop, R_op_arg=R_arg, R_op_7th_root=Rop ** (1 / 7), dR_op=dRop, dR_op_perron_block=dRop_b00, d_T7_over_lam7_op=dT7op,
                c_dP0_op=c * out['perron']['dP0_op'], note='R_op = max over all blocks/modes except Perron of |lam_k|^7/lam0^7; dR_op = max over blocks of ||dR_b||_op')
res('2a-blocks')
a, bb = Xv(x), Xv(v0); HcP = c * (np.outer(a, bb.conj()) + np.outer(bb, a.conj())); out['unproj'] = dict(dH_cP0_op=op(HcP))
GcP, lk1 = toG(HcP); np.save('/tmp/ym35/GcP39.npy', GcP)
Hd = np.load('/tmp/ym35/Hd37.npy'); out['unproj']['dH_op'] = op(Hd); HcP -= Hd; out['unproj']['dH_R_op'] = op(HcP)     # HcP now = dH_R
GR, lk2 = toG(HcP); del HcP; dG, lk3 = toG(Hd); del Hd; gc.collect()
np.save('/tmp/ym35/dG39.npy', dG)
nP, nR = float(np.linalg.norm(GcP)), float(np.linalg.norm(GR))
out['split_cP0_R'] = dict(PV_dH_cP0_op=op(GcP), PV_dH_R_op=op(GR), PV_dH_cP0_fro=nP, PV_dH_R_fro=nR, cos_F=float(np.sum(GcP * GR) / (nP * nR)),
    dG_op=op(dG), identity_err_op=op(GcP - GR - dG), K_leak=[lk1, lk2, lk3])
s = out['split_cP0_R']; s['triangle_floor'] = s['PV_dH_cP0_op'] + s['PV_dH_R_op']; s['cancel_ratio'] = s['triangle_floor'] / s['dG_op']
d38 = json.load(open(os.path.join(HERE, 'deriv38.json'))); kP = d38['kappa_P']['pi/4']['kappa']; d37 = json.load(open(os.path.join(HERE, 'deriv37.json')))
PhiD2 = d37['bound_crude']['PhiD_op2']; Pp = out['perron']
out['bounds'] = dict(kappa_P=kP, PhiD_op2=PhiD2,
    cP0_kappa_exact_dx0=2 * c * kP * Pp['dx0'], cP0_kappa_gap=2 * c * kP * d38['perron']['dT00_op'] / Pp['gap'],
    R_crude=PhiD2 * dRop, total_kappa_exact=2 * c * kP * Pp['dx0'] + PhiD2 * dRop, total_kappa_gap=2 * c * kP * d38['perron']['dT00_op'] / Pp['gap'] + PhiD2 * dRop,
    A37_crude=d37['bound_crude']['bound'])
print('2a', json.dumps(out['split_cP0_R']), json.dumps(out['R']), json.dumps(out['bounds']), flush=True); del GcP, GR, dG; gc.collect(); res('2a')
# ---------------- (2b) ----------------
def Gfull(D):
    T = rdr(D); l0 = float(np.linalg.eigvalsh(T(b00))[-1]); H = np.zeros((n, n), complex)
    for b in range(nb):
        lb, Vb = np.linalg.eigh(T(b)); w = -f7(lb) / l0 ** 7
        if b == b00: w[-1] = c
        Mb = (Vb * w) @ Vb.conj().T; del Vb, lb; rows, vals = Xmap(b)
        np.add.at(H, (rows[:, None], rows[None, :]), vals[:, None] * Mb * vals.conj()[None, :]); del Mb
    G, lk = toG(H); del H; gc.collect(); return G, l0, lk
pts = [('m2', '/tmp/ym35/tm39', -2 * dl), ('m1', '/tmp/ym35/tm37', -dl), ('0', '/tmp/ym35/tq37', 0.0), ('p1', '/tmp/ym35/tp37', dl), ('p2', '/tmp/ym35/tp39', 2 * dl)]
for nm, D, s_ in pts:
    G, l0, lk = Gfull(D); np.save(f'/tmp/ym35/Gf39_{nm}.npy', G); out.setdefault('lam0', {})[nm] = l0; print('G', nm, l0, lk, round(time.time() - t00), flush=True); del G; gc.collect()
res('2b-G')
ldG = lambda nm: np.load(f'/tmp/ym35/Gf39_{nm}.npy')
G0 = ldG('0'); G1c = np.fromfile('/tmp/ym35/G1.bin').reshape(n, n); out['Gfull_minus_certified_G1_op'] = op(G0 - G1c); del G1c
D1 = ldG('m1'); D1 += ldG('p1'); D1 -= 2 * G0; D1 /= dl ** 2
D2 = ldG('m2'); D2 += ldG('p2'); D2 -= 2 * G0; D2 /= (2 * dl) ** 2; del G0; gc.collect()
o = dict(D2_delta1_op=op(D1), D2_delta2_op=op(D2), diff_op=op(D1 - D2), D2_delta1_fro=float(np.linalg.norm(D1)))
Rr = (4 * D1 - D2) / 3; o['richardson_op'] = op(Rr); del Rr, D2
# first-difference check against the exact dG (A37 formula)
F1 = ldG('p1'); F1 -= ldG('m1'); F1 /= 2 * dl; dG = np.load('/tmp/ym35/dG39.npy'); o['FD1_vs_exact_dG_op'] = op(F1 - dG); o['exact_dG_op'] = op(dG); del F1, dG
out['second'] = o; print('2b', json.dumps(o), flush=True); del D1; gc.collect(); res('2b')
# ---------------- grid counts (numeric: ||G''|| at pi/4 used as a stand-in for the sup over [0, pi]) ----------------
for P in (3, 4):
    fj = os.path.join(HERE, f'joint39_p{P}.json')
    if not os.path.exists(fj): continue
    rc = json.load(open(fj))['recheck']; m = rc['primal_full']
    if m <= 0: continue
    G2n = max(o['D2_delta1_op'], o['D2_delta2_op']); L2 = G2n + rc['Lpp_op_bound']; L1 = o['exact_dG_op'] + rc['Lp_op_bound']
    h2 = math.sqrt(8 * m / L2); out.setdefault('grid', {})[f'p{P}'] = dict(m=m, G2_op=G2n, Lpp_bound=rc['Lpp_op_bound'], L2=L2, h2=h2, N2=math.ceil(np.pi / h2),
        G1_op=o['exact_dG_op'], Lp_bound=rc['Lp_op_bound'], L1=L1, N1=math.ceil(np.pi * L1 / (2 * m)))
print('grid', json.dumps(out.get('grid')), flush=True)
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'deriv39.json'), 'w'), indent=1); print('DONE'); res('end')
