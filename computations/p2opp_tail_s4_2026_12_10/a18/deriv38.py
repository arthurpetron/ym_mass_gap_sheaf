"""A38: where the 1e4x P_V suppression of dG'/dt0 at (pi/4, 0) comes from (S = 2, c0 = 0.715, psi = pi/2, K-real n = 2744).  NUMERIC (float) unless noted.
Inputs (scratch, from A37): /tmp/ym35/Hd37.npy = dH = Phi D dM D Phi^* (exact derivative, complex n x n), /tmp/ym35/Hm37.npy = H + (tau/n) I = Phi D M D Phi^*,
texb T(pi/4) in /tmp/ym35/tq37, dT(pi/4) in /tmp/ym35/td37, node texb files data27/tc00, tch0, tcp0.
(a) split dM = dM_P0 + dM_T7, dM_P0 = (c+1) dP0 = (c+1)(x v0^* + v0 x^*), x = R_0 dT v0.  Hence dH_P0 = (c+1)(a b^* + b a^*), a = X x, b = X v0 (X = Phi D),
    rank 2 EXACTLY; dH_T7 = dH - dH_P0.  Same split for H itself: H_P0 = (c+1) b b^*, H_T7 = H - H_P0.
(b) P_V = Pi1 (x) Pi1 (x) Pi1 acting on link pairs (Pi1 = orthogonal projector of rank 55 on End(R^14); 14 = 1 + 4 + 9).  Frobenius weight of each
    matrix in the 8 link sectors s in {V, perp}^3 (orthogonal decomposition, weights sum to ||.||_F^2), op norms before / after P_V.
(c) P_V-aware constant kappa_P(t0) = ||y -> P_V(X y b^*)||_{2 -> F} (y on block (0,0)), by power iteration of y -> X^* P_V(X y b^*) b (Hermitian PSD),
    giving the PROVED inequality ||P_V dH_P0||_op <= ||P_V dH_P0||_F <= 2 (c+1) kappa_P ||dx0|| (kreal is a Q-rotation + block restriction: op/F nonexpansive)
    with ||dx0|| <= ||dT_00||_op / gap.  Writes deriv38.json.  Nothing binary committed."""
import numpy as np, sys, os, json, time, resource, gc
HERE = os.path.dirname(os.path.abspath(__file__)); t00 = time.time()
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01'); import blocks as BL
sys.path.insert(0, '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'); from common import phis_q
sys.path.insert(0, HERE); os.environ.setdefault('DATA25', os.path.join(HERE, 'data27', 'kc00')); os.environ.setdefault('BTAG', 'kc00')
from common25 import dd, kreal, n, res, Pi1
c = 0.715; keys = BL.keys; d = 14; b00 = keys.index((0, 0)); out = dict(c=c, twist='(pi/4, 0)', psi=np.pi / 2)
def rdr(D, row=1):
    off = np.load(os.path.join(D, 'texb_SP4_off.npy')); tot = int(off[-1]); f = open(os.path.join(D, 'texb_SP4.bin'), 'rb')
    def g(b):
        m = len(BL.BLK[keys[b]]); f.seek((row * tot + int(off[b])) * 16); A = np.frombuffer(f.read(m * m * 16), np.complex128).reshape(m, m).copy(); return 0.5 * (A + A.conj().T)
    return g
S0 = int(np.load('/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02/results/k3/ex9149/X.npz')['S0'])
ph = phis_q(np.array([1.0, 0, 0, 0]))[0]; kh = BL.kh
I0 = BL.BLK[keys[b00]]; A4 = np.array(np.unravel_index(I0, (d,) * 4)); rest = [a for a in range(4) if a != S0]
rows = np.ravel_multi_index(A4[rest], (d,) * 3); vals = ph[A4[S0]] * kh[I0]
def Xv(y): z = np.zeros(n, complex); np.add.at(z, rows, vals * y); return z
def Xh(z): return vals.conj() * z[rows]
def op(A): e = np.linalg.eigvalsh(A); return float(max(abs(e[0]), abs(e[-1])))
def PVc(H):
    Hr = np.ascontiguousarray(H.real); Hi = np.ascontiguousarray(H.imag); return dd.PVfull(Hr) + 1j * dd.PVfull(Hi)
def toG(H):
    Hr = np.ascontiguousarray(H.real); Hi = np.ascontiguousarray(H.imag); Hr = 0.5 * (Hr + Hr.T); Hi = 0.5 * (Hi - Hi.T)
    Gr = dd.PVfull(Hr); del Hr; Gi = dd.PVfull(Hi); del Hi; G, lk = kreal(Gr, Gi); del Gr, Gi; return 0.5 * (G + G.T), lk
Pp = np.eye(196) - Pi1
def app(Mf, mats):
    T = np.ascontiguousarray(Mf.reshape(14, 14, 14, 14, 14, 14).transpose(0, 3, 1, 4, 2, 5)).reshape(196, -1)
    T = mats[0] @ T; T = np.ascontiguousarray(T.reshape(196, 196, 196).transpose(1, 0, 2)).reshape(196, -1); T = mats[1] @ T
    T = np.ascontiguousarray(T.reshape(196, 196, 196).transpose(2, 1, 0)).reshape(196, -1); T = mats[2] @ T; return T
def sectors(H):
    w = {}
    for s in range(8):
        lab = ''.join('V' if not (s >> k) & 1 else 'p' for k in range(3)); mats = [Pi1 if not (s >> k) & 1 else Pp for k in range(3)]
        w[lab] = float(np.linalg.norm(app(np.ascontiguousarray(H.real), mats)) ** 2 + np.linalg.norm(app(np.ascontiguousarray(H.imag), mats)) ** 2)
    tot = float(np.linalg.norm(H) ** 2); w = {k: v / tot for k, v in w.items()}; w['_sum'] = sum(w.values()); w['_fro'] = tot ** 0.5; return w
def analyze(name, H, dosec=True):
    o = dict(op=op(H), fro=float(np.linalg.norm(H)))
    G, lk = toG(H); e = np.linalg.eigvalsh(G); o.update(PV_op=float(max(abs(e[0]), abs(e[-1]))), PV_spec=[float(e[0]), float(e[-1])], PV_fro=float(np.linalg.norm(G)), K_leak=lk)
    o['suppression_op'] = o['op'] / o['PV_op']; o['suppression_fro'] = o['fro'] / o['PV_fro']
    if dosec: o['sector_weights'] = sectors(H)
    print(name, json.dumps({k: v for k, v in o.items() if k != 'sector_weights'}), flush=True); res(name); return o, G
# Perron data at pi/4
Tq, dTq = rdr('/tmp/ym35/tq37'), rdr('/tmp/ym35/td37')
lam, V = np.linalg.eigh(Tq(b00)); lam0 = float(lam[-1]); v0 = V[:, -1]; dT = dTq(b00)
R0 = (V[:, :-1] / (lam0 - lam[:-1])) @ V[:, :-1].conj().T; x = R0 @ (dT @ v0); del R0
out['perron'] = dict(lam0=lam0, gap=float(lam0 - lam[-2]), dx0_norm=float(np.linalg.norm(x)), dT00_op=op(dT), x_dot_v0=abs(complex(np.vdot(v0, x))))
del V, dT; gc.collect()
a, b = Xv(x), Xv(v0); out['perron'].update(a_norm=float(np.linalg.norm(a)), b_norm=float(np.linalg.norm(b)))
# (a) derivative split
HP = (c + 1) * (np.outer(a, b.conj()) + np.outer(b, a.conj()))
oP, GP = analyze('dH_P0', HP); np.save('/tmp/ym35/GP38.npy', GP); del GP
Hd = np.load('/tmp/ym35/Hd37.npy'); Hd -= HP; del HP; gc.collect()
oT, GT = analyze('dH_T7', Hd); del Hd; gc.collect()
GP = np.load('/tmp/ym35/GP38.npy'); dG = GP + GT
out['split'] = dict(P0=oP, T7=oT, dG_op=op(dG), dG_fro=float(np.linalg.norm(dG)), cos_PT=float(np.sum(GP * GT) / (np.linalg.norm(GP) * np.linalg.norm(GT))),
                    cancel_ratio_op=(oP['PV_op'] + oT['PV_op']) / op(dG))
print('dG recombined', out['split']['dG_op'], 'cos', out['split']['cos_PT'], flush=True); del GP, GT, dG; gc.collect()
Hd = np.load('/tmp/ym35/Hd37.npy'); out['dH_total'] = analyze('dH', Hd)[0]; del Hd; gc.collect()
# same split of H itself (shows the suppression is NOT derivative-specific)
HmP = (c + 1) * np.outer(b, b.conj()); o1, G1 = analyze('H_P0', HmP); del HmP; np.save('/tmp/ym35/G1P38.npy', G1); del G1
Hm = np.load('/tmp/ym35/Hm37.npy'); Hm -= (c + 1) * np.outer(b, b.conj()); o2, G2 = analyze('H_T7', Hm); del Hm; gc.collect()
G1 = np.load('/tmp/ym35/G1P38.npy'); out['H_split'] = dict(P0=o1, T7=o2, sum_PV_op=op(G1 + G2), cos_PT=float(np.sum(G1 * G2) / (np.linalg.norm(G1) * np.linalg.norm(G2)))); del G1, G2; gc.collect()
# Pi1 structure
e1 = np.linalg.eigvalsh(Pi1); out['Pi1'] = dict(rank=int((e1 > 0.5).sum()), dim=196, PV_rank=int((e1 > 0.5).sum()) ** 3, PV_fraction=float(((e1 > 0.5).sum() / 196) ** 3),
    identity_in_range=float(np.linalg.norm(Pi1 @ np.eye(14).ravel() - np.eye(14).ravel())))
# (c) kappa_P(t0) at the 4 nodes: power iteration on y -> X^* P_V(X y b^*) b (b = X v0(t0)); PSD, so ||.||^2 = top eigenvalue
def kappa(v0n, iters=int(os.environ.get('KIT', '14'))):
    bn = Xv(v0n); rng = np.random.default_rng(0); y = rng.standard_normal(len(I0)) + 1j * rng.standard_normal(len(I0)); y /= np.linalg.norm(y); hist = []
    for it in range(iters):
        z = Xh(PVc(np.outer(Xv(y), bn.conj())) @ bn); lamk = float(np.real(np.vdot(y, z))); hist.append(lamk); y = z / np.linalg.norm(z)
    # unprojected analogue ||y -> X y b^*||_{2->F} = max|vals| ||b|| (proved), for comparison
    return dict(kappa=float(np.sqrt(max(hist[-1], 0))), rayleigh_hist=hist, unprojected=float(np.abs(vals).max() * np.linalg.norm(bn)), y_top=y)
kp = {}
for nm, D in (('0', 'data27/tc00'), ('pi/4', '/tmp/ym35/tq37'), ('pi/2', 'data27/tch0'), ('pi', 'data27/tcp0')):
    DD = D if D.startswith('/') else os.path.join(HERE, D); lamn, Vn = np.linalg.eigh(rdr(DD)(b00)); v0n = Vn[:, -1].copy(); gapn = float(lamn[-1] - lamn[-2]); del Vn
    r = kappa(v0n); r.pop('y_top'); r.update(lam0=float(lamn[-1]), gap=gapn); kp[nm] = r; print('kappa', nm, json.dumps(r), flush=True); res('kappa' + nm)
out['kappa_P'] = kp
k4 = kp['pi/4']['kappa']; P = out['perron']
out['bound_P0'] = dict(exact_dx0=2 * (c + 1) * k4 * P['dx0_norm'], via_gap=2 * (c + 1) * k4 * P['dT00_op'] / P['gap'],
                       naive_A37=(c + 1) * 14 * P['dT00_op'] / P['gap'], true_PV_op_P0=oP['PV_op'])
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'deriv38.json'), 'w'), indent=1); print('DONE', json.dumps(out['bound_P0'])); res('end')
