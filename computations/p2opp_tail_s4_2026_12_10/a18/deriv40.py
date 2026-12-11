"""A40 (3): P_V-aware constant for the non-Perron part dR of dG'/dt0 at (pi/4, 0) (S = 2, c0 = 0.715, psi = pi/2), from the existing A37 texd data
(T blocks /tmp/ym35/tq37, dT blocks /tmp/ym35/td37; no new builds).  A39: ||P_V dH_R||_op <= ||Phi D||^2 ||dR||_op = 14 x 0.0667 = 0.933 (686x loose),
||R|| = 0.756^7 attained in charge block (1, -1).
Map: Psi_B(Y) = P_V( sum_{b in B} X_b Y_b X_b^* ) (X_b = Phi D restricted to block b; Y block-diagonal), dH_R = sum_b X_b dR_b X_b^*.
PROVED inequalities (kreal is a Q-rotation + block restriction, op/F nonexpansive):
  ||P_V dH_R||_op <= ||P_V dH_R||_F <= kappa_B ||dR_B||_F + ||P_V dH_{R, not B}||  with kappa_B = ||Psi_B||_{F -> F},  and with B = all blocks: <= kappa_R ||dR||_F.
kappa_B (NUMERIC) by power iteration of the PSD map Z -> Psi_B Psi_B^*(Z) = P_V( sum_b X_b (X_b^* Z X_b) X_b^* ) on n x n complex Z (Rayleigh quotients increase to kappa^2;
the top singular value over ALL complex Y_b, which dominates the Hermitian restriction).  Writes deriv40.json.  Scratch /tmp/ym35 only.  NUMERIC (float) unless noted."""
import numpy as np, sys, os, json, time, resource, gc, math
HERE = os.path.dirname(os.path.abspath(__file__)); t00 = time.time()
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01'); import blocks as BL
sys.path.insert(0, '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'); from common import phis_q
sys.path.insert(0, HERE); os.environ.setdefault('DATA25', os.path.join(HERE, 'data27', 'kc00')); os.environ.setdefault('BTAG', 'kc00')
from common25 import dd, kreal, n, res
c = 0.715; keys = BL.keys; d = 14; b00 = keys.index((0, 0)); nb = len(keys); out = dict(c=c, twist='(pi/4, 0)', psi=np.pi / 2)
bP, bM = keys.index((1, -1)), keys.index((-1, 1)); KIT = int(os.environ.get('KIT', '12')); KITG = int(os.environ.get('KITG', '8')); TG = float(os.environ.get('TG', '300'))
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
XM = [Xmap(b) for b in range(nb)]
def op(A): e = np.linalg.eigvalsh(A); return float(max(abs(e[0]), abs(e[-1])))
def opc(A): return float(np.linalg.norm(A, 2))
def PVc(H):
    Hr = np.ascontiguousarray(H.real); Hi = np.ascontiguousarray(H.imag); R = dd.PVfull(Hr); del Hr; R = R + 1j * dd.PVfull(Hi); return R
def scatter(H, b, Y):
    rows, vals = XM[b]; np.add.at(H, (rows[:, None], rows[None, :]), vals[:, None] * Y * vals.conj()[None, :])
def gather(Z, b):
    rows, vals = XM[b]; return vals.conj()[:, None] * Z[np.ix_(rows, rows)] * vals[None, :]
def toG(H):
    Hr = np.ascontiguousarray(H.real); Hi = np.ascontiguousarray(H.imag); Hr = 0.5 * (Hr + Hr.T); Hi = 0.5 * (Hi - Hi.T)
    Gr = dd.PVfull(Hr); del Hr; Gi = dd.PVfull(Hi); del Hi; G, lk = kreal(Gr, Gi); del Gr, Gi; return 0.5 * (G + G.T), lk
def f7(x): return np.abs(x) ** 7
def dd7(a, b):
    D = a[:, None] - b[None, :]; same = np.abs(D) < 1e-12 * (np.abs(a[:, None]) + np.abs(b[None, :]) + 1e-300)
    return np.where(same, 7 * np.abs(a[:, None]) ** 6 * np.sign(a[:, None]), (f7(a)[:, None] - f7(b)[None, :]) / np.where(same, 1, D))
# ---------------- dR block by block (as deriv39) ----------------
Tq, dTq = rdr('/tmp/ym35/tq37'), rdr('/tmp/ym35/td37')
lam, V = np.linalg.eigh(Tq(b00)); lam0 = float(lam[-1]); v0 = V[:, -1].copy(); dT0 = dTq(b00); dlam0 = float(np.real(v0.conj() @ dT0 @ v0))
R0 = (V[:, :-1] / (lam0 - lam[:-1])) @ V[:, :-1].conj().T; x = R0 @ (dT0 @ v0); del R0, V, dT0; gc.collect()
blk = []; dRF2 = 0.0; HRpm = np.zeros((n, n), complex)
for b in range(nb):
    lb, Vb = np.linalg.eigh(Tq(b)); dT = dTq(b); w = f7(lb) / lam0 ** 7
    Vd = Vb.conj().T @ dT @ Vb; DK = Vb @ ((dd7(lb, lb) / lam0 ** 7) * Vd) @ Vb.conj().T; del Vd, dT
    dR = DK - 7 * (dlam0 / lam0) * ((Vb * w) @ Vb.conj().T); del DK; dR = 0.5 * (dR + dR.conj().T)
    if b == b00: w[-1] = 0.0; dR -= np.outer(x, v0.conj()) + np.outer(v0, x.conj())
    fo = float(np.linalg.norm(dR)); dRF2 += fo ** 2
    blk.append(dict(key=list(keys[b]), m=len(lb), dR_op=op(dR), dR_fro=fo, R_op=float(w.max())))
    if b in (bP, bM): np.save(f'/tmp/ym35/dR40_{b}.npy', dR); scatter(HRpm, b, dR)
    del dR, Vb, lb
out['dR'] = dict(fro_all=math.sqrt(dRF2), op_max=max(r['dR_op'] for r in blk), blocks_top8_by_fro=sorted(blk, key=lambda r: -r['dR_fro'])[:8],
                 fro_pm=math.hypot(blk[bP]['dR_fro'], blk[bM]['dR_fro']), fro_rest=math.sqrt(max(dRF2 - blk[bP]['dR_fro'] ** 2 - blk[bM]['dR_fro'] ** 2, 0)),
                 op_rest=max(r['dR_op'] for i, r in enumerate(blk) if i not in (bP, bM)), m_pm=[blk[bP]['m'], blk[bM]['m']])
print('dR', json.dumps({k: v for k, v in out['dR'].items() if k != 'blocks_top8_by_fro'}), round(time.time() - t00), flush=True); res('dR')
# ---------------- truth: P_V images of the (1,-1)+(-1,1) part and of all of dH_R (A39: dH_R = dH_cP0 - dH; GcP39 = kreal P_V dH_cP0, dG39 = kreal P_V dH) ----------------
Gpm, lk = toG(HRpm); del HRpm; gc.collect()
GR = np.load('/tmp/ym35/GcP39.npy') - np.load('/tmp/ym35/dG39.npy')
out['truth'] = dict(PV_dH_R_op=op(GR), PV_dH_R_fro=float(np.linalg.norm(GR)), PV_dH_pm_op=op(Gpm), PV_dH_pm_fro=float(np.linalg.norm(Gpm)), K_leak_pm=lk)
GR -= Gpm; out['truth'].update(PV_dH_rest_op=op(GR), PV_dH_rest_fro=float(np.linalg.norm(GR))); del GR, Gpm; gc.collect()
print('truth', json.dumps(out['truth']), round(time.time() - t00), flush=True); res('truth')
# ---------------- kappa by power iteration on Z -> P_V sum_b X_b (X_b^* Z X_b) X_b^* ----------------
def kappa(B, iters, tmax, seed=0):
    rng = np.random.default_rng(seed); Z = rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n)); Z = PVc(Z + Z.conj().T); Z /= np.linalg.norm(Z); hist = []; ts = time.time()
    for it in range(iters):
        H = np.zeros((n, n), complex)
        for b in B: scatter(H, b, gather(Z, b))
        H = PVc(H); lamk = float(np.real(np.vdot(Z, H))); hist.append(lamk); Z = H / np.linalg.norm(H); del H
        print('  kappa it', it, lamk, round(time.time() - ts, 1), flush=True)
        if time.time() - ts > tmax: break
    del Z; gc.collect(); return dict(kappa=math.sqrt(max(hist[-1], 0)), kappa2_hist=hist, iters=len(hist), rel_last_step=(hist[-1] - hist[-2]) / hist[-1] if len(hist) > 1 else None)
kp = {}
kp['(1,-1)'] = kappa([bP], KIT, 240); res('k+'); print('kappa (1,-1)', kp['(1,-1)']['kappa'], flush=True)
kp['(-1,1)'] = kappa([bM], KIT, 240, 1); res('k-'); print('kappa (-1,1)', kp['(-1,1)']['kappa'], flush=True)
kp['pm'] = kappa([bP, bM], max(KIT // 2, 4), 200, 2); res('kpm'); print('kappa pm', kp['pm']['kappa'], flush=True)
if os.environ.get('GLOBAL', '1') == '1':
    kp['all'] = kappa(list(range(nb)), KITG, TG, 3); res('kall'); print('kappa all', kp['all']['kappa'], flush=True)
out['kappa'] = kp
# unprojected analogue for the (1,-1) block: ||Y -> X_b Y X_b^*||_{F->F} = max|vals_b|^2 (proved, X_b has one nonzero per column... reported as computed)
out['kappa_unprojected_pm'] = [float(np.abs(XM[b][1]).max() ** 2) for b in (bP, bM)]
# ---------------- bounds ----------------
d39 = json.load(open(os.path.join(HERE, 'deriv39.json'))); bd = d39['bounds']; D = out['dR']; t = out['truth']
kpm = kp['pm']['kappa']; PhiD2 = bd['PhiD_op2']
B = dict(A39_R_crude=bd['R_crude'], cP0_kappa=bd['cP0_kappa_exact_dx0'],
    R_pm_kappa=kpm * D['fro_pm'], R_rest_crude=PhiD2 * D['op_rest'],
    R_split=kpm * D['fro_pm'] + PhiD2 * D['op_rest'])
if 'all' in kp: B['R_global_kappa'] = kp['all']['kappa'] * D['fro_all']
B['R_best'] = min(v for k, v in B.items() if k.startswith('R_') and k != 'R_rest_crude' and k != 'R_pm_kappa')
B['total_best'] = B['cP0_kappa'] + B['R_best']; B['A39_total'] = bd['total_kappa_exact']
B['R_sharpening_vs_A39'] = bd['R_crude'] / B['R_best']; B['total_sharpening_vs_A39'] = bd['total_kappa_exact'] / B['total_best']
B['R_looseness_vs_truth'] = B['R_best'] / t['PV_dH_R_op']; B['dG_op_true'] = d39['split_cP0_R']['dG_op']; B['total_looseness_vs_truth'] = B['total_best'] / B['dG_op_true']
out['bounds'] = B; print('bounds', json.dumps(B), flush=True)
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'deriv40.json'), 'w'), indent=1); print('DONE'); res('end')
