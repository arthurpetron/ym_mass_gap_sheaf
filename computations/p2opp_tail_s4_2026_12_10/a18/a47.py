"""A47 sec. 1-3: EXACT harmonic blocks of T_ex(t0, 0) by harmonic index q = 2a - t of the twisted pair (texb22 chain, linear in Ptw):
Ptw(t0) = sum_q e^{i q t0} Ptw_q (t1 = 0), M_ex(t0) = sum_q e^{i q t0} M_q, sym(M_ex) = sum_q e^{iqt0} B_q, B_q = (M_q + M_{-q}^*)/2, A_q = kh B_q kh.
Per block: reconstruction residual vs the 17 certified texb nodes (Frobenius), ||B_q^b||, ||A_q^b|| (svd), lam_min of S(t) = sym(M_ex)(t) and of T(t) at the 16 midpoints,
Weyl PSD test of S on each I_j (Sylvester: T = kh S kh, kh > 0, so S >= 0 <=> T >= 0), per-block first-order Perron-gap radius, holomorphic Bauer-Fike radius R_j.
Scratch /tmp/ym35/a47/Aq.bin (NOT committed).  rigorous* (float).  -> a47.json"""
import numpy as np, sys, os, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); t00 = time.time()
os.environ['A18DATA'] = '/tmp/ym35/a47'; os.environ['TA'] = str(-np.pi / 2); os.environ['TB'] = str(-np.pi / 2)
src = open(os.path.join(HERE, 'texb22.py')).read().split("if __name__ == '__main__':")[0]; sys.argv = [sys.argv[0], '4']; exec(src)
HERE = os.path.dirname(os.path.abspath(__file__))
from common18 import res
assert abs(t0) < 1e-15 and abs(t1) < 1e-15
def pairq(q):
    Mx = np.zeros((D * D, d * d), complex)
    for t in range(T + 1):
        ct = fcoef(t, w)
        for a in range(t + 1):
            if 2 * a - t != q: continue
            for b in range(t + 1):
                A = Ym(t, a, b); Mx += ct * np.kron(A[:D, :d], A.T[:D, :d])
    return Mx
PQ = {q: pairq(q) for q in range(-6, 7)}
chk_lin = float(np.abs(sum(PQ.values()) - Ptw).max())          # t0 = t1 = 0: sum_q Ptw_q = Ptw
S = '/tmp/ym35'; OUT = S + '/a47'; os.makedirs(OUT, exist_ok=True)
TX8 = {0: HERE + '/data27/tc00', 1: S + '/grid8/t1', 2: S + '/tq37', 3: S + '/grid8/t3', 4: HERE + '/data27/tch0', 5: S + '/grid8/t5', 6: S + '/grid8/t6', 7: S + '/grid8/t7', 8: HERE + '/data27/tcp0'}
DIRS = [TX8[j // 2] if j % 2 == 0 else f'{S}/grid16/t{j}' for j in range(17)]
off = np.load(DIRS[0] + '/texb_SP4_off.npy'); tot = int(off[-1]); nb = len(off) - 1; FH = [open(Dd + '/texb_SP4.bin', 'rb') for Dd in DIRS]
FA = open(S + '/a46/Aq.bin', 'rb'); fo = open(OUT + '/Aq.bin', 'wb'); fo.truncate(7 * tot * 16)
keys = BL.keys; b00 = keys.index((0, 0)); h = np.pi / 16; tn = np.arange(17) * h; tm = (np.arange(16) + 0.5) * h; r = h / 2
def ev(C, t):
    X = C[0].astype(complex)
    for q in range(1, 7): z = C[q] * np.exp(1j * q * t); X = X + z + z.conj().T
    return X
def dev(C, t):
    X = np.zeros_like(C[0], dtype=complex)
    for q in range(1, 7): z = 1j * q * C[q] * np.exp(1j * q * t); X = X + z + z.conj().T
    return X
blk = []
for bi, k in enumerate(keys):
    J = {kk: sector(kk, k) for kk in SPC}; A3 = [restrict(Pm, si, so, ax, J[si], J[so]) for si, so, Pm, ax in OPS[1:]]
    I = J['V0']; n0 = len(I); assert np.array_equal(I, BL.BLK[k])
    def chain(Pm):
        A0 = restrict(Pm, 'V0', 'V1', (3, 0), I, J['V1']); M = np.zeros((n0, n0), complex)
        for c0 in range(0, n0, 256):
            X = A0[:, c0:c0 + 256].toarray(); X = A3[0] @ X; X = A3[1] @ X; M[:, c0:c0 + 256] = A3[2] @ X
        return M
    kh_ = BL.kh[I]; B = np.zeros((7, n0, n0), complex)
    for q in range(0, 7):
        Mp = chain(PQ[q]); Mm = Mp if q == 0 else chain(PQ[-q]); B[q] = 0.5 * (Mp + Mm.conj().T); del Mp, Mm
    B[0] = 0.5 * (B[0] + B[0].conj().T)
    B *= kh_[None, :, None]; B *= kh_[None, None, :]; A = B
    for q in range(7): fo.seek((q * tot + int(off[bi])) * 16); fo.write(np.ascontiguousarray(A[q]).tobytes())
    rf = []
    for jj, f in enumerate(FH):
        f.seek((tot + int(off[bi])) * 16); Y = np.frombuffer(f.read(n0 * n0 * 16), np.complex128).reshape(n0, n0); Y = 0.5 * (Y + Y.conj().T)
        rf.append(float(np.linalg.norm(Y - ev(A, tn[jj])))); del Y
    d46 = 0.0
    for q in range(7):
        FA.seek((q * tot + int(off[bi])) * 16); d46 = max(d46, float(np.linalg.norm(np.frombuffer(FA.read(n0 * n0 * 16), np.complex128).reshape(n0, n0) - A[q])))
    nA = [float(np.abs(np.linalg.eigvalsh(A[0])).max())] + [float(np.linalg.svd(A[q], compute_uv=False)[0]) for q in range(1, 7)]
    nB = [0.0] * 7; DS = float('nan'); DT = float(sum(4 * np.sin(q * h / 4) * nA[q] for q in range(1, 7)))
    T2 = float(2 * sum(q * q * nA[q] for q in range(1, 7)))
    mids = []
    for t in tm:
        eT = np.linalg.eigvalsh(ev(A, t)); dn = float(np.abs(np.linalg.eigvalsh(dev(A, t))).max()) if bi == b00 else 2 * sum(q * nA[q] for q in range(1, 7))
        mids.append(dict(Smin=float('nan'), Tmin=float(eT[0]), l0=float(eT[-1]), l1=float(eT[-2]) if n0 > 1 else -1e300, absmax=float(np.abs(eT).max()), dT=dn,
                         Delta1=r * dn + 0.5 * r * r * T2))
    open(OUT + '/blk.jsonl', 'a').write(json.dumps(dict(b=bi, m=n0, resid=rf, d46=d46, nA=nA, DeltaT=DT, T2=T2, mids=mids)) + '\n')
    blk.append(dict(b=bi, m=n0, resid=rf, d46=d46, nA=nA, nB=nB, DeltaT=DT, T2=T2, mids=mids)); del A, B
    if bi % 20 == 0: print('blk', bi, n0, 'resid', max(rf), 'd46', d46, 'DS', DS, 'Tmin', min(x['Tmin'] for x in mids), flush=True); res(f'b{bi}')
# --- intervals
nAq = np.array([x['nA'] for x in blk])
def Dz(b, R): return float(sum(2 * (np.exp(q * R) - 1) * blk[b]['nA'][q] for q in range(1, 7)))   # sup_{|w|<=R} ||T_b(t_m+w) - T_b(t_m)|| (complex w)
iv = []
for j in range(16):
    P = blk[b00]['mids'][j]; psd_w = all(x['mids'][j]['Tmin'] - x['DeltaT'] > 0 for x in blk); eps_neg = max(0.0, max(x['DeltaT'] - x['mids'][j]['Tmin'] for x in blk))
    psd_margin = min(x['mids'][j]['Tmin'] - x['DeltaT'] for x in blk)
    def gap(Df):
        lo = P['l0'] - Df(b00); hi = max([P['l1'] + Df(b00)] + [x['mids'][j]['absmax'] + Df(x['b']) for x in blk if x['b'] != b00]); return lo - hi, hi / lo
    gW = gap(lambda b: blk[b]['DeltaT']); g1 = gap(lambda b: min(blk[b]['DeltaT'], blk[b]['mids'][j]['Delta1']))
    gm = P['l0'] - max([P['l1']] + [x['mids'][j]['absmax'] for x in blk if x['b'] != b00])
    lo, hi = 0.0, 1.0
    for _ in range(50):
        R = 0.5 * (lo + hi); ok = 2 * Dz(b00, R) < P['l0'] - P['l1'] and all(Dz(x['b'], R) + Dz(b00, R) < P['l0'] - x['mids'][j]['absmax'] for x in blk if x['b'] != b00)
        lo, hi = (R, hi) if ok else (lo, R)
    iv.append(dict(j=j, t_m=float(tm[j]), Tmin_mid=min(x['mids'][j]['Tmin'] for x in blk), DeltaT_max=max(x['DeltaT'] for x in blk),
                   psd_weyl_T=psd_w, eps_neg_weyl=eps_neg, psd_margin=psd_margin, gap_mid=gm, gap_weyl_perblock=gW[0], rho_weyl=gW[1], gap_first_order=g1[0], rho_first_order=g1[1],
                   dT_perron=P['dT'], R_holo=lo, R_over_half_h=lo / r))
    print('IV', json.dumps(iv[-1]), flush=True)
out = dict(chk_sumq_Ptw_eq_Ptw=chk_lin, resid_fro_max=max(max(x['resid']) for x in blk), resid_per_node=[max(x['resid'][k] for x in blk) for k in range(17)],
           diff_vs_A46_fro_max=max(x['d46'] for x in blk), Aq_op=[float(v) for v in nAq.max(0)], 
           Tmin_mid_all=min(v['Tmin_mid'] for v in iv), intervals=iv,
           blocks=[dict(b=x['b'], m=x['m'], DeltaT=x['DeltaT'], Tmin=min(y['Tmin'] for y in x['mids'])) for x in blk])
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'a47.json'), 'w'), indent=1); print('DONE', json.dumps({k: out[k] for k in ('chk_sumq_Ptw_eq_Ptw', 'resid_fro_max', 'diff_vs_A46_fro_max', 'Aq_op', 'Tmin_mid_all')}), flush=True); res('end')
