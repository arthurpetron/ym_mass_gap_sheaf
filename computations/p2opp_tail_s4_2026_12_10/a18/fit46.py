"""A46 sec. 1-2: the 13 exact harmonic blocks A_q (q = -6..6, A_{-q} = A_q^*) of T_ex(t0, 0) = sum_q A_q e^{i q t0}, fitted blockwise by least squares from the
17 certified-node T_ex blocks t0 = j pi/16 (j = 0..16; 17 samples > 13 unknowns, so the residual is a genuine degree-6 consistency test).  Per charge block b:
||A_q^b||_op (svdvals), Frobenius residual at all 17 nodes (Frobenius >= op), and at the 16 midpoints t_m = (j + 1/2) pi/16 the spectrum of T(t_m)^b (eigvalsh)
plus the per-block Weyl radius Delta^b = sum_{q=1..6} 2 * 2 sin(q h/4) ||A_q^b||_op >= sup_{t in I_j} ||T(t)^b - T(t_m)^b|| (h = pi/16).  A_q is block-diagonal
in the charge blocks, so Weyl is applied per block: lam0(t) >= lam0(t_m) - Delta^{b00}, max_{non-Perron}|lam(t)| <= max_b (max|lam^b(t_m)| + Delta^b).
Scratch /tmp/ym35/a46/Aq.bin (q = 0..6 rows, texb offsets; NOT committed).  rigorous* (float) norms/spectra.  -> fit46.json"""
import numpy as np, sys, os, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); t00 = time.time()
from common18 import res
S = '/tmp/ym35'; OUT = S + '/a46'; os.makedirs(OUT, exist_ok=True)
TX8 = {0: HERE + '/data27/tc00', 1: S + '/grid8/t1', 2: S + '/tq37', 3: S + '/grid8/t3', 4: HERE + '/data27/tch0', 5: S + '/grid8/t5', 6: S + '/grid8/t6', 7: S + '/grid8/t7', 8: HERE + '/data27/tcp0'}
DIRS = [TX8[j // 2] if j % 2 == 0 else f'{S}/grid16/t{j}' for j in range(17)]
off = np.load(DIRS[0] + '/texb_SP4_off.npy'); tot = int(off[-1]); nb = len(off) - 1
for D in DIRS: assert np.array_equal(np.load(D + '/texb_SP4_off.npy'), off)
FH = [open(D + '/texb_SP4.bin', 'rb') for D in DIRS]
h = np.pi / 16; tn = np.arange(17) * h; tm = (np.arange(16) + 0.5) * h
X = np.column_stack([np.ones(17)] + [np.cos(q * tn) for q in range(1, 7)] + [np.sin(q * tn) for q in range(1, 7)]); Xp = np.linalg.pinv(X); condX = float(np.linalg.cond(X))
fo = open(OUT + '/Aq.bin', 'wb'); fo.truncate(7 * tot * 16)
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01'); import blocks as BL
b00 = BL.keys.index((0, 0)); wq = np.array([4 * np.sin(q * h / 4) for q in range(1, 7)])
blk = []; minneg = 0.0
for b in range(nb):
    m = int(round(np.sqrt(off[b + 1] - off[b]))); A = np.zeros((7, m, m), complex); rf = np.zeros(17); ch = max(1, 4_000_000 // (17 * m))
    for r0 in range(0, m, ch):
        r1 = min(m, r0 + ch); Y = np.empty((17, r1 - r0, m), complex)
        for k, f in enumerate(FH):
            f.seek((tot + int(off[b]) + r0 * m) * 16); Y[k] = np.frombuffer(f.read((r1 - r0) * m * 16), np.complex128).reshape(r1 - r0, m)
        Y2 = Y.reshape(17, -1); C = Xp @ Y2; rf += (np.abs(Y2 - X @ C) ** 2).sum(1); C = C.reshape(13, r1 - r0, m)
        A[0, r0:r1] = C[0]
        for q in range(1, 7): A[q, r0:r1] = 0.5 * (C[q] - 1j * C[6 + q])
        del Y, Y2, C
    # exact Hermitian structure: A_0 Hermitian; the fit of symmetrised data is Hermitian up to round-off (rdr symmetrises; raw rows are Hermitian to ~1e-16 relative)
    # NB raw row 1 is the symmetrised T_ex (texb22 writes kh Ms kh with Ms = sym), so no further symmetrisation is needed
    A[0] = 0.5 * (A[0] + A[0].conj().T)
    for q in range(7): fo.seek((q * tot + int(off[b])) * 16); fo.write(np.ascontiguousarray(A[q]).tobytes())
    nq = [float(np.abs(np.linalg.eigvalsh(A[0])).max())] + [float(np.linalg.svd(A[q], compute_uv=False)[0]) for q in range(1, 7)]
    Dl = float(np.dot(wq, nq[1:])); mids = []
    for t in tm:
        T = A[0].copy()
        for q in range(1, 7): z = A[q] * np.exp(1j * q * t); T += z + z.conj().T
        e = np.linalg.eigvalsh(T); mids.append((float(e[-1]), float(e[-2]) if m > 1 else -np.inf, float(e[0]), float(np.abs(e).max())))
    blk.append(dict(b=b, key=list(BL.keys[b]), m=m, normAq=nq, Delta=Dl, resid_fro_nodes=[float(x) for x in np.sqrt(rf)], mids=mids)); del A
    if b % 20 == 0: print('blk', b, m, 'resid', float(np.sqrt(rf).max()), 'Delta', Dl, flush=True); res(f'b{b}')
nq = np.array([x['normAq'] for x in blk]); Aqop = nq.max(0)
Tk = {k: float(2 * sum(q ** k * Aqop[q] for q in range(1, 7))) for k in (1, 2, 3, 4)}
iv = []
for j in range(16):
    p = blk[b00]; l0m = p['mids'][j][0]; l0lo = l0m - p['Delta'] - 1e-12
    l1 = max([p['mids'][j][1] + p['Delta']] + [x['mids'][j][3] + x['Delta'] for x in blk if x['b'] != b00]) + 1e-12
    l1m = max([p['mids'][j][1]] + [x['mids'][j][3] for x in blk if x['b'] != b00])
    iv.append(dict(j=j, t_m=float(tm[j]), lam0_mid=l0m, lam1abs_mid=l1m, Delta_perron=p['Delta'], Delta_max=float(max(x['Delta'] for x in blk)), lam0_lower=l0lo, lam1abs_upper=l1,
                   gap_lower=l0lo - l1, rho_upper=l1 / l0lo))
out = dict(condX=condX, nblocks=nb, tot=tot, Aq_op=[float(x) for x in Aqop], Tk_bound=Tk, resid_fro_max=float(max(max(x['resid_fro_nodes']) for x in blk)),
           resid_fro_per_node=[float(max(x['resid_fro_nodes'][k] for x in blk)) for k in range(17)], Delta_global=float(np.dot(wq, Aqop[1:])), intervals=iv,
           min_negative_eig_mid=float(min(min(mm[2] for mm in x['mids']) for x in blk)), blocks=[dict(b=x['b'], m=x['m'], normAq=x['normAq'], Delta=x['Delta']) for x in blk])
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'fit46.json'), 'w'), indent=1); print('DONE', json.dumps({k: out[k] for k in ('condX', 'Aq_op', 'Tk_bound', 'resid_fro_max', 'Delta_global')}), flush=True); res('end')
