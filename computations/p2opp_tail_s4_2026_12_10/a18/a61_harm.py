"""A61 pass 1 (Route A, exponent tagging): the 16 independent 2D harmonics A_{q0,q1} of T_ex(t0, t1) = sum_q A_q e^{i(q0 t0 + q1 t1)}.
The twist enters only through Ptw(t0,t1) = sum_t c_t sum_{a,b<=t} e^{i t0 (2a-t)} e^{i t1 (2b-t)} Y_ab (x) Y_ab^T (mgap.py, A45 (1a)), so
Ptw = sum_q e^{i q.t} Ptw_q with Ptw_q = sum over (t,a,b) with 2a-t = q0, 2b-t = q1 (support: max(|q0|,|q1|) <= 6, q0 = q1 mod 2: 85 harmonics).
M_ex = A3 A2 A1 A0 (texb22 sector restrictions, A0 = Ptw), so with Yt = A1^T A2^T A3^T (twist-free, built ONCE per block):
M_q^T = A0_q^T Yt and A_q = kh (M_q + M_{-q}^dagger)/2 kh exactly (sym is linear; A_{-q} = A_q^dagger).
Writes the 16 representatives 0 <= q1 <= q0 <= 6, q0 = q1 mod 2 to /tmp/ym35/a61/Aq2d/A2d.bin (row r x texb offsets, complex128; NOT committed),
per-rep norms (Frobenius, sqrt(|A|_1 |A|_inf) >= |A|_op, optional svdvals) and, optionally (GRID=1), the exact T_ex spectrum (all 145 blocks,
eigvalsh) on the pi/8 grid of Delta = {0 <= t1 <= t0, t0 + t1 <= pi}, assembled from the same Yt (direct, not via harmonics).  rigorous* (float).  -> a61_harm.json"""
import numpy as np, sys, os, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); t00 = time.time()
os.environ['TA'] = '0'; os.environ['TB'] = '0'; os.environ['A18DATA'] = '/tmp/ym35/a61/dummy'
NT = int(os.environ.get('NT', '0')); SVD = int(os.environ.get('SVD', '0')); GRID = int(os.environ.get('GRID', '0'))
sys.argv = [sys.argv[0], '4']; sys.path.insert(0, HERE)
import texb22 as TX
BL = TX.BL; keys = list(BL.keys); d, D = TX.d, TX.D
OUT = '/tmp/ym35/a61/Aq2d'; os.makedirs(OUT, exist_ok=True)
REPS = [(q0, q1) for q0 in range(7) for q1 in range(q0 + 1) if (q0 - q1) % 2 == 0]
ALLQ = [(q0, q1) for q0 in range(-6, 7) for q1 in range(-6, 7) if (q0 - q1) % 2 == 0]
assert len(REPS) == 16 and len(ALLQ) == 85
import scipy.sparse as sp
PQ = {q: np.zeros((D * D, d * d)) for q in [(0, 0)]}; PQ = {}
for t in range(TX.T + 1):
    ct = TX.fcoef(t, TX.w)
    for a in range(t + 1):
        for b in range(t + 1):
            A = TX.Ym(t, a, b); K_ = sp.csr_matrix(ct * np.kron(A[:D, :d], A.T[:D, :d])); q_ = (2 * a - t, 2 * b - t); PQ[q_] = PQ[q_] + K_ if q_ in PQ else K_
assert sorted(PQ) == sorted(ALLQ)
def Ptw_at(t0, t1): return sp.csr_matrix(sum(np.exp(1j * (q[0] * t0 + q[1] * t1)) * PQ[q].astype(complex) for q in ALLQ))
def restrict(Pm, si, so, ax, Ji, Jo):
    di, Ii = TX.SPC[si][0], TX.SPC[si][1][:, Ji]; do, Io = TX.SPC[so][0], TX.SPC[so][1][:, Jo]; p, q = ax; o = [a for a in range(4) if a not in ax]
    ci = Ii[p] * di[q] + Ii[q]; ro = Io[p] * do[q] + Io[q]; gi = Ii[o[0]] * 1000 + Ii[o[1]]; go = Io[o[0]] * 1000 + Io[o[1]]
    R = []; C = []; V = []; oi = np.argsort(gi, kind='stable'); oo = np.argsort(go, kind='stable')
    ui, si_ = np.unique(gi[oi], return_index=True); uo, so_ = np.unique(go[oo], return_index=True)
    ei = np.append(si_, len(oi)); eo = np.append(so_, len(oo)); mo = {g: k for k, g in enumerate(uo)}
    for k, g in enumerate(ui):
        if g not in mo: continue
        cols = oi[ei[k]:ei[k + 1]]; m = mo[g]; rows = oo[eo[m]:eo[m + 1]]
        Bk = Pm[ro[rows]][:, ci[cols]].toarray(); r, c = np.nonzero(Bk)
        R.append(rows[r]); C.append(cols[c]); V.append(Bk[r, c])
    R, C, V = (np.concatenate(x) if x else np.zeros(0) for x in (R, C, V))
    return sp.csr_matrix((V.astype(complex), (R.astype(int), C.astype(int))), shape=(len(Jo), len(Ji)))
info = dict(reps=REPS, nharm=len(ALLQ), ptw_apex_err=float(np.abs(Ptw_at(np.pi / 2, np.pi / 2).toarray() - TX.Ptw).max()), ptw_max=float(np.abs(TX.Ptw).max()))
info['ptw_q_nonzero'] = sum(1 for q in ALLQ if PQ[q].nnz > 0); info['ptw_q_nnz'] = int(sum(PQ[q].nnz for q in ALLQ))
print('apex Ptw err', info['ptw_apex_err'], 'nonzero Ptw_q', info['ptw_q_nonzero'], flush=True)
sizes = [len(BL.BLK[k]) for k in keys]; off = np.concatenate([[0], np.cumsum([s * s for s in sizes])]); tot = int(off[-1])
np.save(OUT + '/A2d_off.npy', off); json.dump(dict(reps=REPS, layout='row r (REPS order) x texb offsets, complex128', tot=tot), open(OUT + '/A2d.json', 'w'))
fn = OUT + '/A2d.bin'; fh = open(fn, 'r+b' if os.path.exists(fn) else 'wb'); fh.truncate(16 * tot * 16)
GP = [(i * np.pi / 8, j * np.pi / 8) for j in range(5) for i in range(j, 9 - j)] if GRID else []
grid = [dict(t=[float(a), float(b)], lam0=-np.inf, lam1abs=0.0, lmin=np.inf) for a, b in GP]
b00 = keys.index((0, 0)); order = sorted(range(len(keys)), key=lambda b: -sizes[b])
if NT: order = order[:NT]
fro = np.zeros((16, len(keys))); l1i = np.zeros((16, len(keys))); sv = np.full((16, len(keys)), np.nan); herm0 = 0.0; tsvd = 0.0
for nb_, b in enumerate(order):
    k = keys[b]; J = {s: TX.sector(s, k) for s in TX.SPC}; assert np.array_equal(J['V0'], BL.BLK[k])
    Ar = [TX.restrict(Pm, si, so, ax, J[si], J[so]) for si, so, Pm, ax in TX.OPS[1:]]
    n0 = len(J['V0']); n1 = len(J['V1']); Yt = np.empty((n1, n0), complex); A3T = Ar[2].T.tocsc(); A2T = Ar[1].T.tocsr(); A1T = Ar[0].T.tocsr()
    for c0 in range(0, n0, 128):
        X = A3T[:, c0:c0 + 128].toarray(); Yt[:, c0:c0 + 128] = A1T @ (A2T @ X)
    del X
    def A0(Pm): return restrict(Pm, 'V0', 'V1', (3, 0), J['V0'], J['V1'])
    kh = BL.kh[J['V0']]
    for r, q in enumerate(REPS):
        Mt = (A0(PQ[q]).T @ Yt); Mtm = Mt if q == (0, 0) else (A0(PQ[(-q[0], -q[1])]).T @ Yt)
        Aq = 0.5 * kh[:, None] * (Mt.T + Mtm.conj()) * kh[None, :]; del Mt, Mtm
        if q == (0, 0): herm0 = max(herm0, float(np.abs(Aq - Aq.conj().T).max())); Aq = 0.5 * (Aq + Aq.conj().T)
        fh.seek((r * tot + int(off[b])) * 16); fh.write(np.ascontiguousarray(Aq).tobytes())
        fro[r, b] = np.linalg.norm(Aq); l1i[r, b] = np.sqrt(np.abs(Aq).sum(0).max() * np.abs(Aq).sum(1).max())
        if SVD: ts = time.time(); sv[r, b] = np.linalg.svd(Aq, compute_uv=False)[0]; tsvd += time.time() - ts
        del Aq
    for g, (a_, b_) in zip(grid, GP):
        Mt = A0(Ptw_at(a_, b_)).T @ Yt; Ms = 0.5 * (Mt.T + Mt.conj()); del Mt
        e = np.linalg.eigvalsh(kh[:, None] * Ms * kh[None, :]); del Ms
        g['lmin'] = min(g['lmin'], float(e[0]))
        if b == b00: g['lam0'] = float(e[-1]); g['lam1abs'] = max(g['lam1abs'], float(max(e[-2], -e[0])))
        else: g['lam1abs'] = max(g['lam1abs'], float(np.abs(e).max()))
    del Yt
    print('blk', nb_, k, n0, 'n1', n1, 'wall', round(time.time() - t00, 1), 'rss', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024, flush=True)
fh.close()
for g in grid: g['gap'] = g['lam0'] - g['lam1abs']; g['ratio'] = g['lam1abs'] / g['lam0']
info.update(done_blocks=len(order), complete=not NT, herm_defect_A00=herm0, svd_s=tsvd,
            rep_norms={str(q): dict(fro_max=float(fro[r].max()), fro_total=float(np.sqrt((fro[r] ** 2).sum())), l1inf_max=float(l1i[r].max()),
                       op_max=(float(np.nanmax(sv[r])) if SVD else None)) for r, q in enumerate(REPS)}, grid=grid)
r_ = resource.getrusage(resource.RUSAGE_SELF); info.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(info, open(os.path.join(HERE, 'a61_harm.json' if not NT else 'a61_harm_test.json'), 'w'), indent=1); print('DONE', json.dumps({k: info[k] for k in ('ptw_apex_err', 'herm_defect_A00', 'cpu_s', 'maxrss_MiB', 'wall_s', 'svd_s')}), flush=True)
