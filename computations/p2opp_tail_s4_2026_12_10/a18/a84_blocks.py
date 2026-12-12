"""A84 Goal 2b (a84_blocks.py): inventory of ALL transfer blocks (A61 85 harmonics, a62_common) at eta = 0.20 complex centres
V_pi0 = (pi, 0) + 0.2 i (1, 1) and dm = (pi/4 + 0.02, pi/4 + 0.02) + 0.2 i (1, 1) (the A78/A79 binding directions).
Per block b: m_b, rho(T_b)/|lam0| (dense eigvals for m_b <= 400, ARPACK LM otherwise), ||T_b||_2/|lam0| for m_b <= 400 (dense) and
||Z_b||_F = ||(T_b/lam0)^7||_F (exact for m_b <= 64, Hutchinson with 8 complex probes otherwise).  lam0 = Perron eigenvalue of b00 (block (0,0)).
Labels: spectra rigorous* (float) at the centres only (no leaf-wide statement); Hutchinson norms numeric.  U(1)-false; ||W||^2 = 4.1114 (A64)."""
import sys, os, math, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a62_common import *
from scipy.sparse.linalg import eigs
WN2 = 4.111428885058031; C0c = 0.715; pi = math.pi; t00 = time.time()
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
b00 = [i for i, k in enumerate(keys) if tuple(k) == (0, 0)][0]
def build(blk, x0, x1, y0, y1):
    mm = sizes[blk]; T = np.zeros((mm, mm), complex)
    for q, r, gi in harm_list(blk):
        A = image(gi, r, blk); T += A * np.exp(1j * (q[0] * (x0 + 1j * y0) + q[1] * (x1 + 1j * y1))); del A
    return T
rng = np.random.default_rng(84)
PTS = [('V_pi0', pi, 0.0), ('dm', pi / 4 + 0.02, pi / 4 + 0.02)]; ETA = 0.2; U = (1, 1)
out = dict(label='spectra rigorous* (float) at centres; Hutchinson ||Z_b||_F numeric; U(1)-false; ||W||^2=4.1114 (A64)', U1='U(1)-false', eta=ETA, u=U,
           n_blocks=len(keys), total_dim=int(sum(sizes)), sizes_desc=sorted([int(s) for s in sizes], reverse=True), b00=b00, points=[])
for name, X0, X1 in PTS:
    y0, y1 = ETA * U[0], ETA * U[1]; tp = time.time()
    T = build(b00, X0, X1, y0, y1); ev = np.linalg.eigvals(T); i0 = int(np.argmax(np.abs(ev))); lam = complex(ev[i0]); ab = np.sort(np.abs(ev))[::-1]
    sec00 = float(ab[1] / abs(lam)); del T, ev
    rows = []
    for bb in range(len(keys)):
        if bb == b00: continue
        mb = sizes[bb]; Tb = build(bb, X0, X1, y0, y1)
        if mb <= 400:
            evb = np.linalg.eigvals(Tb); rho = float(np.max(np.abs(evb))); op = float(np.linalg.norm(Tb, 2))
        else:
            rho = float(np.max(np.abs(eigs(Tb, k=2, which='LM', return_eigenvectors=False, tol=1e-9, maxiter=20000)))); op = None
        if mb <= 64:
            zb = float(np.linalg.norm(np.linalg.matrix_power(Tb / lam, 7)))
        else:
            P = (rng.standard_normal((mb, 8)) + 1j * rng.standard_normal((mb, 8))) / math.sqrt(2); Xp = P
            for _ in range(7): Xp = (Tb @ Xp) / lam
            zb = float(math.sqrt(np.mean(np.sum(np.abs(Xp) ** 2, axis=0))))
        rows.append(dict(block=bb, key=[int(k) for k in keys[bb]], m=int(mb), rho_over_lam0=rho / abs(lam), op_over_lam0=(op / abs(lam)) if op is not None else None, ZbF=zb)); del Tb
    rows.sort(key=lambda r: -r['rho_over_lam0'])
    sumZ = sum(r['ZbF'] for r in rows); l2Z = math.sqrt(sum(r['ZbF'] ** 2 for r in rows))
    rec = dict(point=name, x=[X0, X1], lam0=[lam.real, lam.imag], abs_lam0=abs(lam), second_b00_over_lam0=sec00, max_rho_other_over_lam0=rows[0]['rho_over_lam0'],
               argmax_block=rows[0]['block'], argmax_key=rows[0]['key'], argmax_m=rows[0]['m'], n_rho_gt_0p5=sum(1 for r in rows if r['rho_over_lam0'] > 0.5),
               n_rho_gt_0p8=sum(1 for r in rows if r['rho_over_lam0'] > 0.8), sum_ZbF_other=sumZ, l2_ZbF_other=l2Z, M_other_sum=WN2 * sumZ,
               top10=rows[:10], wall_s=time.time() - tp, all_blocks=rows)
    out['points'].append(rec)
    log('PT', name, json.dumps({k: v for k, v in rec.items() if k not in ('top10', 'all_blocks')}))
    log('TOP', name, json.dumps([(r['key'], r['m'], round(r['rho_over_lam0'], 4), round(r['ZbF'], 4)) for r in rows[:8]]))
import resource
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00, memavail_end_MiB=memav())
for p in out['points']: p.pop('all_blocks')
json.dump(out, open(os.path.join(HERE, 'a84_blocks.json'), 'w'), indent=1, default=str)
log('BLOCKS_DONE')
