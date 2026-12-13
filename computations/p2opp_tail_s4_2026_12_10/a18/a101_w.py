"""A101 step 1 (a101_w.py): exact psi-independent subspace compression of L_psi.
L_psi(Y)[g,g'] = va_g(psi)^T Y_{gg'} conj(va_g'(psi)) summed over the columns j of block b grouped by common 'rest' index ro_j (A95 a95_lib Hparts; R = group-sum matrix, D = diag(va), va_j = phi_{s_j}(q(psi)) kh_j).
phi_s(q) has degree <= 2 in q = (sin psi, 0, cos psi, 0) => va_g(psi) lies in a <=5-dim psi-independent subspace of C^{|g|} (harmonics 1, cos psi, sin psi, cos 2psi, sin 2psi).
So Q = blockdiag(Q_g), Q_g = orthonormal basis of span_psi va_g(psi); Ytil_{gg'} = Q_g^T Y_{gg'} conj(Q_g'), L_psi = Wt(psi) Ytil Wt(psi)^H with Wt[ro_g,(g,k)] = c_gk(psi) = Q_g^H va_g(psi) -- exact. U(1)-false."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a96_common import *
t00 = time.time(); sys.stdout.reconfigure(line_buffering=True)
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
nbk = len(keys); NPS = 24; PS = 2 * np.pi * np.arange(NPS) / NPS
PH = np.array([phis_q(np.array([np.sin(p), 0, np.cos(p), 0]))[0] for p in PS])  # (NPS, 14 slots)
sv = np.linalg.svd(PH, compute_uv=False); log('slot-phi matrix (24 psi x', PH.shape[1], 'slots) singular values', [float(x) for x in sv[:8]])
rank_slots = int((sv > 1e-12 * sv[0]).sum())
corner = [b for b in range(nbk) if abs(keys[b][0]) == 1 and abs(keys[b][1]) == 1]
grp = {}; out = dict(label='rigorous* (float64) rank; U(1)-false', rank_slot_matrix=rank_slots, sv_slot=[float(x) for x in sv], blocks={})
def groups_of(b):
    mm_ = sizes[b]; Ib_ = BL.BLK[keys[b]]; A4b = np.array(np.unravel_index(Ib_, (dq,) * 4)); rest_ = [a for a in range(4) if a != S0]
    ro_ = np.ravel_multi_index(A4b[rest_], (dq,) * 3); return ro_, A4b[S0], kh[Ib_]
Qs = {}
def build_Q(b):
    ro_, ss_, kh_ = groups_of(b); order = np.argsort(ro_, kind='stable'); urows = np.unique(ro_); G = []
    for r in urows:
        idx = np.where(ro_ == r)[0]; F = (PH[:, ss_[idx]] * kh_[idx][None, :]).T  # |g| x NPS
        U, s, _ = np.linalg.svd(F, full_matrices=False); rk = int((s > 1e-12 * max(s[0], 1e-300)).sum()); G.append((int(r), idx, U[:, :rk], rk))
    return G
tot_m = 0; tot_r = 0; ng_tot = 0; maxrk = 0; hist = {}
for b in range(nbk):
    G = build_Q(b); Qs[b] = G if b in [b00] + corner else None; rW = sum(g[3] for g in G); mb = sizes[b]
    out['blocks'][str(b)] = dict(key=list(map(int, keys[b])), m=int(mb), groups=len(G), r_W=int(rW), max_group_rank=max(g[3] for g in G), max_group_size=max(len(g[1]) for g in G))
    tot_m += mb; tot_r += rW; ng_tot += len(G); maxrk = max(maxrk, max(g[3] for g in G))
    for g in G: hist[(len(g[1]) if len(g[1]) < 6 else 6, g[3])] = hist.get((len(g[1]) if len(g[1]) < 6 else 6, g[3]), 0) + 1
log('all 145 blocks: sum m', tot_m, 'sum r_W', tot_r, 'groups', ng_tot, 'max group rank', maxrk)
out['sum_m_all145'] = int(tot_m); out['sum_rW_all145'] = int(tot_r); out['groups_all145'] = int(ng_tot); out['hist_(size>=6->6, rank)'] = {str(k): v for k, v in sorted(hist.items())}
for b in [b00] + corner: log('block', list(map(int, keys[b])), json.dumps(out['blocks'][str(b)]))
# exact-equivalence verification: direct vs compressed at 32 psi
rng = np.random.default_rng(7); YD = '/tmp/ym35/a97'; PS32 = 2 * np.pi * (np.arange(32) + 0.37) / 32; ver = {}
for b in [b00] + corner:
    ro_, ss_, kh_ = groups_of(b); mm_ = sizes[b]; urows = np.unique(ro_); pos = {int(r): i for i, r in enumerate(urows)}; ng = len(urows)
    Rg = sp.csr_matrix((np.ones(mm_), ([pos[int(r)] for r in ro_], np.arange(mm_))), shape=(ng, mm_)); G = build_Q(b); rW = sum(g[3] for g in G)
    Q = np.zeros((mm_, rW), complex); off = 0; gofs = []
    for gi, (r, idx, U, rk) in enumerate(G): Q[np.ix_(idx, np.arange(off, off + rk))] = U; gofs.append((pos[r], off, rk)); off += rk
    Ys = {'dm_d0sq_A97': np.load(f'{YD}/Y_{b}.npy').astype(complex), 'random_complex': rng.standard_normal((mm_, mm_)) + 1j * rng.standard_normal((mm_, mm_))}
    for name, Y in Ys.items():
        Yt = Q.T @ Y @ Q.conj(); emax = 0.0; hmax = 0.0
        for p in PS32:
            ph = phis_q(np.array([np.sin(p), 0, np.cos(p), 0]))[0]; va = ph[ss_] * kh_; N_ = (va[:, None] * Y) * va.conj()[None, :]; Hd = Rg @ N_; Hd = (Rg @ Hd.T).T
            c = Q.conj().T @ va; assert np.linalg.norm(Q @ c - va) < 1e-12 * np.linalg.norm(va)
            rows = [pos[r] for (r, idx, U, rk) in G]; Wt = sp.csr_matrix((np.concatenate([c[o:o + rk] for (_, o, rk) in gofs]), (np.repeat([gp for gp, o, rk in gofs], [rk for gp, o, rk in gofs]), np.concatenate([np.arange(o, o + rk) for gp, o, rk in gofs]))), shape=(ng, rW))
            Hc = Wt @ Yt; Hc = Hc @ Wt.conj().T.toarray() if False else (Wt @ Yt) @ Wt.conj().T
            Hc = np.asarray(Hc.todense()) if sp.issparse(Hc) else np.asarray(Hc)
            emax = max(emax, float(np.abs(Hd - Hc).max())); hmax = max(hmax, float(np.abs(Hd).max()))
        ver[f'{keys[b][0]},{keys[b][1]}|{name}'] = dict(max_abs_err=emax, max_abs_H=hmax, rel_err=emax / hmax, m=int(mm_), r_W=int(rW), fro_Y=float(np.linalg.norm(Y)), fro_Ytilde=float(np.linalg.norm(Yt)))
        log('verify', keys[b], name, json.dumps(ver[f'{keys[b][0]},{keys[b][1]}|{name}']))
    del Ys
out['verify_32psi'] = ver; out['wall_s'] = time.time() - t00; out['maxrss_MiB'] = rss()
json.dump(out, open(os.path.join(HERE, 'a101_w.json'), 'w'), indent=1); log('DONE')

