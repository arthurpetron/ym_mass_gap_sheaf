"""A62 cell pass: Global 2D T_ex lower bound + Global 2D Perron gap on Delta (hence R^2 by the D4 x Z2 symmetry used since A61), from a62_vertices.json.
Lemma B (bilinear, proved): F matrix-valued C^2 on a square cell of side h, I F its bilinear interpolant of the 4 corner values (convex weights):
 ||F - I F|| <= (h^2/8)(sup||d0^2 F|| + sup||d1^2 F||) =: E_b  (Peano kernel >= 0, I_x contractive).  For T_b: sup||d_i^2 T_b|| <= min(S_ii^b (per-block nu-norms), A61 global op bound 5.448).
Hence (concavity of lambda_min, convexity of lambda_max and of Ky Fan lambda_0+lambda_1):
 lambda_min(T_b) >= min_corners lambda_min - E_b;  lambda_max(T_b) <= max_corners lambda_max + E_b;  (lambda_0+lambda_1)(T_b0) <= max_corners (l0+l1) + 2 E_b0.
lambda_0(T_b0(t)) >= r_j(t) = v_j^dag T_b0(t) v_j (Courant-Fischer) for every corner Perron vector v_j; r_j scalar trig poly, minimised on an 8x8 subcell grid + scalar Lemma B.
Analytic blocks (A62 pass 1): lambda_min >= lmin(A_00) - N_b, ||T_b|| <= sup_norm_b.  Strip: Kato/Weyl, ||T(t+i s) - T(t)|| <= sum_q ||A_q|| (e^{(|q0|+|q1|) R} - 1) < g*/2.
rigorous* (float).  -> a62_perron2d.json, a62_tex2d.json"""
import numpy as np, json, os
HERE = os.path.dirname(os.path.abspath(__file__))
Vt = json.load(open(os.path.join(HERE, 'a62_vertices.json'))); B = json.load(open(os.path.join(HERE, 'a62_blocks.json')))['blocks']
GB = json.load(open(os.path.join(HERE, 'a61_bounds.json'))); Z = np.load('/tmp/ym35/a62/rayleigh.npz')
h = Vt['h']; EPS = Vt['EPS']; V = [tuple(v) for v in Vt['vertices']]; vi = {v: k for k, v in enumerate(V)}; b0 = Vt['b0']; mesh = Vt['mesh_blocks']
lam0 = np.array(Vt['lam0']); lam1 = np.array(Vt['lam1']); C = Z['C']; HALF = Z['HALF'].astype(float)
Sop = GB['bounds']['op']['d0^2 d1^0'] + GB['bounds']['op']['d0^0 d1^2']
E = {b: h * h / 8 * min(B[b]['S00'] + B[b]['S11'], Sop) for b in range(len(B))}
lminv = {}; lmaxU = {}
for b in mesh:
    R = Vt['res'][str(b)]; lminv[b] = np.array([-EPS if ok else e for ok, e in zip(R['lmin_ok'], R['lmin_eig'])])
    if R['lmax_U'][0] is not None: lmaxU[b] = np.array(R['lmax_U'])
cmpb = sorted(lmaxU); other_sup = max([B[b]['sup_norm'] for b in range(len(B)) if b not in lmaxU and b != b0] + [0.0])
# T_ex
tex_cells = []; tex_blk = {}
for (i, j) in Vt['cells']:
    cv = [vi[(i + a, j + c)] for a in (0, 1) for c in (0, 1)]; worst = (np.inf, None)
    for b in mesh:
        lb = float(lminv[b][cv].min() - E[b]); tex_blk[b] = min(tex_blk.get(b, np.inf), lb)
        if lb < worst[0]: worst = (lb, b)
    tex_cells.append(dict(cell=[i, j], lb=worst[0], blk=worst[1]))
an = {b: B[b]['lmin_lb_analytic'] for b in range(len(B)) if b not in mesh}
tw = min(tex_cells, key=lambda c: c['lb']); glob = min(tw['lb'], min(an.values()))
tex = dict(theorem='lambda_min(T_ex(t0,t1)) >= LB on 100% of Delta, all 145 blocks', LB=glob, threshold=-0.03, PASS=bool(glob >= -0.03), NG=Vt['NG'], h=h,
           n_blocks_analytic=len(an), n_blocks_mesh=len(mesh), analytic_min=min(an.values()), mesh_min=tw['lb'], worst_cell=tw, worst_block_key=B[tw['blk']]['key'],
           E_max=max(E[b] for b in mesh), n_cells=len(tex_cells), n_cells_pass=sum(c['lb'] >= -0.03 for c in tex_cells), vertex_lmin_fallbacks=Vt['nfallback'],
           per_block_mesh_lb={str(b): tex_blk[b] for b in mesh}, method='Lemma B, zpotrf(T+1e-4 I) at vertices', tag='U(1)-false', label='rigorous* (float)')
json.dump(tex, open(os.path.join(HERE, 'a62_tex2d.json'), 'w'), indent=1)
# Perron
ns = 9; pc = []
for (i, j) in Vt['cells']:
    cv = [vi[(i + a, j + c)] for a in (0, 1) for c in (0, 1)]
    s0, s1 = np.meshgrid(np.linspace(i * h, (i + 1) * h, ns), np.linspace(j * h, (j + 1) * h, ns)); pts = np.stack([s0.ravel(), s1.ravel()], 1); hs = h / (ns - 1)
    Ph = np.exp(1j * (pts @ HALF.T)); l0lb = -np.inf
    for k in cv:
        r = 2 * np.real(Ph @ C[k]); d2 = 2 * np.sum((HALF[:, 0] ** 2 + HALF[:, 1] ** 2) * np.abs(C[k])); l0lb = max(l0lb, float(r.min() - hs * hs / 8 * d2))
    l1ub = float((lam0[cv] + lam1[cv]).max() + 2 * E[b0] - l0lb)
    cub = max([float(lmaxU[b][cv].max() + E[b]) for b in cmpb] + [other_sup])
    negub = max(EPS + E[b] for b in mesh)
    comp = max(l1ub, cub, negub); pc.append(dict(cell=[i, j], l0lb=l0lb, l1ub_b0=l1ub, cmp_ub=cub, gap=l0lb - comp,
              src='b0' if comp == l1ub else ('cmp' if comp == cub else 'neg')))
w = min(pc, key=lambda c: c['gap']); g = w['gap']
on = {k: v for k, v in GB['rep_op'].items()}; osz = GB['orbit_sizes']
def dT(R): return sum(osz[k] * on[k] * (np.exp((sum(abs(int(x)) for x in k.strip('()').split(','))) * R) - 1) for k in on if k != '(0, 0)')
Rs = 0.0
if g > 0:
    lo, hi = 0.0, 1.0
    for _ in range(60):
        mid = (lo + hi) / 2; (lo, hi) = (mid, hi) if dT(mid) < g / 2 else (lo, mid)
    Rs = lo
per = dict(theorem='lambda_0(t) - max_{j>=1}|lambda_j(t)| >= g* on 100% of Delta (all 145 blocks)', g_star=g, PASS=bool(g > 0), NG=Vt['NG'], h=h, n_cells=len(pc),
           n_cells_pos=sum(c['gap'] > 0 for c in pc), worst_cell=w, worst_cell_t=[w['cell'][0] * h, w['cell'][1] * h], competitor_blocks=[B[b]['key'] for b in cmpb], other_sup=other_sup,
           lam0_vertex_min=float(lam0.min()), lam0_vertex_max=float(lam0.max()), E_b0=E[b0], R_star=Rs, R_star_def='Kato: ||T(t+is)-T(t)|| < g*/2 for |s_i| < R*, uniform in t',
           rayleigh_selfcheck=Vt['rayleigh_selfcheck'], tag='U(1)-false', label='rigorous* (float)', cells=pc)
json.dump(per, open(os.path.join(HERE, 'a62_perron2d.json'), 'w'), indent=1)
print('TEX', json.dumps({k: v for k, v in tex.items() if k != 'per_block_mesh_lb'}))
print('PERRON', json.dumps({k: v for k, v in per.items() if k != 'cells'}))
srcs = {}; [srcs.__setitem__(c['src'], srcs.get(c['src'], 0) + 1) for c in pc]; print('worst-source counts', srcs)
print('5 worst cells', sorted([(round(c['gap'], 4), c['cell'], c['src']) for c in pc])[:5])
