"""A63 Goal 1: tightened uniform 2D analyticity strips for P_0(t0,t1) (b00 Perron projector, hence G'_poly) and for the global Perron projector of T_ex.
Inputs: A61 rep harmonics (/tmp/ym35/a61/Aq2d via a62_common), a62_perron2d.json (per-cell certified l0lb, l1ub_b0, cmp_ub on the h=pi/22 mesh of Delta), a62_blocks.json.
Perturbation (proved, from A61 (1a)): T(t+is) - T(t) = sum_{q != 0} A_q e^{iq.t}(e^{-q.s} - 1), |e^{-q.s} - 1| <= e^{|q.s|} - 1, and
 l_inf polydisc |s_i| < R: |q.s| <= (|q0|+|q1|) R;   l_1 ball |s0|+|s1| < R: |q.s| <= max(|q0|,|q1|) R.
 So ||T_b(t+is) - T_b(t)|| <= D_b(R) = sum_{q != 0} a_{q,b} (e^{k(q) R} - 1), a_{q,b} >= ||A_{q,b}||_2 (block-diagonal harmonics).
Kato/Riesz (proved, U(1)-true): T_b(t) Hermitian; circle Gamma of radius rho about lambda_0(t); T_b(t)+E-z invertible on Gamma if ||E|| < dist(z, spec T_b(t)).
 (i) b00-only (P_0, lambda_0 of block (0,0)): holomorphic & rank 1 if 2 D_00 < g00(t) := lambda_0 - lambda_1 of block (0,0).
 (ii) global (lambda_0 isolated in the WHOLE spectrum): additionally D_00 + D_b < dist(lambda_0(t), spec T_b(t)) for every b != b00.
Per-cell application on the certified A62 mesh (uniform in t in each cell), R_* = min over cells (bisection).  rigorous* (float)."""
import sys as _s, os as _o; _s.path.insert(0, _o.path.dirname(_o.path.abspath(__file__)))
from a62_common import *
P2 = json.load(open(os.path.join(HERE, 'a62_perron2d.json'))); BJ = json.load(open(os.path.join(HERE, 'a62_blocks.json')))['blocks']
b00 = keys.index((0, 0)) if (0, 0) in keys else [i for i, k in enumerate(keys) if tuple(k) == (0, 0)][0]
nb = len(keys)
# nu bounds (min(Frobenius, sqrt(l1 linf))) for all reps x blocks, exact spectral norm for block b00
nu = np.zeros((16, nb)); op00 = np.zeros(16)
for b in range(nb):
    for r in range(16):
        A = rep_blk(r, b); nu[r, b] = min(np.linalg.norm(A), np.sqrt(np.abs(A).sum(0).max() * np.abs(A).sum(1).max()))
        if b == b00: op00[r] = np.linalg.norm(A, 2) * (1 + 1e-13)
print('norms done wall', round(time.time() - t00, 1), 'rss', round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024), flush=True)
def harms(b, use_op=False):
    H = harm_list(b); assert len(H) == 85
    out = []
    for q, r, gi in H:
        src = BM[gi][b][0]; a = op00[r] if (use_op and src == b00 and b == b00) else nu[r, src]
        if q != (0, 0): out.append((q, a))
    return out
H00 = harms(b00, True); H00nu = harms(b00, False)
def D(H, R, norm):
    return sum(a * (np.expm1((abs(q[0]) + abs(q[1])) * R) if norm == 'linf' else np.expm1(max(abs(q[0]), abs(q[1])) * R)) for q, a in H)
def bis(f, lo=0.0, hi=2.0):
    for _ in range(80):
        m = 0.5 * (lo + hi); lo, hi = (m, hi) if f(m) else (lo, m)
    return lo
cells = P2['cells']
g00 = min(c['l0lb'] - c['l1ub_b0'] for c in cells); gcmp = min(c['l0lb'] - c['cmp_ub'] for c in cells); l0min = min(c['l0lb'] for c in cells)
w00 = min(cells, key=lambda c: c['l0lb'] - c['l1ub_b0'])
# per-harmonic table for b00
tab00 = sorted([(list(q), a) for q, a in H00], key=lambda x: (-x[1]))
# competitor / other blocks
cmpkeys = [tuple(k) for k in P2['competitor_blocks']]; cmpb = [i for i, k in enumerate(keys) if tuple(k) in cmpkeys]
othb = [b for b in range(nb) if b != b00 and b not in cmpb]
Hb = {b: harms(b) for b in range(nb) if b != b00}
res = dict(tag='U(1)-false', label='rigorous* (float)', b00=b00, b00_size=sizes[b00], g00_min=g00, g00_worst_cell=w00['cell'], gcmp_min=gcmp, g_star_A62=P2['g_star'], l0lb_min=l0min,
           op00_vs_nu00=[[list(REPS[r]), float(op00[r]), float(nu[r, b00])] for r in range(16)], b00_harmonics_top=tab00[:12], sum_b00_harm_op=float(sum(a for q, a in H00)))
for norm in ('linf', 'l1'):
    # (i) b00-only, uniform gap and per-cell
    R00u = bis(lambda R: 2 * D(H00, R, norm) < g00)
    R00c = min(bis(lambda R, c=c: 2 * D(H00, R, norm) < c['l0lb'] - c['l1ub_b0']) for c in cells)
    R00nu = bis(lambda R: 2 * D(H00nu, R, norm) < g00)
    # (ii) global: per cell, 2 D00 < g00_cell, D00 + D_b < l0lb - cmp_ub (competitors), D00 + D_b < l0lb - sup_norm_b (others)
    def okglob(R, c):
        d0 = D(H00, R, norm)
        if 2 * d0 >= c['l0lb'] - c['l1ub_b0']: return False
        if d0 + max(D(Hb[b], R, norm) for b in cmpb) >= c['l0lb'] - c['cmp_ub']: return False
        return all(d0 + D(Hb[b], R, norm) < c['l0lb'] - BJ[b]['sup_norm'] for b in othb)
    # uniform (worst-cell data) global
    cu = dict(l0lb=l0min, l1ub_b0=l0min - g00, cmp_ub=l0min - gcmp)
    Rgu = bis(lambda R: okglob(R, cu))
    Rgc = min(bis(lambda R, c=c: okglob(R, c)) for c in cells)
    res[norm] = dict(R00_uniform_gap=R00u, R00_percell=R00c, R00_with_nu_norms=R00nu, Rglob_uniform=Rgu, Rglob_percell=Rgc,
                     D00_at_R00u=D(H00, R00u, norm), maxDcmp_at_Rglob_u=max(D(Hb[b], Rgu, norm) for b in cmpb))
    print(norm, json.dumps(res[norm]), flush=True)
# 1D edge comparison (s1 = 0 direction only: |q.s| = |q0| s0)
res['edge1D_R00_uniform'] = bis(lambda R: 2 * sum(a * np.expm1(abs(q[0]) * R) for q, a in H00) < g00)
r_ = resource.getrusage(resource.RUSAGE_SELF); res.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(res, open(os.path.join(HERE, 'a63_strip.json'), 'w'), indent=1); print('RES', json.dumps({k: v for k, v in res.items() if k not in ('op00_vs_nu00', 'b00_harmonics_top')}))
print('TOP', json.dumps(tab00[:8])); print('OPNU', json.dumps(res['op00_vs_nu00']))
