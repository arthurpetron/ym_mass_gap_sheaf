"""A87 Goal 2 (a87_blocks.py): non-b00 block dominance on the eta = 0.20 tube.  U(1)-false.
(i) Plain norms at the two hardest corners zA = V_pi0 + 0.2i(1,1), zB = dm + 0.2i(1,-1): for all 144 non-b00 blocks ||T_b||_2, ||T_b^2||_2^(1/2), rho(T_b) (float; numeric
    for rho/ARPACK) vs |lam0| (b00 Perron, ARPACK LM).  rho(T_b) <= ||T_b^2||^(1/2) <= ||T_b||_2 (proved), so ||T_b||_2 < |lam0| means dominance with NO contour.
(ii) LEAF-WIDE PLAIN-WEYL DOMINANCE LEMMA (proved): on a leaf box B (centre z, real half-widths a_j (x), b_j (y), polydisc radii r_j = hypot(a_j, b_j)),
    sup_B rho(T_b) <= sup_B ||T_b||_2 <= C_b + Delta_b,  C_b = certified ||T_b(z)||_2 upper bound (A81 Cholesky upper-bound lemma on c^2 I - T^H T),
    Delta_b = r0 n0 + r1 n1 + (r0^2 n00 + 2 r0 r1 n01 + r1^2 n11)/2 + sum_q ||A_q||_F e^{-q.y} (e^k - 1 - k - k^2/2), k = |q0| r0 + |q1| r1 (A81 anisotropic Taylor, derivative norms by Frobenius);
    the A86 certificate gives |lam0(z')| >= mu_leaf on B (a86_tube_certify, rounded mu minus 1e-5).  C_b + Delta_b < mu_leaf  =>  block b strictly dominated on all of B.
    Float build error of T_b added: 4 (n_q + 4) eps sum_q |w_q| ||A_q||_F.  rigorous* (float).
Leaves processed worst-first (tiles 7_0.10, 6_0.11 by mu, then the rest by mu), checkpointed to /tmp/ym35/a87/blk_ckpt.json; WALLCAP seconds."""
import sys, os, math, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a62_common import *
import scipy.linalg as sl
from scipy.sparse.linalg import eigs, eigsh, LinearOperator
pi = math.pi; t00 = time.time(); EPS = 2.220446049250313e-16; WALLCAP = float(os.environ.get('WALLCAP', '600')); OUT = '/tmp/ym35/a87'
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
nb = len(keys); b00 = [i for i, k in enumerate(keys) if tuple(k) == (0, 0)][0]
def build(b, z, ders=False):
    m = sizes[b]; T = np.zeros((m, m), complex); D = {k: np.zeros((m, m), complex) for k in ('d0', 'd1', 'd00', 'd01', 'd11')} if ders else None; AF = []; werr = 0.0
    for q, r, gi in harm_list(b):
        A = image(gi, r, b); e = np.exp(1j * (q[0] * (z[0] + 1j * z[2]) + q[1] * (z[1] + 1j * z[3]))); T += e * A; af = float(np.linalg.norm(A)); werr += abs(e) * af
        if tuple(q) != (0, 0): AF.append((abs(q[0]), abs(q[1]), af * abs(e)))
        if ders:
            D['d0'] += (1j * q[0] * e) * A; D['d1'] += (1j * q[1] * e) * A; D['d00'] += (-q[0] * q[0] * e) * A; D['d01'] += (-q[0] * q[1] * e) * A; D['d11'] += (-q[1] * q[1] * e) * A
        del A
    return T, D, AF, 4 * (len(harm_list(b)) + 4) * EPS * werr
def norm2_est(T):
    m = T.shape[0]
    if m <= 400: return float(np.linalg.norm(T, 2))
    op = LinearOperator((m, m), matvec=lambda v: T.conj().T @ (T @ v), dtype=complex)
    return float(math.sqrt(abs(eigsh(op, k=1, which='LM', return_eigenvectors=False, tol=1e-10)[0])))
def norm2_cert(T):
    """A81 Cholesky upper-bound lemma: returns certified upper bound of ||T||_2 (float-rigorous*)."""
    m = T.shape[0]; G = T.conj().T @ T; GF2 = float(np.vdot(G, G).real) ** 0.5; TF2 = float(np.vdot(T, T).real); est = norm2_est(T); gam = 2 * (m + 2) * EPS / (1 - (m + 2) * EPS); tau = 1e-6
    for _ in range(6):
        c = est * (1 + tau); H = -G; H[np.diag_indices(m)] += c * c
        try:
            U = np.linalg.cholesky(H); UF2 = float(np.vdot(U, U).real); delta = gam * (TF2 + UF2) + EPS * (TF2 + math.sqrt(m) * c * c); return math.sqrt(c * c + delta), est
        except np.linalg.LinAlgError: tau *= 10
    return float('inf'), est
def rho_est(T):
    m = T.shape[0]
    if m <= 400: return float(np.max(np.abs(np.linalg.eigvals(T))))
    return float(np.max(np.abs(eigs(T, k=3, which='LM', return_eigenvectors=False, tol=1e-9, maxiter=20000))))
# ---------- (i) corners ----------
CORN = [('V_pi0+0.2i(1,1)', (pi, 0.0, 0.2, 0.2)), ('dm+0.2i(1,-1)', (0.8053981633974483, 0.8053981633974483, 0.2, -0.2))]
res_i = []
if os.environ.get('SKIP_I') != '1':
    for nm, z in CORN:
        T, _, _, _ = build(b00, z); lam = eigs(T, k=3, which='LM', return_eigenvectors=False, tol=1e-12); l0 = float(np.max(np.abs(lam))); del T
        rows = []
        for b in range(nb):
            if b == b00: continue
            T, _, _, _ = build(b, z); n2 = norm2_est(T); n22 = math.sqrt(norm2_est(T @ T)); rh = rho_est(T)
            rows.append(dict(b=b, key=[int(v) for v in keys[b]], m=sizes[b], norm2_over_l0=n2 / l0, norm_sq_half_over_l0=n22 / l0, rho_over_l0=rh / l0)); del T
        cnt = dict(plain_norm_dominated=sum(r['norm2_over_l0'] < 1 for r in rows), sq_norm_dominated=sum(r['norm_sq_half_over_l0'] < 1 for r in rows), rho_dominated=sum(r['rho_over_l0'] < 1 for r in rows))
        top = sorted(rows, key=lambda r: -r['norm2_over_l0'])[:8]
        res_i.append(dict(corner=nm, z=list(z), abs_lam0=l0, counts=cnt, max_norm2_over_l0=top[0]['norm2_over_l0'], max_rho_over_l0=max(r['rho_over_l0'] for r in rows), top8=top, rows=rows))
        log('CORNER', nm, l0, json.dumps(cnt), json.dumps(top[:4]))
    json.dump(res_i, open(OUT + '/corners.json', 'w'))
else: res_i = json.load(open(OUT + '/corners.json'))
# ---------- (ii) leaf-wide (+-1,+-1) ----------
BL4 = [i for i, k in enumerate(keys) if tuple(abs(v) for v in k) == (1, 1)]
ck = json.load(open('/tmp/ym35/a86/tube_ckpt.json')); Cc = json.load(open(os.path.join(HERE, 'a86_tube_certify.json')))
LV = []
for tid, t in ck['done'].items():
    for l in t['leaves']: LV.append(dict(tile=tid, box=l['box'], z=t['cents'][l['c']]['z'], lam=t['cents'][l['c']]['lam']))
assert len(LV) == len(Cc['leaves']) == 277
for i, l in enumerate(LV): assert Cc['leaves'][i]['tile'] == l['tile']; l['mu'] = Cc['leaves'][i]['mu'] - 1e-5; l['i'] = i
pri = sorted(LV, key=lambda l: (0 if l['tile'] in ('7_0.10', '6_0.11') else 1, l['mu']))
CKF = OUT + '/blk_ckpt.json'; done = json.load(open(CKF)) if os.path.exists(CKF) else {}
for l in pri:
    if str(l['i']) in done: continue
    if time.time() - t00 > WALLCAP: break
    tl = time.time(); bx = l['box']; z = l['z']; a = [(bx[j][1] - bx[j][0]) / 2 for j in range(4)]; r0 = math.hypot(a[0], a[2]); r1 = math.hypot(a[1], a[3]); rows = []
    for b in BL4:
        T, D, AF, ferr = build(b, z, ders=True); C, est = norm2_cert(T); nF = {k: float(np.linalg.norm(v)) for k, v in D.items()}; del D, T
        rem = sum(w * (math.expm1(q0 * r0 + q1 * r1) - (q0 * r0 + q1 * r1) - (q0 * r0 + q1 * r1) ** 2 / 2) for q0, q1, w in AF)
        dl = r0 * nF['d0'] + r1 * nF['d1'] + (r0 * r0 * nF['d00'] + 2 * r0 * r1 * nF['d01'] + r1 * r1 * nF['d11']) / 2 + rem
        ub = C + ferr + dl; rows.append(dict(key=[int(v) for v in keys[b]], norm2_centre_est=est, C_cert=C, Delta=dl, ub=ub, ub_over_mu=ub / l['mu'], centre_norm_over_mu=est / l['mu']))
    rec = dict(tile=l['tile'], z=z, r=[r0, r1], mu=l['mu'], abs_lam_centre=abs(complex(*l['lam'])), max_ub_over_mu=max(r['ub_over_mu'] for r in rows), certified=all(r['ub_over_mu'] < 1 for r in rows),
               max_centre_norm_over_mu=max(r['centre_norm_over_mu'] for r in rows), rows=rows, sec=time.time() - tl)
    done[str(l['i'])] = rec; json.dump(done, open(CKF, 'w')); log('LEAF', l['i'], l['tile'], round(rec['max_ub_over_mu'], 4), rec['certified'], round(rec['sec'], 1))
import resource
V = list(done.values()); secs = [v['sec'] for v in V]
out = dict(label='(i) corner norms float (numeric for ARPACK rho); (ii) plain-Weyl lemma proved, leaf bounds rigorous* (float); U(1)-false; ||W||^2=4.1114 (A64)', U1='U(1)-false',
           corners=[{k: v for k, v in c.items() if k != 'rows'} for c in res_i], blocks_4=[[int(v) for v in keys[b]] for b in BL4], m4=[sizes[b] for b in BL4],
           leaves_done=len(V), leaves_certified=sum(v['certified'] for v in V), leaf_max_ub_over_mu=max(v['max_ub_over_mu'] for v in V) if V else None,
           leaf_max_centre_norm_over_mu=max(v['max_centre_norm_over_mu'] for v in V) if V else None, sec_per_leaf=float(np.mean(secs)) if secs else None,
           hours_277=float(np.mean(secs)) * 277 / 3600 if secs else None, leaves=V, maxrss_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'a87_blocks.json'), 'w'), indent=1); log('BLK_DONE', out['leaves_done'], out['leaves_certified'], out['leaf_max_ub_over_mu'], out['hours_277'])
