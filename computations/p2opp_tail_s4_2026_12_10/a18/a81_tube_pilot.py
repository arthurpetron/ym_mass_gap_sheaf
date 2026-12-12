"""A81 Thrust 1 (a81_tube_pilot.py): Cholesky-verified derivative norms + single-pass staged build + ACTUAL 4D complex-tube cover pilot at eta = 0.20 next to V_pi0.  U(1)-false.
CHOLESKY UPPER-BOUND LEMMA (proved; rigorous* (float) in use): D (m x m), c > 0.  fl(G) = D^H D + E1 (|E1| <= gam |D^H||D|), H = c^2 I - fl(G) (shift error E3, |E3| <= eps(c^2 + |G_ii|) diag),
  if H has a float Cholesky factor U (U^H U = fl(H) + E2, ||E2||_F <= gam ||U||_F^2, Higham Thm 10.3) then c^2 I - D^H D = U^H U - E2 + E1 + E3 >= -delta I, so
  lambda_max(D^H D) <= c^2 + delta,  ||D||_2 <= sqrt(c^2 + delta),  delta = gam (||D||_F^2 + ||U||_F^2) + eps (||D||_F^2 + sqrt(m) c^2),  gam = 2 gamma_{m+2}.
  c = sqrt(Lanczos est)(1 + tau), tau = 1e-6 (x10 on a failed factorisation).  Plus the float build error of D (single-pass ZGEMM, n_q = 85 terms):
  ||fl(D) - D||_2 <= ||fl(D) - D||_F <= 4 (n_q + 4) eps sum_q |w_q| ||A_q||_F  (entrywise gamma_n bound; ||A_q||_F computed at staging) -> added to every norm and to the s_rig float term.
ANISOTROPIC LOCAL-TAYLOR LEMMA (proved; A78 Delta_2 with per-coordinate complex radii): |w_0| <= r0, |w_1| <= r1 =>
  ||T(z+w) - T(z)|| <= r0 n0 + r1 n1 + (r0^2 n00 + 2 r0 r1 n01 + r1^2 n11)/2 + sum_q ||A_q|| e^{-q.y} (e^k - 1 - k - k^2/2),  k = |q0| r0 + |q1| r1.
  A real 4D box of half-widths (a0, a1, b0, b1) around z lies in the polydisc r_j = hypot(a_j, b_j).  NOTE: an L_inf ball of radius r in (x0,x1,y0,y1) needs polydisc radius r*sqrt(2),
  so the isotropic L_inf radius certified by r_sharp2 is r_sharp2/sqrt(2) (not r_sharp2).
Kato (A78): Delta < s_rig = inf_Gamma sigma_min(zeta - T(z)) - err  => exactly one eigenvalue inside Gamma for every z' in the box; ||P(z')|| <= rho / (s_rig - Delta).
COVER: recursive grid subdivision of the root box; a leaf is accepted iff its box satisfies the lemma at its own centre; exact verifier re-walks the tree (children endpoints
  partition the parent exactly, every leaf re-tested).  sigma_min via A80 Cholesky lower-bound lemma + arc-adaptive Weyl contour (NMAX nodes)."""
import sys, os, math, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a62_common import *
import scipy.linalg as sl
from scipy.linalg import blas, lapack
from scipy.sparse.linalg import eigsh, LinearOperator
import a80_chol_cert_lib as L80
C0c = 0.715; WN2 = 4.111428885058031; t00 = time.time(); pi = math.pi; EPS = 2.220446049250313e-16
OUTD = os.environ.get('OUT81', '/tmp/ym35/a81'); WALLCAP = float(os.environ.get('WALLCAP', '1500')); NMAX = int(os.environ.get('NMAX', '24'))
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, 'wall', round(time.time() - t00, 1), 'rss', rss(), 'memav', memav(), flush=True)
b = [i for i, k in enumerate(keys) if tuple(k) == (0, 0)][0]; m = sizes[b]; HL = harm_list(b); NQ = len(HL); M2 = m * m
ST = json.load(open(os.path.join(HERE, 'a63_strip.json'))); op00rep = {tuple(x[0]): x[1] for x in ST['op00_vs_nu00']}
NUQ = [(q, op00rep[REPS[r]]) for q, r, gi in HL if tuple(q) != (0, 0)]
GAM = 2 * (m + 2) * EPS / (1 - (m + 2) * EPS); L80.m = m; L80.GAM = GAM
NCH = 32; LCH = -(-M2 // NCH); SF = os.path.join(OUTD, 'Astack.bin')
def build_old(spec):   # A80 build (reference, 6 accumulations per harmonic)
    x0, x1, y0, y1 = spec; D = {k: np.zeros((m, m), complex) for k in ('T', 'd0', 'd1', 'd00', 'd01', 'd11')}
    for q, r, gi in HL:
        A = image(gi, r, b); e = np.exp(1j * (q[0] * (x0 + 1j * y0) + q[1] * (x1 + 1j * y1))); D['T'] += e * A
        if q[0]: D['d0'] += (1j * q[0] * e) * A; D['d00'] += (-q[0] * q[0] * e) * A
        if q[1]: D['d1'] += (1j * q[1] * e) * A; D['d11'] += (-q[1] * q[1] * e) * A
        if q[0] and q[1]: D['d01'] += (-q[0] * q[1] * e) * A
        del A
    return D
tp = time.time(); AF = np.zeros(NQ)
with open(SF, 'wb') as f:
    f.truncate(NCH * NQ * LCH * 16)
    for j, (q, r, gi) in enumerate(HL):
        A = image(gi, r, b).reshape(-1); AF[j] = float(np.linalg.norm(A))
        for c in range(NCH):
            seg = A[c * LCH:(c + 1) * LCH]; f.seek(((c * NQ + j) * LCH) * 16); f.write(seg.tobytes())
        del A
t_stage = time.time() - tp; log('STAGED', NQ, 'harmonics', round(t_stage, 1), 's')
QQ = np.array([q for q, r, gi in HL], float)
def weights(spec):
    x0, x1, y0, y1 = spec; e = np.exp(1j * (QQ[:, 0] * (x0 + 1j * y0) + QQ[:, 1] * (x1 + 1j * y1)))
    return np.array([e, 1j * QQ[:, 0] * e, 1j * QQ[:, 1] * e, -QQ[:, 0] ** 2 * e, -QQ[:, 0] * QQ[:, 1] * e, -QQ[:, 1] ** 2 * e])
def build_new(spec):   # single pass: (6 x NQ) @ (NQ x chunk) ZGEMM per chunk
    Wm = weights(spec); out = np.empty((6, M2), complex)
    with open(SF, 'rb') as f:
        for c in range(NCH):
            n = min(LCH, M2 - c * LCH); f.seek(c * NQ * LCH * 16); buf = np.frombuffer(f.read(NQ * LCH * 16), complex).reshape(NQ, LCH)
            out[:, c * LCH:c * LCH + n] = Wm @ buf[:, :n]; del buf
    errs = 4 * (NQ + 4) * EPS * (np.abs(Wm) @ AF)
    return {k: out[i].reshape(m, m) for i, k in enumerate(('T', 'd0', 'd1', 'd00', 'd01', 'd11'))}, dict(zip(('T', 'd0', 'd1', 'd00', 'd01', 'd11'), map(float, errs)))
def chol_upper(Dm):
    G = blas.zherk(1.0, Dm, trans=2, lower=0); DF2 = float(np.linalg.norm(Dm)) ** 2 * 1.01
    op = LinearOperator((m, m), matvec=lambda v: ((Dm @ v).conj() @ Dm).conj(), dtype=complex)
    est = float(eigsh(op, k=1, which='LA', tol=1e-9, return_eigenvectors=False, maxiter=3000)[0]); tau = 1e-6; nf = 0
    while tau < 1:
        c = math.sqrt(max(est, 0.0)) * (1 + tau) + 1e-300; H = -G; H[np.diag_indices(m)] += c * c
        U, info = lapack.zpotrf(H, lower=0, clean=1, overwrite_a=1); nf += 1
        if info == 0:
            UF2 = float(np.linalg.norm(U)) ** 2 * 1.01; delta = GAM * (DF2 + UF2) + EPS * (DF2 + math.sqrt(m) * c * c)
            return dict(ub=math.sqrt(c * c + delta), est=math.sqrt(max(est, 0)), tau=tau, nfact=nf)
        tau *= 10
    return dict(ub=math.sqrt(DF2), est=math.sqrt(max(est, 0)), tau=None, nfact=nf)   # fallback ||D||_F (valid upper bound)
def wts(y): return [(abs(q[0]), abs(q[1]), a * math.exp(-(q[0] * y[0] + q[1] * y[1]))) for q, a in NUQ]
def D_an(W, n, r0, r1):
    s = r0 * n['d0'] + r1 * n['d1'] + 0.5 * (r0 * r0 * n['d00'] + 2 * r0 * r1 * n['d01'] + r1 * r1 * n['d11'])
    for k0, k1, a in W:
        k = k0 * r0 + k1 * r1; s += a * (math.expm1(k) - k - 0.5 * k * k)
    return s
def bis(f, lo=0.0, hi=1.0):
    for _ in range(60):
        mm = 0.5 * (lo + hi); lo, hi = (mm, hi) if f(mm) else (lo, mm)
    return lo
# ---------- benchmark old vs new build + dense vs Cholesky norms at V_pi0, y = (0.2, 0.2)
spec = (pi, 0.0, 0.2, 0.2); tp = time.time(); Do = build_old(spec); t_old = time.time() - tp; Do = {k: Do[k] for k in ('T', 'd11')}
tp = time.time(); Dn, er = build_new(spec); t_new = time.time() - tp
diff = max(float(np.abs(Do[k] - Dn[k]).max()) for k in Do); del Do
tp = time.time(); nd = {k: L80.opn_dense(Dn[k]) for k in ('d0', 'd1', 'd00', 'd01', 'd11')}; t_dn = time.time() - tp
tp = time.time(); nc = {k: chol_upper(Dn[k]) for k in ('d0', 'd1', 'd00', 'd01', 'd11')}; t_cn = time.time() - tp
bench = dict(spec=spec, build_old_s=t_old, build_new_s=t_new, stage_once_s=t_stage, max_abs_diff=diff, norms_dense_s=t_dn, norms_chol_s=t_cn,
             norms=[dict(k=k, dense=nd[k], chol_ub=nc[k]['ub'], ub_minus_dense=nc[k]['ub'] - nd[k], build_err=er[k], tau=nc[k]['tau']) for k in nd])
log('BENCH', json.dumps(bench)); del Dn
# ---------- centre evaluation
I_ = None
def centre(z, lam_prev):
    t_ = {}; tp = time.time(); Dm, er = build_new(z); T = Dm['T'].copy(); t_['build'] = time.time() - tp
    tp = time.time()
    if lam_prev is None: lam_prev = np.linalg.eigvalsh(0.5 * (T + T.conj().T))[-1] + 0j
    lam, gap, uu, vv = L80.eig0(T, lam_prev); rho = 0.5 * gap; t_['eig0'] = time.time() - tp
    tp = time.time(); n = {}
    for k in ('d0', 'd1', 'd00', 'd01', 'd11'): n[k] = chol_upper(Dm[k])['ub'] + er[k]
    t_['norms'] = time.time() - tp; del Dm
    err = max(10 * m * EPS * (float(np.linalg.norm(T)) + abs(lam) + rho), er['T'] + 10 * m * EPS * (abs(lam) + rho))
    tp = time.time(); nodes, traj, tn = L80.contour_adaptive(T, lam, rho, NMAX); t_['contour'] = time.time() - tp
    s = traj[-1]['s_arc'] - err; W = wts((z[2], z[3]))
    tp = time.time(); X = T / lam; X2 = X @ X; X4 = X2 @ X2; X7 = X4 @ X2 @ X; del X, X2, X4
    Zm = (1 + C0c) * np.outer(vv, uu) / (uu @ vv) - X7; M00 = WN2 * float(np.linalg.norm(Zm)); del Zm, X7, T; t_['Z00'] = time.time() - tp
    r_iso = bis(lambda r: D_an(W, n, r, r) < s) if s > 0 else 0.0
    return dict(z=list(z), lam=[lam.real, lam.imag], rho=rho, s_rig=s, err=err, norms=n, n_nodes=len(nodes), r_sharp2_chol=r_iso, r_linf=r_iso / math.sqrt(2), M00=M00, timing=t_, W=W)
def covered(c, hw):
    if c['s_rig'] <= 0: return False, None
    r0 = math.hypot(hw[0], hw[2]); r1 = math.hypot(hw[1], hw[3]); d = D_an(c['W'], c['norms'], r0, r1); return d < c['s_rig'] * (1 - 1e-9), d
ROOT = [tuple(v) for v in json.loads(os.environ['ROOT81'])] if os.environ.get('ROOT81') else [(pi - 0.08, pi), (0.0, 0.08), (0.0, 0.2), (-0.2, 0.2)]
nodes_all = []; t_tree = time.time()
def proc(box, lam_prev, depth):
    if time.time() - t00 > WALLCAP: return dict(box=box, status='WALLCAP')
    z = tuple(0.5 * (a + b_) for a, b_ in box); hw = [0.5 * (b_ - a) for a, b_ in box]
    c = centre(z, lam_prev); ok, d = covered(c, hw); nodes_all.append(c)
    log('C', depth, [round(v, 4) for v in z], 'rho %.4f s %.4f r %.4f M00 %.3f' % (c['rho'], c['s_rig'], c['r_sharp2_chol'], c['M00']), 'ok' if ok else 'split', json.dumps({k: round(v, 2) for k, v in c['timing'].items()}))
    if ok:
        return dict(box=box, leaf=len(nodes_all) - 1, Delta=d, Pbound=c['rho'] / (c['s_rig'] - d))
    hstar = bis(lambda h: covered(c, [min(a, h) for a in hw])[0], 0.0, max(hw))
    hstar = max(hstar, 0.15 * min(hw))
    ns = [max(1, math.ceil(a / (0.85 * hstar))) if a > hstar else 1 for a in hw]
    if all(v == 1 for v in ns): ns[int(np.argmax(hw))] = 2
    E = [[a + (b_ - a) * k / nn for k in range(nn)] + [b_] for (a, b_), nn in zip(box, ns)]
    kids = []
    for i0 in range(ns[0]):
        for i1 in range(ns[1]):
            for i2 in range(ns[2]):
                for i3 in range(ns[3]):
                    ii = (i0, i1, i2, i3); kids.append(proc([(E[j][ii[j]], E[j][ii[j] + 1]) for j in range(4)], complex(*c['lam']), depth + 1))
    return dict(box=box, ns=ns, E=E, kids=kids, parent_eval=len(nodes_all) - 1)
tree = proc(ROOT, None, 0); t_tree = time.time() - t_tree
def verify(nd_):
    if nd_.get('status') == 'WALLCAP': return False, 0
    if 'leaf' in nd_:
        c = nodes_all[nd_['leaf']]; hw = [0.5 * (b_ - a) for a, b_ in nd_['box']]; ok = covered(c, hw)[0] and all(abs(c['z'][j] - 0.5 * sum(nd_['box'][j])) < 1e-15 for j in range(4))
        return ok, 1
    ok = True; nl = 0
    for j in range(4):
        e = nd_['E'][j]; ok &= (e[0] == nd_['box'][j][0] and e[-1] == nd_['box'][j][1] and all(e[k] < e[k + 1] for k in range(len(e) - 1)))
    for kd in nd_['kids']:
        ii = None; o, n_ = verify(kd); ok &= o; nl += n_
    # children boxes are exactly the grid cells
    cells = sorted(tuple(map(tuple, kd['box'])) for kd in nd_['kids']); E = nd_['E']
    want = sorted(tuple((E[j][i[j]], E[j][i[j] + 1]) for j in range(4)) for i in np.ndindex(*nd_['ns'])); ok &= (cells == want)
    return ok, nl
vok, nleaf = verify(tree)
leaves = []
def walk(nd_):
    if 'leaf' in nd_: leaves.append(nd_)
    for kd in nd_.get('kids', []): walk(kd)
walk(tree)
vol = lambda bx: float(np.prod([b_ - a for a, b_ in bx])); Vroot = vol(ROOT); Vleaf = sum(vol(l['box']) for l in leaves)
LC = [nodes_all[l['leaf']] for l in leaves]
sec_c = [sum(c['timing'].values()) for c in nodes_all]
VGLOB = (pi * pi / 4) * 0.2 * 0.4
summ = dict(root=ROOT, cover_verified=bool(vok), n_eval=len(nodes_all), n_leaves=len(leaves), vol_root=Vroot, vol_leaves=Vleaf, wall_tree_s=t_tree,
            sec_per_centre_mean=float(np.mean(sec_c)), sec_per_centre_median=float(np.median(sec_c)),
            min_r_sharp2_chol_leaves=min(c['r_sharp2_chol'] for c in LC) if LC else None, min_r_sharp2_chol_all=min(c['r_sharp2_chol'] for c in nodes_all),
            max_M00_centres=max(c['M00'] for c in nodes_all), max_Pbound_leaves=max(l['Pbound'] for l in leaves) if leaves else None,
            min_rho=min(c['rho'] for c in nodes_all), min_s_rig=min(c['s_rig'] for c in nodes_all),
            lam_spread=[min(c['lam'][0] for c in nodes_all), max(c['lam'][0] for c in nodes_all), min(c['lam'][1] for c in nodes_all), max(c['lam'][1] for c in nodes_all)],
            vol_global_tube=VGLOB, scale=VGLOB / Vroot)
summ['global_hours_pessimistic'] = summ['scale'] * t_tree / 3600
summ['global_centres_pessimistic'] = summ['scale'] * len(nodes_all)
r_ = resource.getrusage(resource.RUSAGE_SELF)
out = dict(label='Cholesky upper/lower + anisotropic Local-Taylor + Kato lemmas proved; norms/s_rig/cover rigorous* (float); extrapolation numeric', U1='U(1)-false', m=m, NQ=NQ,
           bench=bench, summary=summ, centres=[{k: (round(v, 7) if isinstance(v, float) else v) for k, v in c.items() if k != 'W'} for c in nodes_all],
           leaves=[dict(box=l['box'], c=l['leaf'], Delta=l['Delta'], Pbound=l['Pbound']) for l in leaves],
           maxrss_MiB=r_.ru_maxrss / 1024, cpu_s=r_.ru_utime, wall_s=time.time() - t00, memavail_end_MiB=memav())
json.dump(out, open(os.path.join(HERE, 'a81_tube_pilot%s.json' % os.environ.get('TAG81', '')), 'w'), default=str)
os.remove(SF); log('SUMMARY', json.dumps(summ))
