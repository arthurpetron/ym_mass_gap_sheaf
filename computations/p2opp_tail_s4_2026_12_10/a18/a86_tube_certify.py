"""A86 copy (paths/outputs only). A84 copy of a83_tube_certify.py (paths/outputs only; identical lemmas). A83 Goal 2 (a83_tube_certify.py): certified branch continuity + finite leaf-wide sup M00 on the global eta=0.20 tube cover (/tmp/ym35/a86/tube_ckpt.json).
U(1)-false.  Lemmas below proved; all numbers rigorous* (float64, not arb); ||W||^2 = 4.1114 from A64 (caveat inherited).
Notation per leaf B_i: centre z_i, computed eigenvalue lt_i (float), contour Gamma_i = {|zeta - lt_i| = rho_i}, certified s_i <= inf_Gamma sigma_min(zeta - T_i) (A80/A81 Cholesky),
exactly one (simple) eigenvalue lam_i of T_i inside Gamma_i, d(z) >= ||T(z) - T_i||_2 (anisotropic Local-Taylor D_an, polydisc radii |z - z_i| per complex coordinate), d(z) <= d_i < s_i on B_i.
 (L1) MAX-PRINCIPLE RESOLVENT LEMMA.  h(zeta) = (zeta - lam_i) R_i(zeta) is analytic on the closed disc (simple pole removed), so ||R_i(zeta)|| <= (rho_i + e_i) / (s_i |zeta - lam_i|)
   inside the disc, where e_i >= |lam_i - lt_i|.  If mu (in the disc) is an eigenvalue of T_i + E then sigma_min(mu - T_i) <= ||E||, hence |mu - lam_i| <= ||E|| (rho_i + e_i) / s_i.
 (L2) CENTRE-ERROR LEMMA.  lt_i is an exact eigenvalue of T_i + E0, E0 = -r v^*/||v||^2, ||E0|| = res_i (residual, float-slacked); by (L1): e_i <= res_i rho_i / (s_i - res_i).
 (L3) INNER-DISC LEMMA.  For z in B_i the unique eigenvalue lam_i(z) of T(z) inside Gamma_i lies in D(lt_i, r_i(z)), r_i(z) = d(z)(rho_i + e_i)/s_i + e_i  (leaf-wide: r_i = d_i(...)).
 (L4) POINT-BRIDGE CONTINUITY LEMMA.  If closed leaves B_i, B_j meet, pick z_* in B_i cap B_j.  If |lt_i - lt_j| + r_j(z_*) < rho_i, then lam_j(z_*) lies in the open disc of Gamma_i, which
   holds exactly one eigenvalue of T(z_*), so lam_j(z_*) = lam_i(z_*).  Both are continuous eigenvalue branches on the connected (convex) set B_i cap B_j; the coincidence set is closed, and open
   (near a coincidence point lam_j stays in the open disc of Gamma_i), so lam_i = lam_j on all of B_i cap B_j.  Symmetric with i <-> j.  A connected certified graph containing a leaf whose
   branch is the real-axis Perron eigenvalue => ONE analytic (Perron) branch on the union of the leaves.
 (M') FINITE LEAF-WIDE M00.  Z00 = (1+c) P - X^7, X = T/lam(z).  P(z) = (1/2 pi i) oint_Gamma_i R(zeta,z), ||R(zeta,z)|| <= 1/(s_i - d_i) (Neumann) => ||P(z)||_F = ||P(z)||_2 <= rho_i/(s_i - d_i) (rank 1).
   |lam(z)| >= mu_i := |lt_i| - r_i > 0 (L3).  ||T(z)||_2 <= tau_i + d_i, ||T(z)||_F <= ||T_i||_F + dF_i, ||T^7 - T_i^7||_F <= 7 (tau_i + d_i)^6 dF_i, ||T_i^7||_F = X7F_i |lt_i|^7.
   => sup_B ||X^7||_F <= min( ((tau+d)/mu)^6 (||T_i||_F + dF)/mu ,  7 (tau+d)^6 dF / mu^7 + X7F (|lt|/mu)^7 );  sup_B M00 <= ||W||^2 [ (1+c) rho/(s-d) + that ] (1 + 1e-10)."""
import sys, os, math, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a62_common import *
t00 = time.time(); pi = math.pi; EPS = 2.220446049250313e-16; C0c = 0.715; WN2 = 4.111428885058031
CK = os.environ.get('CK83', '/tmp/ym35/a86/tube_ckpt.json'); ck = json.load(open(CK)); ETA = ck['eta']
def memav(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
b = [i for i, k in enumerate(keys) if tuple(k) == (0, 0)][0]; m = sizes[b]; HL = harm_list(b); NQ = len(HL); M2 = m * m
ST = json.load(open(os.path.join(HERE, 'a63_strip.json'))); op00rep = {tuple(x[0]): x[1] for x in ST['op00_vs_nu00']}
NUQ = [(q, op00rep[REPS[r]]) for q, r, gi in HL if tuple(q) != (0, 0)]
QQ = np.array([q for q, r, gi in HL], float)
def wts(y): return [(abs(q[0]), abs(q[1]), a * math.exp(-(q[0] * y[0] + q[1] * y[1]))) for q, a in NUQ]
def D_an(W, n, r0, r1):
    s = r0 * n['d0'] + r1 * n['d1'] + 0.5 * (r0 * r0 * n['d00'] + 2 * r0 * r1 * n['d01'] + r1 * r1 * n['d11'])
    for k0, k1, a in W:
        k = k0 * r0 + k1 * r1; s += a * (math.expm1(k) - k - 0.5 * k * k)
    return s
LV = []; Cs = []
for tid, t in ck['done'].items():
    for l in t['leaves']: LV.append(dict(tile=tid, **l)); Cs.append(t['cents'][l['c']])
n = len(LV); print('leaves', n, 'tiles', len(ck['done']), flush=True)
# ---- residual / ||T||_F for centres lacking them (A82 tiles): stream-build T(z_i)
need = sorted({i for i in range(n) if 'res' not in Cs[i]}, key=lambda i: Cs[i]['vec'])
SF = '/tmp/ym35/a86/Astack_cert.bin'; AF = np.zeros(NQ)
def Tbuild(z):
    x0, x1, y0, y1 = z; w = np.exp(1j * (QQ[:, 0] * (x0 + 1j * y0) + QQ[:, 1] * (x1 + 1j * y1))); T = np.zeros(M2, complex); CH = 1 << 18
    with open(SF, 'rb') as f:
        for j in range(NQ):
            f.seek(j * M2 * 16); T += w[j] * np.frombuffer(f.read(M2 * 16), complex)
    return T.reshape(m, m), 4 * (NQ + 4) * EPS * float(np.abs(w) @ AF)
if need or True:
    with open(SF, 'wb') as f:
        for j, (q, r, gi) in enumerate(HL):
            A = image(gi, r, b).reshape(-1); AF[j] = float(np.linalg.norm(A)); f.write(A.tobytes()); del A
    print('STAGED', round(time.time() - t00, 1), 'need', len(need), flush=True)
done_rb = {}
for i in range(n):
    c = Cs[i]
    if 'res' in c and 'resc' not in c:
        T, erT = None, None
    if 'res' not in c and c['vec'] not in done_rb:
        T, erT = Tbuild(c['z']); vv = np.load(c['vec'])[0]; lt = complex(*c['lam'])
        res = float(np.linalg.norm(T @ vv - lt * vv)) / float(np.linalg.norm(vv)); TF = float(np.linalg.norm(T))
        done_rb[c['vec']] = (res, TF, erT); del T
    if 'res' not in c: c['res'], c['TF'], c['erT'] = done_rb[c['vec']]
for c in Cs:
    lt = abs(complex(*c['lam'])); erT = c.get('erT', c['n']['d0'] * 0 + 0.0)
    if 'erT' not in c:   # new-centre build error not stored: bound it by the same formula from the centre's weights
        x0, x1, y0, y1 = c['z']; w = np.exp(1j * (QQ[:, 0] * (x0 + 1j * y0) + QQ[:, 1] * (x1 + 1j * y1))); erT = 4 * (NQ + 4) * EPS * float(np.abs(w) @ AF)
    c['resc'] = c['res'] + erT + 10 * m * EPS * (c['TF'] + lt) + 1e-14
    c['e'] = c['resc'] * c['rho'] / (c['s'] - c['resc'])
print('RESIDUALS', round(time.time() - t00, 1), 'max res', max(c['res'] for c in Cs), 'max e', max(c['e'] for c in Cs), flush=True)
os.remove(SF)
def rpt(i, zs):
    c = Cs[i]; z = c['z']; r0 = math.hypot(zs[0] - z[0], zs[2] - z[2]); r1 = math.hypot(zs[1] - z[1], zs[3] - z[3])
    d = D_an(wts((z[2], z[3])), c['n'], r0, r1); return d * (c['rho'] + c['e']) / c['s'] + c['e']
# ---- leaf-wide inner radius + M00
for i, l in enumerate(LV):
    c = Cs[i]; d = l['d']; s = c['s']; rho = c['rho']; lt = abs(complex(*c['lam']))
    r = d * (rho + c['e']) / s + c['e']; mu = lt - r; tau = c['tau']; dF = l['dF']
    Pn = rho / (s - d)
    if mu > 0:
        xa = ((tau + d) / mu) ** 6 * (c['TF'] + dF) / mu; xb = 7 * (tau + d) ** 6 * dF / mu ** 7 + c['X7F'] * (lt / mu) ** 7
        Mb = WN2 * ((1 + C0c) * Pn + min(xa, xb)) * (1 + 1e-10) + 1e-10
    else: xa = xb = Mb = float('inf')
    l.update(r_in=r, r_in_over_rho=r / rho, mu=mu, Pn=Pn, X7a=xa, X7b=xb, M00b83=Mb)
# ---- continuity
B = np.array([l['box'] for l in LV]); par = list(range(n))
def find(a):
    while par[a] != a: par[a] = par[par[a]]; a = par[a]
    return a
edges = cert = 0; fails = []; margins = []
for i in range(n):
    inter = np.all((np.minimum(B[i, :, 1], B[:, :, 1]) - np.maximum(B[i, :, 0], B[:, :, 0])) >= -1e-12, axis=1)
    for j in np.nonzero(inter)[0]:
        j = int(j)
        if j <= i: continue
        edges += 1; lo = np.maximum(B[i, :, 0], B[j, :, 0]); hi = np.minimum(B[i, :, 1], B[j, :, 1]); hi = np.maximum(hi, lo)
        zi, zj = np.array(Cs[i]['z']), np.array(Cs[j]['z']); dl = abs(complex(*Cs[i]['lam']) - complex(*Cs[j]['lam']))
        best = -1e9
        for zs in (np.clip(zi, lo, hi), np.clip(zj, lo, hi), np.clip(0.5 * (zi + zj), lo, hi)):
            best = max(best, Cs[i]['rho'] - dl - rpt(j, zs), Cs[j]['rho'] - dl - rpt(i, zs))
        margins.append(best)
        if best > 0: cert += 1; par[find(i)] = find(j)
        else: fails.append(dict(i=i, j=j, margin=best, dl=dl))
comps = len({find(i) for i in range(n)})
# ---- anchor: leaf containing y = 0; real projection Hermitian, top eigenvalue inside Gamma
anc = next((i for i, l in enumerate(LV) if l['box'][2][0] <= 0 <= l['box'][2][1] and l['box'][3][0] <= 0 <= l['box'][3][1]), None)
anchor = None
if anc is not None:
    from a62_common import image as _im
    x0, x1 = Cs[anc]['z'][0], Cs[anc]['z'][1]; T = np.zeros((m, m), complex)
    for q, r, gi in HL: T += np.exp(1j * (q[0] * x0 + q[1] * x1)) * _im(gi, r, b)
    herm = float(np.abs(T - T.conj().T).max()); ev = np.linalg.eigvalsh(0.5 * (T + T.conj().T)); top = float(ev[-1]); del T
    dist = abs(top - complex(*Cs[anc]['lam']))
    anchor = dict(leaf=anc, z_real=[x0, x1, 0, 0], herm_defect=herm, lam_top=top, second=float(ev[-2]), rho=Cs[anc]['rho'], dist=dist,
                  ok=bool(dist + 1e-10 < Cs[anc]['rho'] and herm < 1e-12), anchor_component=find(anc))
compsizes = {}
for i in range(n): compsizes[find(i)] = compsizes.get(find(i), 0) + 1
r_ = resource.getrusage(resource.RUSAGE_SELF)
fin = [l['M00b83'] for l in LV]
out = dict(label='L1-L4, M-prime proved (docstring); numbers rigorous* (float); U(1)-false; ||W||^2=4.1114 (A64)', U1='U(1)-false', eta=ETA, tiles=len(ck['done']), n_leaves=n,
    adj_pairs=edges, cert_pairs=cert, uncert_pairs=len(fails), components=comps, component_sizes=sorted(compsizes.values(), reverse=True), anchor=anchor,
    min_edge_margin=min(margins) if margins else None, median_edge_margin=float(np.median(margins)) if margins else None, uncert_examples=fails[:10],
    max_r_in_over_rho=max(l['r_in_over_rho'] for l in LV), median_r_in_over_rho=float(np.median([l['r_in_over_rho'] for l in LV])), min_mu_over_lam=min(l['mu'] / abs(complex(*Cs[i]['lam'])) for i, l in enumerate(LV)),
    sup_M00_leafwide_cert=max(fin), median_M00_leafwide_cert=float(np.median(fin)), n_finite=sum(math.isfinite(x) for x in fin), max_M00_centres=max(c['M00c'] for c in Cs),
    max_Pn=max(l['Pn'] for l in LV), max_e=max(c['e'] for c in Cs), max_res=max(c['res'] for c in Cs),
    per_tile={tid: max(l['M00b83'] for l in LV if l['tile'] == tid) for tid in ck['done']},
    leaves=[dict(tile=l['tile'], r_in_over_rho=round(l['r_in_over_rho'], 5), mu=round(l['mu'], 5), Pn=round(l['Pn'], 4), M00b=round(l['M00b83'], 4)) for l in LV],
    maxrss_MiB=r_.ru_maxrss / 1024, memav_MiB_end=memav(), wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'a86_tube_certify.json'), 'w'), default=str)
print('CERT', json.dumps({k: v for k, v in out.items() if k not in ('leaves', 'per_tile')}, default=str))
