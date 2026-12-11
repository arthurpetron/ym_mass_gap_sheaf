"""A15 float exploration (NOT rigorous): dual LP for the quotient-sphere class C2(kappa,G0) on the quarter sphere b1>=0, b2>=0.
coords: b2 = cos al, b0 = sin al cos et, b1 = sin al sin et; al in [0, pi/2], et in [0, pi].
certificate W = a + b grad g:  div a + q.(a + grad b) + b|q|^2 - 2 kappa b + (lam - f) w >= eps  for all |q| <= G0.
a = A e_al + C e_et, A = 0 on al = pi/2, C = 0 on et = 0, pi; a = 0, b = b_p for al <= al_p (rows 0..NP).
Usage: q2_dual_lp2.py NA NE eps out.npz MAXIT  (A15 v2: margin E >= EPSR*w + eps; dense initial q-net; 3 cuts per violating sample; env EPSR, NRING, NANG)
A15 v3 (17:40 PT): extra samples on the equator strip (row NA-1, u in {.75,.875,1}, v in 9 pts) where w -> 0 and the lam-term cannot absorb errors; env NEQ; LP method fallback highs-ds -> highs-ipm on non-optimal status."""
import numpy as np, sys, json, time
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
w0 = 0.779
def kser(x, S):
    U0 = np.ones_like(x); U1 = 2 * x; K = U0 + 2 * w0 ** 3 * U1; D0 = np.zeros_like(x); D1 = 2 * np.ones_like(x); Kx = 2 * w0 ** 3 * D1
    for s in range(2, S + 1):
        U2 = 2 * x * U1 - U0; D2 = 2 * U1 + 2 * x * D1 - D0; c = (s + 1) * w0 ** (s * (s + 2)); K = K + c * U2; Kx = Kx + c * D2; U0, U1, D0, D1 = U1, U2, D1, D2
    return K, Kx
KT = 4.99448; G0 = 9.9929
NA, NE, eps = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]); NPOLE = 2
al_n = np.linspace(0, np.pi / 2, NA + 1); et_n = np.linspace(0, np.pi, NE + 1); ha = al_n[1]; he = et_n[1]
nn = (NA + 1) * (NE + 1); idx = lambda i, j: i * (NE + 1) + j
# variable layout: A[nn], C[nn], b[nn], lam
nv = 3 * nn + 1; LAM = 3 * nn
def Mf(al, et):
    b0 = np.sin(al) * np.cos(et); b1 = np.sin(al) * np.sin(et); b2 = np.cos(al)
    K, Kx = kser(b0, 4); s2 = np.maximum(1 - b0 * b0, 1e-300); l2 = s2 * (Kx / K) ** 2
    f = l2 * b1 * b1 / s2; wgt = K * b2; return f, wgt
# sample points: 2x2 Gauss per cell
MS = int(__import__('os').environ.get('MS', '3'))
gp = np.linspace(0.0, 1.0, MS) if MS > 1 else np.array([0.5])
if MS > 1: gp = np.clip(gp, 1e-6, 1 - 1e-6)
samples = []
for i in range(NA):
    for j in range(NE):
        for u in gp:
            for v in gp: samples.append((i, j, u, v))
NEQ = int(__import__('os').environ.get('NEQ', '9'))
for j in range(NE):
    for u in (0.75, 0.875, 1 - 1e-6):
        for v in np.clip(np.linspace(0, 1, NEQ), 1e-6, 1 - 1e-6): samples.append((NA - 1, j, u, v))
samples = np.array(samples, dtype=float); NSm = len(samples)
I = samples[:, 0].astype(int); J = samples[:, 1].astype(int); U = samples[:, 2]; V = samples[:, 3]
al = al_n[I] + U * ha; et = et_n[J] + V * he; sa = np.sin(al); ca = np.cos(al)
f, wgt = Mf(al, et)
# bilinear basis: corners (0,0),(1,0),(0,1),(1,1) in (u along al, v along et)
corn = [(0, 0), (1, 0), (0, 1), (1, 1)]
def basis(cu, cv):
    val = (U if cu else 1 - U) * (V if cv else 1 - V)
    du = (1 if cu else -1) * (V if cv else 1 - V) / ha
    dv = (U if cu else 1 - U) * (1 if cv else -1) / he
    return val, du, dv
# Build linear forms for each sample: expression E = divA + q_al*(A + b_al) + q_et*(C + b_et) + b(|q|^2 - 2KT) + lam*wgt - f*wgt
# divA = (1/sa)[d_al(sa A) + d_et C] = ca/sa A + dA/dal + (1/sa) dC/det ; b_al = db/dal ; b_et = (1/sa) db/det
def rows_for(qa, qe):
    r, c, d = [], [], []
    q2 = qa * qa + qe * qe
    for (cu, cv) in corn:
        val, du, dv = basis(cu, cv); node = idx(I + cu, J + cv)
        # A coefficient: ca/sa*val + du + qa*val
        r.append(np.arange(NSm)); c.append(node); d.append(ca / sa * val + du + qa * val)
        # C coefficient: dv/sa + qe*val
        r.append(np.arange(NSm)); c.append(nn + node); d.append(dv / sa + qe * val)
        # b coefficient: qa*du + qe*dv/sa + val*(q2 - 2KT)
        r.append(np.arange(NSm)); c.append(2 * nn + node); d.append(qa * du + qe * dv / sa + val * (q2 - 2 * KT))
    r.append(np.arange(NSm)); c.append(np.full(NSm, LAM)); d.append(wgt)
    return np.concatenate(r), np.concatenate(c), np.concatenate(d)
# fixed variables: A=0 at al=pi/2 row (i=NA); C=0 at j=0,NE; pole rows i<=NPOLE: A=C=0, b equal
bounds = [(None, None)] * (3 * nn) + [(0, None)]
for j in range(NE + 1):
    bounds[idx(NA, j)] = (0, 0)
for i in range(NA + 1):
    bounds[nn + idx(i, 0)] = (0, 0); bounds[nn + idx(i, NE)] = (0, 0)
for i in range(NPOLE + 1):
    for j in range(NE + 1):
        bounds[idx(i, j)] = (0, 0); bounds[nn + idx(i, j)] = (0, 0)
for k in range(nn): bounds[2 * nn + k] = (0, None) if bounds[2 * nn + k] == (None, None) else bounds[2 * nn + k]
Aeq_r, Aeq_c, Aeq_d = [], [], []; ne = 0
for i in range(NPOLE + 1):
    for j in range(NE + 1):
        if (i, j) == (0, 0): continue
        Aeq_r += [ne, ne]; Aeq_c += [2 * nn + idx(i, j), 2 * nn + idx(0, 0)]; Aeq_d += [1, -1]; ne += 1
Aeq = coo_matrix((Aeq_d, (Aeq_r, Aeq_c)), shape=(ne, nv)).tocsr()
import os
EPSR = float(os.environ.get('EPSR', '0.03')); NRING = int(os.environ.get('NRING', '3')); NANG = int(os.environ.get('NANG', '12'))
qset = [(0.0, 0.0)] + [(rr * G0 * np.cos(t), rr * G0 * np.sin(t)) for rr in np.linspace(1.0 / NRING, 1.0, NRING) for t in np.linspace(0, 2 * np.pi, NANG + 1)[:-1]]
# per-sample cut lists: start global set, then add the exact minimiser per sample
cuts_r, cuts_c, cuts_d, rhs = [], [], [], []; nrow = 0
def add_cuts(qa, qe, mask):
    global nrow
    r, c, d = rows_for(qa, qe)
    sel = mask[r]
    # remap rows
    m = np.cumsum(mask) - 1
    cuts_r.append(m[r[sel]] + nrow); cuts_c.append(c[sel]); cuts_d.append(-d[sel])
    rhs.append((-(f * wgt) + eps)[mask] * -1 * -1 * -1 if False else (-(f * wgt)[mask] * -1 - eps) * 1)
    nrow += int(mask.sum())
# constraint: E >= eps  <=>  -(lin part) <= -f*wgt*(-1)... write E = L.x - f*wgt >= eps  ->  -L.x <= -f*wgt - eps
def add(qa, qe, mask):
    global nrow
    qa = np.broadcast_to(qa, (NSm,)).astype(float); qe = np.broadcast_to(qe, (NSm,)).astype(float)
    r, c, d = rows_for(qa, qe); sel = mask[r]; m = np.cumsum(mask) - 1
    cuts_r.append(m[r[sel]] + nrow); cuts_c.append(c[sel]); cuts_d.append(-d[sel]); rhs.append(-(f * wgt)[mask] - eps - EPSR * wgt[mask]); nrow += int(mask.sum())
allm = np.ones(NSm, bool)
for qa, qe in qset: add(qa, qe, allm)
t0 = time.time()
MAXIT = int(sys.argv[5]) if len(sys.argv) > 5 else 40
for it in range(MAXIT):
    Aub = coo_matrix((np.concatenate(cuts_d), (np.concatenate(cuts_r), np.concatenate(cuts_c))), shape=(nrow, nv)).tocsr()
    cobj = np.zeros(nv); cobj[LAM] = 1
    res = linprog(cobj, A_ub=Aub, b_ub=np.concatenate(rhs), A_eq=Aeq, b_eq=np.zeros(ne), bounds=bounds, method='highs-ds')
    if res.status != 0:
        print('ds status', res.status, '-> ipm', flush=True)
        res = linprog(cobj, A_ub=Aub, b_ub=np.concatenate(rhs), A_eq=Aeq, b_eq=np.zeros(ne), bounds=bounds, method='highs-ipm')
    if res.status != 0:
        print('LP status', res.status, res.message, flush=True)
        if res.x is None: break
    if res.x is None: break
    x = res.x; lam = x[LAM]
    # exact check: E_min per sample
    Av = np.zeros(NSm); Cv = np.zeros(NSm); bv = np.zeros(NSm); dA = np.zeros(NSm); dC = np.zeros(NSm); bal = np.zeros(NSm); bet = np.zeros(NSm)
    for (cu, cv) in corn:
        val, du, dv = basis(cu, cv); node = idx(I + cu, J + cv)
        Av += val * x[node]; dA += du * x[node]; Cv += val * x[nn + node]; dC += dv * x[nn + node]
        bv += val * x[2 * nn + node]; bal += du * x[2 * nn + node]; bet += dv * x[2 * nn + node]
    div = ca / sa * Av + dA + dC / sa; va = Av + bal; ve = Cv + bet / sa; vn = np.hypot(va, ve)
    inner = vn <= 2 * bv * G0
    phi = np.where(inner, -vn ** 2 / np.maximum(4 * bv, 1e-300), -G0 * vn + bv * G0 ** 2)
    tq = np.where(inner, vn / np.maximum(2 * bv, 1e-300), G0)
    E = div + phi - 2 * KT * bv + (lam - f) * wgt - EPSR * wgt
    viol = E < eps - 1e-7
    print('it', it, 'lam', lam, 'sqrt', np.sqrt(lam), 'rows', nrow, 'nviol', int(viol.sum()), 'minE', E.min(), 't=%.0f' % (time.time() - t0), flush=True)
    if viol.sum() == 0: break
    qa = np.where(vn > 0, -va / np.maximum(vn, 1e-300) * tq, 0); qe = np.where(vn > 0, -ve / np.maximum(vn, 1e-300) * tq, 0)
    add(qa, qe, viol)
    for rot in (0.15, -0.15):
        cr, sr = np.cos(rot), np.sin(rot); add(cr * qa - sr * qe, sr * qa + cr * qe, viol & (vn > 0))
np.savez(sys.argv[4], x=x, NA=NA, NE=NE, NPOLE=NPOLE, lam=lam, eps=eps)
json.dump(dict(NA=NA, NE=NE, eps=eps, EPSR=EPSR, nviol_last=int(viol.sum()), minE_last=float(E.min()), lam=lam, sqrt_lam=float(np.sqrt(lam)), iters=it + 1, rows=nrow, bpole=float(x[2 * nn]), bmax=float(x[2*nn:3*nn].max())), open(sys.argv[4].replace('.npz', '.json'), 'w'), indent=1)
