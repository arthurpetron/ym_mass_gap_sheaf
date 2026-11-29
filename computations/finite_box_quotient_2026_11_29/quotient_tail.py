"""TAIL TEST (option 3 of FINITE-BOX-QUOTIENT §8; audit FINITE-BOX-TAIL-2026-11-29.md).
Same sampler/geometry as quotient_lower.py; lower bounds evaluated at radii 2,3,4,6, plus
(U(1) only) the SIGNED plaquette angle (gauge invariant for U(1) only) and split-half
response profiles S(r) = mean_z sum_{p: |c_p - c_z| in [r,r+1)} r_p^A r_p^B (unbiased for sum r_p^2).

Original header:
MC (heuristic, +-sigma) of RIGOROUS-LOWER-BOUND FUNCTIONALS for the gauge-quotient
finite-box criterion DS-COB^int (audits/FINITE-BOX-QUOTIENT-2026-11-29.md, section 3),
non-gauge-fixed 4D lattice, SU(2) heat kernel w=779/1000 or matched U(1) q=w^3
(U(1) embedded as the (cos t, sin t, 0, 0) subgroup of unit quaternions).

Block B: ALL links (spatial + temporal) with both endpoints in the vertex box
[0,L]^3 x [0,tau-1].  Boundary eta (links outside B): id | haar | typ (halo of an
equilibrated periodic lattice of the padded size).
K^int_B(z) = W1 of the block law (boundary eta vs eta with z -> exp(eps X) z), metric
= weighted geodesic l1 on B modulo gauge transformations at box-INTERIOR vertices.
Kantorovich lower bounds, linear response d/deps at 0 (Cov(Phi, D_z)):
  GI : Phi = sum_p s_p a_p theta_p over plaquettes p inside B (closed loops: invariant under
       ALL gauge on B), theta_p = d(U_p, 1); 1-Lipschitz iff sum_{p ni l} a_p <= w_l/w_z.
  INT: GI plus b_l <n_l, u_l> for FACE links (both endpoints on the box boundary; invariant
       under interior gauge), budget shared with plaquettes.
Candidates: plaquettes / face links whose centre is within RAD (=3) of z's centre (geometric,
not noise-based).    PEN: GI plus face-link functionals with the extra boundary-vertex budget
       sum_{face l ni u} b_l <= c_u = sum_{non-box links at u} w   (dual class of the
       boundary-penalised quotient metric rho_pen, criterion DS-COB^pen; audit section 3).
Coefficients from a greedy packing on half A (signs/directions and gains
from half A), evaluated on half B, and vice versa: an unbiased estimate of a valid bound.
Y = (|dB|/|B|) * mean_z K_low(z)   (DS-COB^int needs Y <= alpha < 1).
Usage: python3 -P quotient_tail.py GROUP L tau bc nz seed [nmeas]
"""
import sys, time, resource
import numpy as np
G = sys.argv[1]; L = int(sys.argv[2]); TAU = int(sys.argv[3]); BC = sys.argv[4]
NZ = int(sys.argv[5]); SEED = int(sys.argv[6])
NMEAS = int(sys.argv[7]) if len(sys.argv) > 7 else 400
R = 1.0108
RAD = 3.0
rng = np.random.default_rng(SEED)
w = 0.779; q = w**3
if G == 'su2':
    co = [(s+1)*w**(s*(s+2)) for s in range(14)]
    def logf(x):
        U0 = np.ones_like(x); U1 = 2*x; f = co[0]*U0 + co[1]*U1
        for s in range(2, 14):
            U0, U1 = U1, 2*x*U1 - U0
            f = f + co[s]*U1
        return np.log(np.maximum(f, 1e-300))
else:
    co = [q**(n*n) for n in range(1, 9)]
    def logf(x):
        th = np.arccos(np.clip(x, -1, 1)); f = 1.0 + 0*x
        for n, c in enumerate(co, 1):
            f = f + 2*c*np.cos(n*th)
        return np.log(np.maximum(f, 1e-300))
def qmul(a, b):
    a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
    b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
    return np.stack([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2,
                     a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0], -1)
CJ = np.array([1., -1., -1., -1.])
def qdag(a): return a*CJ
def expmap(r):
    n = np.linalg.norm(r, axis=-1, keepdims=True); n = np.maximum(n, 1e-15)
    return np.concatenate([np.cos(n), np.sin(n)*r/n], -1)

NX = L + 3 + ((L + 3) % 2); NT = TAU + 2 + ((TAU + 2) % 2)
SH = (NX, NX, NX, NT)
def sh(A, mu, s): return np.roll(A, -s, axis=mu)
ix = np.indices(SH)
inbox = np.ones(SH, bool)
for a in range(3): inbox &= (ix[a] >= 1) & (ix[a] <= L+1)
inbox &= (ix[3] >= 1) & (ix[3] <= TAU)
interior = np.ones(SH, bool)
for a in range(3): interior &= (ix[a] >= 2) & (ix[a] <= L)
interior &= (ix[3] >= 2) & (ix[3] <= TAU-1)
bvert = inbox & ~interior
par = (ix.sum(0) % 2)
boxlink = [inbox & sh(inbox, mu, 1) & (ix[mu] < SH[mu]-1) for mu in range(4)]
facelink = [boxlink[mu] & bvert & sh(bvert, mu, 1) for mu in range(4)]
NV = int(sum(b.sum() for b in boxlink))
WT = R**ix[3].astype(float)

def staples(U, mu):
    out = []
    for nu in range(4):
        if nu == mu: continue
        up = qmul(qmul(sh(U[nu], mu, 1), qdag(sh(U[mu], nu, 1))), qdag(U[nu]))
        lo = qmul(qmul(qdag(sh(sh(U[nu], mu, 1), nu, -1)), qdag(sh(U[mu], nu, -1))), sh(U[nu], nu, -1))
        out += [up, lo]
    return out
def local_logw(Umu, S): return sum(logf(qmul(Umu, s)[..., 0]) for s in S)
def lognu(Y, sp):
    if G == 'su2':
        ph = np.arccos(np.clip(Y[..., 0], -1, 1)); sn = np.maximum(np.sin(ph), 1e-12)
        return -ph**2/(2*sp*sp) + 2*np.log(np.maximum(ph, 1e-12)/sn)
    th = np.arctan2(Y[..., 1], Y[..., 0]); return -th**2/(2*sp*sp)
def rand_su2(shape):
    v = rng.normal(size=shape+(4,))
    if G == 'u1': v[..., 2:] = 0
    return v/np.linalg.norm(v, axis=-1, keepdims=True)
def sweep(U, masks, sp, stats=None):
    """frame-covariant independence Metropolis-Hastings, exact for the conditional law"""
    for mu in range(4):
        for p in (0, 1):
            m = masks[mu] & (par == p)
            r = rng.normal(size=SH+(3,))*sp
            if G == 'u1': r[..., 1:] = 0
            Er = expmap(r); u = np.log(rng.random(SH))
            S = staples(U, mu)
            V = sum(qdag(x) for x in S); V = V/np.maximum(np.linalg.norm(V, axis=-1, keepdims=True), 1e-300)
            new = qmul(V, Er)
            lr = local_logw(new, S) - local_logw(U[mu], S) + lognu(qmul(qdag(V), U[mu]), sp) - lognu(Er, sp)
            acc = (u < lr) & m
            U[mu][acc] = new[acc]
            if stats is not None: stats[0] += acc.sum(); stats[1] += m.sum()

t0 = time.process_time()
U = [np.zeros(SH+(4,)) for _ in range(4)]
for mu in range(4): U[mu][..., 0] = 1
if BC in ('haar', 'typ'):
    for mu in range(4): U[mu] = rand_su2(SH)
if BC == 'typ':
    allm = [np.ones(SH, bool) for _ in range(4)]
    for _ in range(200): sweep(U, allm, 0.36)
best = None
for sp in (0.2, 0.28, 0.36, 0.45, 0.55):
    st = [0, 0]
    for _ in range(6): sweep(U, boxlink, sp, st)
    a = st[0]/max(st[1], 1)
    if best is None or a > best[0]: best = (a, sp)
ACC, SP = best
for _ in range(150): sweep(U, boxlink, SP)

# ---- plaquettes inside B: (x, mu, nu) with all four links box links
plist = []
for mu in range(4):
    for nu in range(mu+1, 4):
        m = boxlink[mu] & sh(boxlink[nu], mu, 1) & sh(boxlink[mu], nu, 1) & boxlink[nu]
        for x in zip(*np.nonzero(m)):
            plist.append((mu, nu) + tuple(int(v) for v in x))
NP = len(plist)
lid = {}
for mu in range(4):
    for x in zip(*np.nonzero(boxlink[mu])):
        lid[(mu,) + tuple(int(v) for v in x)] = len(lid)
def addv(x, mu, s=1):
    y = list(x); y[mu] += s; return tuple(y)
p_links = np.zeros((NP, 4), int)
for k, (mu, nu, *x) in enumerate(plist):
    x = tuple(x)
    p_links[k] = [lid[(mu,)+x], lid[(nu,)+addv(x, mu)], lid[(mu,)+addv(x, nu)], lid[(nu,)+x]]
budget = np.zeros(len(lid))
for (mu, *x), i in lid.items(): budget[i] = R**x[3]
flist = [(mu,)+tuple(int(v) for v in x) for mu in range(4) for x in zip(*np.nonzero(facelink[mu]))]
f_lid = np.array([lid[f] for f in flist], int)
vid = {}
for x in zip(*np.nonzero(bvert)): vid[tuple(int(v) for v in x)] = len(vid)
cvert = np.zeros(len(vid))
for mu in range(4):
    for x in zip(*np.nonzero(~boxlink[mu] & (ix[mu] < SH[mu]-1))):
        x = tuple(int(v) for v in x); y = addv(x, mu)
        for v in (x, y):
            if v in vid: cvert[vid[v]] += R**x[3]
f_v = np.array([[vid[f[1:]], vid[addv(f[1:], f[0])]] for f in flist], int).reshape(-1, 2)
pm = {}
for mu in range(4):
    for nu in range(mu+1, 4):
        pm[(mu, nu)] = [k for k, pl in enumerate(plist) if pl[0] == mu and pl[1] == nu]
SG = np.zeros(0)
def plaq_angles(U):
    global SG
    SG = np.zeros(NP)
    th = np.empty(NP)
    for (mu, nu), ks in pm.items():
        if not ks: continue
        P = qmul(qmul(qmul(U[mu], sh(U[nu], mu, 1)), qdag(sh(U[mu], nu, 1))), qdag(U[nu]))
        idx = tuple(np.array([plist[k][2+a] for k in ks]) for a in range(4))
        th[ks] = np.arccos(np.clip(P[idx][..., 0], -1, 1))
        if G == 'u1': SG[ks] = np.arctan2(P[idx][..., 1], P[idx][..., 0])
    return th
def face_vecs(U):
    return np.array([U[f[0]][f[1:]] for f in flist]).reshape(-1, 4) if flist else np.zeros((0, 4))

# ---- boundary links z: non-box links sharing a plaquette with a box link; plaquettes through z
def get(U, mu, x): return U[mu][x]
def plaqs_through(mu, x):
    """list of plaquettes (as [(link, dag)]) containing link (mu,x) and >=1 box link"""
    out = []
    for nu in range(4):
        if nu == mu: continue
        for base in (x, addv(x, nu, -1)):
            ls = [(mu, base), (nu, addv(base, mu)), (mu, addv(base, nu)), (nu, base)]
            if any(not (0 <= c < SH[a]) for (_, y) in ls for a, c in enumerate(y)): continue
            if any(boxlink[m][y] for (m, y) in ls):
                out.append(ls)
    return out
cand = []
for mu in range(4):
    for x in zip(*np.nonzero(~boxlink[mu])):
        x = tuple(int(v) for v in x)
        if plaqs_through(mu, x): cand.append((mu, x))
NDB = len(cand)
sel = [cand[i] for i in rng.choice(NDB, size=min(NZ, NDB), replace=False)]
zinfo = []
for (mu, x) in sel:
    X = rng.normal(size=3)
    if G == 'u1': X[1:] = 0
    X /= np.linalg.norm(X)
    zinfo.append((mu, x, X, plaqs_through(mu, x), R**x[3]))
def Dz(U, zi, h=1e-5):
    mu, x, X, pls, wz = zi
    tot = 0.0
    for sgn in (1, -1):
        rot = expmap(sgn*h*X)
        s = 0.0
        for ls in pls:
            P = np.array([1., 0, 0, 0])
            for k, (m, y) in enumerate(ls):
                A = U[m][y]
                if (m, y) == (mu, x): A = qmul(rot, A)
                P = qmul(P, A if k < 2 else qdag(A))
            s += logf(np.array([P[0]]))[0]
        tot += sgn*s
    return tot/(2*h)

pcen = np.array([[pl[2+a] + 0.5*((a == pl[0]) + (a == pl[1])) for a in range(4)] for pl in plist])
fcen = np.array([[f[1+a] + 0.5*(a == f[0]) for a in range(4)] for f in flist]).reshape(-1, 4)
def near(zi, RAD=3.0):
    mu, x = zi[0], zi[1]
    c = np.array([x[a] + 0.5*(a == mu) for a in range(4)])
    return (np.linalg.norm(pcen - c, axis=1) <= RAD), (np.linalg.norm(fcen - c, axis=1) <= RAD if len(flist) else np.zeros(0, bool))
TS = np.zeros((NMEAS, NP), np.float32); TH = np.empty((NMEAS, NP), np.float32); FV = np.empty((NMEAS, len(flist), 4), np.float32); DD = np.empty((NMEAS, len(zinfo)))
pl_mean = 0.0
for k in range(NMEAS):
    sweep(U, boxlink, SP); sweep(U, boxlink, SP)
    TH[k] = plaq_angles(U); FV[k] = face_vecs(U); TS[k] = SG
    DD[k] = [Dz(U, zi) for zi in zinfo]
pl_mean = float(np.mean(np.cos(TH)))

def greedy(gp, gf, pen=False):
    """maximise sum a_p gp_p + sum b_f gf_f s.t. per box link: sum_{p ni l} a_p + b_l <= budget_l;
    if pen: also per boundary vertex u: sum_{face l ni u} b_l <= c_u"""
    rem = budget.copy(); remv = cvert.copy()
    items = [(g, 'p', k) for k, g in enumerate(gp)] + [(g, 'f', k) for k, g in enumerate(gf)]
    items.sort(key=lambda t: -t[0])
    a = np.zeros(len(gp)); b = np.zeros(len(gf))
    for g, typ, k in items:
        if g <= 0: break
        if typ == 'p':
            v = rem[p_links[k]].min()
            if v > 0: a[k] = v; rem[p_links[k]] -= v
        else:
            v = rem[f_lid[k]]
            if pen: v = min(v, remv[f_v[k, 0]], remv[f_v[k, 1]])
            if v > 0:
                b[k] = v; rem[f_lid[k]] -= v
                if pen: remv[f_v[k]] -= v
    return a, b
def cov(Xm, d):  # Xm (n, ...) , d (n,)
    dc = d - d.mean(); return np.tensordot(dc, Xm - Xm.mean(0), (0, 0))/(len(d)-1)
H = NMEAS//2
RADS = (2.0, 3.0, 4.0, 6.0)
NSH = 10
res = {k: {r: [] for r in RADS} for k in ('GI', 'PEN', 'SGN')}
prof = {'th': np.zeros(NSH), 'sg': np.zeros(NSH)}
for j, zi in enumerate(zinfo):
    wz = zi[4]
    mu, x = zi[0], zi[1]
    cz = np.array([x[a] + 0.5*(a == mu) for a in range(4)])
    dz = np.linalg.norm(pcen - cz, axis=1)
    sh_ = np.minimum(dz.astype(int), NSH-1)
    halves = ((slice(0, H), slice(H, NMEAS)), (slice(H, NMEAS), slice(0, H)))
    R_ = []
    for (A, Bh) in halves:
        R_.append(dict(pA=cov(TH[A], DD[A, j]), pB=cov(TH[Bh], DD[Bh, j]),
                       fA=cov(FV[A], DD[A, j]), fB=cov(FV[Bh], DD[Bh, j]),
                       sA=cov(TS[A], DD[A, j]) if G == 'u1' else None,
                       sB=cov(TS[Bh], DD[Bh, j]) if G == 'u1' else None))
    prof['th'] += np.bincount(sh_, R_[0]['pA']*R_[0]['pB'], NSH)
    if G == 'u1': prof['sg'] += np.bincount(sh_, R_[0]['sA']*R_[0]['sB'], NSH)
    for r in RADS:
        v = {'GI': [], 'PEN': [], 'SGN': []}
        for d in R_:
            mp, mf = near(zi, r)
            gp = np.where(mp, np.abs(d['pA']), 0.0)
            a, _ = greedy(gp, np.zeros(len(flist)))
            v['GI'].append(np.sum(a*np.sign(d['pA'])*d['pB']))
            nA = np.linalg.norm(d['fA'], axis=-1)
            gf = np.where(mf, nA, 0.0)
            nvec = d['fA']/np.maximum(nA[..., None], 1e-300)
            a3, b3 = greedy(gp, gf, pen=True)
            v['PEN'].append(np.sum(a3*np.sign(d['pA'])*d['pB']) + np.sum(b3*np.sum(nvec*d['fB'], -1)))
            if G == 'u1':
                gs = np.where(mp, np.abs(d['sA']), 0.0)
                a4, _ = greedy(gs, np.zeros(len(flist)))
                v['SGN'].append(np.sum(a4*np.sign(d['sA'])*d['sB']))
            else:
                v['SGN'].append(0.0)
        for k in v: res[k][r].append(np.mean(v[k])/wz)
n = len(zinfo); fac = NDB/NV
cpu = time.process_time()-t0; rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024
print(f"RESULT {G} L={L} tau={TAU} bc={BC} |B|={NV} |dB|={NDB} nplaq={NP} nz={n} nmeas={NMEAS} acc={ACC:.2f} "
      f"plaq={pl_mean:.4f} cpu={cpu:.1f}s maxrss={rss:.0f}MiB", flush=True)
for k in ('GI', 'PEN', 'SGN'):
    if k == 'SGN' and G != 'u1': continue
    for r in RADS:
        a = np.array(res[k][r])
        print(f"  K_{k}(rad={r:.0f}) = {a.mean():.4f} +- {a.std(ddof=1)/np.sqrt(n):.4f}   Y = {fac*a.mean():.4f} +- {fac*a.std(ddof=1)/np.sqrt(n):.4f}")
print("  PROFILE_theta S(r), r=0..9: " + " ".join(f"{v/n:.3e}" for v in prof['th']))
if G == 'u1': print("  PROFILE_signed S(r), r=0..9: " + " ".join(f"{v/n:.3e}" for v in prof['sg']))
