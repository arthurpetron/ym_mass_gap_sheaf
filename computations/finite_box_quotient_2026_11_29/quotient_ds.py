"""Coupled-chain MC (heuristic, +-sigma) of the block influence sum for the GAUGE-QUOTIENT
finite-box criterion DS-COB^ (audits/FINITE-BOX-QUOTIENT-2026-11-29.md), non-gauge-fixed
4D Wilson measure, SU(2) heat kernel w=779/1000 or matched U(1) q=w^3 (embedded as the
(cos t, sin t, 0, 0) subgroup of unit quaternions).

Block B: ALL links (spatial and temporal) with both endpoints in the vertex box
[0,L]^3 x [0,tau-1].  Boundary eta: links outside B, frozen; bc = id | haar | typ
(typ = halo of an equilibrated periodic lattice of the padded size).
For a boundary link z (sharing a plaquette with B), rotated by exp(eps X):
  D(z) = E_coupling[ rho_hat(sigma, sigma') ],   rho_hat = min over gauge g at box vertices of
         sum_{links touching box} w_l d(sigma_l, (g sigma')_l),   d = geodesic angle,
  coupling = synchronous Metropolis (same proposals, same uniforms).
Any coupling and any g give an UPPER estimate of the quotient W1 (for that eta, z, X), so
  E_hat(z) = (D(z) - w_z eps)/(w_z eps)   is an upper estimate of the per-z excess, and
  E_link(z) = E[sum_{l in B} w_l d(sigma_l,sigma'_l)]/(w_z eps)  the same for the link metric.
Reported: Y = (1/|B|) * |dB| * mean_z E(z)   (DS-COB^ needs Y <= alpha < 1).
It is a TYPICAL-boundary estimate (not the sup over eta); see audit for what it does/doesn't show.
Usage: python3 -P quotient_ds.py GROUP L tau bc nz seed [eps] [nburn] [nmeas]
"""
import sys, time, resource
import numpy as np
G = sys.argv[1]; L = int(sys.argv[2]); TAU = int(sys.argv[3]); BC = sys.argv[4]
NZ = int(sys.argv[5]); SEED = int(sys.argv[6])
EPS = float(sys.argv[7]) if len(sys.argv) > 7 else 0.2
NB = int(sys.argv[8]) if len(sys.argv) > 8 else 60
NM = int(sys.argv[9]) if len(sys.argv) > 9 else 120
R = 1.0108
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
def redot(a, b): return np.sum(a*b, -1)         # = Re(a^dag b)
def dist(a, b): return np.arccos(np.clip(redot(a, b), -1, 1))

NX = L + 3 + ((L + 3) % 2); NT = TAU + 2 + ((TAU + 2) % 2)
SH = (NX, NX, NX, NT)
def sh(A, mu, s): return np.roll(A, -s, axis=mu)   # A(x + s*mu)
ix = np.indices(SH)
inbox = np.ones(SH, bool)
for a in range(3): inbox &= (ix[a] >= 1) & (ix[a] <= L+1)
inbox &= (ix[3] >= 1) & (ix[3] <= TAU)
par = (ix.sum(0) % 2)
tcoord = ix[3].astype(float)
boxlink = [inbox & sh(inbox, mu, 1) for mu in range(4)]
for mu in range(4):  # forbid wrap-around
    boxlink[mu] &= (ix[mu] < SH[mu]-1)
NV = int(sum(b.sum() for b in boxlink))
wl = [R**tcoord for mu in range(4)]           # temporal link weight at its start time

def rand_su2(shape):
    v = rng.normal(size=shape+(4,))
    if G == 'u1': v[..., 2:] = 0
    return v/np.linalg.norm(v, axis=-1, keepdims=True)
def expmap(r):   # r: (...,3)
    n = np.linalg.norm(r, axis=-1, keepdims=True); n = np.maximum(n, 1e-15)
    return np.concatenate([np.cos(n), np.sin(n)*r/n], -1)

def staples(U, mu):
    out = []
    for nu in range(4):
        if nu == mu: continue
        up = qmul(qmul(sh(U[nu], mu, 1), qdag(sh(U[mu], nu, 1))), qdag(U[nu]))
        xm = sh(U[nu], nu, -1)                              # U_nu(x-nu)
        lo = qmul(qmul(qdag(sh(sh(U[nu], mu, 1), nu, -1)), qdag(sh(U[mu], nu, -1))), xm)
        out += [up, lo]
    return out
def local_logw(Umu, S):
    return sum(logf(np.sum(qmul(Umu, s)*np.array([1., 0, 0, 0]), -1)) for s in S)

def lognu(Y, sp):
    if G == 'su2':
        ph = np.arccos(np.clip(Y[..., 0], -1, 1))
        sn = np.maximum(np.sin(ph), 1e-12)
        return -ph**2/(2*sp*sp) + 2*np.log(np.maximum(ph, 1e-12)/sn)
    th = np.arctan2(Y[..., 1], Y[..., 0])
    return -th**2/(2*sp*sp)

def sweep(chains, masks, sp, stats=None):
    """Frame-covariant independence Metropolis-Hastings (exact for the conditional law):
    proposal U* = V exp(r), V = normalise(sum_k S_k^dag), r ~ N(0, sp^2 I).  Chains share r and u
    (synchronous coupling)."""
    for mu in range(4):
        for p in (0, 1):
            m = masks[mu] & (par == p)
            r = rng.normal(size=SH+(3,))*sp
            if G == 'u1': r[..., 1:] = 0
            Er = expmap(r); u = np.log(rng.random(SH)); lnr = lognu(Er, sp)
            for U in chains:
                S = staples(U, mu)
                V = sum(qdag(x) for x in S)
                V = V/np.maximum(np.linalg.norm(V, axis=-1, keepdims=True), 1e-300)
                new = qmul(V, Er)
                old_rel = qmul(qdag(V), U[mu])
                lr = local_logw(new, S) - local_logw(U[mu], S) + lognu(old_rel, sp) - lnr
                acc = (u < lr) & m
                U[mu][acc] = new[acc]
                if stats is not None: stats[0] += acc.sum(); stats[1] += m.sum()

def init_bc():
    U = [np.zeros(SH+(4,)) for _ in range(4)]
    for mu in range(4): U[mu][..., 0] = 1
    if BC == 'haar':
        for mu in range(4): U[mu] = rand_su2(SH)
    elif BC == 'typ':
        allm = [np.ones(SH, bool) for _ in range(4)]
        for mu in range(4): U[mu] = rand_su2(SH)
        for _ in range(150): sweep([U], allm, 0.4)
    return U

def all_touching_cost(A, B, g):
    """sum over all links with >=1 box endpoint of w_l d(A_l, g_x B_l g_y^dag); g=1 off box."""
    tot = 0.0
    for mu in range(4):
        touch = inbox | sh(inbox, mu, 1)
        touch &= (ix[mu] < SH[mu]-1)
        gB = qmul(qmul(g, B[mu]), qdag(sh(g, mu, 1)))
        tot += np.sum((wl[mu]*dist(A[mu], gB))[touch])
    return tot

def gauge_min(A, B, g, rounds=3, sweeps=5):
    for _ in range(rounds):
        # IRLS weights from current g
        c = []
        for mu in range(4):
            gB = qmul(qmul(g, B[mu]), qdag(sh(g, mu, 1)))
            c.append(wl[mu]/np.maximum(dist(A[mu], gB), 1e-4))
        for _s in range(sweeps):
            for p in (0, 1):
                V = np.zeros(SH+(4,))
                for mu in range(4):
                    h = sh(g, mu, 1)   # out link x->x+mu: c * (A h B^dag)
                    V += c[mu][..., None]*qmul(qmul(A[mu], h), qdag(B[mu]))
                    # in link x-mu -> x: c * (A^dag h B) at x-mu, h = g(x-mu)
                    Am = sh(A[mu], mu, -1); Bm = sh(B[mu], mu, -1); hm = sh(g, mu, -1)
                    V += sh(c[mu], mu, -1)[..., None]*qmul(qmul(qdag(Am), hm), Bm)
                nrm = np.linalg.norm(V, axis=-1, keepdims=True)
                newg = V/np.maximum(nrm, 1e-300)
                m = inbox & (par == p)
                g[m] = newg[m]
    return g

t0 = time.process_time()
U = init_bc()
# choose proposal width by acceptance scan, then equilibrate
best = None
for sp in (0.2, 0.28, 0.36, 0.45, 0.55):
    st = [0, 0]
    for _ in range(8): sweep([U], boxlink, sp, st)
    a = st[0]/max(st[1], 1)
    if best is None or a > best[0]: best = (a, sp)
ACC, delta = best
for _ in range(100): sweep([U], boxlink, delta)
plaq = np.mean([np.mean(np.sum(qmul(U[0], s)*np.array([1., 0, 0, 0]), -1)[boxlink[0]]) for s in staples(U, 0)])
# candidate boundary links z: non-box links sharing a plaquette with a box link
cand = []
for mu in range(4):
    nb = ~boxlink[mu] & (ix[mu] < SH[mu]-1)
    near = np.zeros(SH, bool)
    for nu in range(4):
        if nu == mu: continue
        for s in (1, -1):
            # plaquette (x;mu,nu) or (x-nu;mu,nu): links mu@x+s nu, nu@x, nu@x+mu (s=1); nu@x-nu, nu@x-nu+mu (s=-1)
            if s == 1:
                near |= sh(boxlink[mu], nu, 1) | boxlink[nu] | sh(boxlink[nu], mu, 1)
            else:
                near |= sh(boxlink[mu], nu, -1) | sh(boxlink[nu], nu, -1) | sh(sh(boxlink[nu], mu, 1), nu, -1)
    for x in zip(*np.nonzero(nb & near)):
        if all(0 < x[a] < SH[a]-1 for a in range(4)) or True:
            cand.append((mu,) + tuple(int(v) for v in x))
NDB = len(cand)
sel = [cand[i] for i in rng.choice(NDB, size=min(NZ, NDB), replace=False)]
def total_all(A, B):
    return sum(np.sum((wl[m]*dist(A[m], B[m]))[ix[m] < SH[m]-1]) for m in range(4))
def align(A, B, g):
    g[...] = 0; g[..., 0] = 1
    g = gauge_min(A, B, g)
    for m in range(4):
        B[m] = qmul(qmul(g, B[m]), qdag(sh(g, m, 1)))
Eq, El = [], []
for (mu, *x) in sel:
    x = tuple(x)
    for _ in range(10): sweep([U], boxlink, delta)
    X = rng.normal(size=3)
    if G == 'u1': X[1:] = 0
    X /= np.linalg.norm(X)
    wz = wl[mu][x]
    res = {}
    for mode in ('link', 'quot'):
        st = rng.bit_generator.state
        A = [u.copy() for u in U]; B = [u.copy() for u in U]
        B[mu][x] = qmul(expmap(EPS*X), B[mu][x])
        g = np.zeros(SH+(4,)); g[..., 0] = 1
        vals = []
        for k in range(NB + NM):
            sweep([A, B], boxlink, delta)
            if mode == 'quot' and k % 2 == 1: align(A, B, g)
            if k >= NB and k % 4 == 3:
                if mode == 'link':
                    vals.append(sum(np.sum((wl[m]*dist(A[m], B[m]))[boxlink[m]]) for m in range(4))/(wz*EPS))
                else:
                    vals.append((total_all(A, B) - wz*EPS)/(wz*EPS))
        res[mode] = np.mean(vals)
        if mode == 'link': rng.bit_generator.state = st   # same randomness for both modes
    Eq.append(res['quot']); El.append(res['link'])
    print(f"  z=({mu},{x}) E_quot={Eq[-1]:.4f} E_link={El[-1]:.4f}", flush=True)
Eq = np.array(Eq); El = np.array(El); n = len(Eq)
fac = NDB/NV
Yq, sq = fac*Eq.mean(), fac*Eq.std(ddof=1)/np.sqrt(n)
Yl, sl = fac*El.mean(), fac*El.std(ddof=1)/np.sqrt(n)
cpu = time.process_time()-t0; rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024
print(f"RESULT {G} L={L} tau={TAU} bc={BC} |B|={NV} |dB|={NDB} nz={n} eps={EPS} sp={delta:.2f} acc={ACC:.2f} plaq={plaq:.4f} "
      f"Y_quot={Yq:.3f}+-{sq:.3f} Y_link={Yl:.3f}+-{sl:.3f} cpu={cpu:.1f}s maxrss={rss:.0f}MiB", flush=True)
