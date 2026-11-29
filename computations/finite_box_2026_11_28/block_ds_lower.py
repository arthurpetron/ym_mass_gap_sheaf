"""MC estimate (heuristic, +-sigma) of a RIGOROUS LOWER-BOUND FUNCTIONAL for the
DS-COB block sum  Y(V) = (1/|V|) sum_{z in dV} K_V(z)  in TEMPORAL GAUGE
(the repo's carrier), SU(2) heat kernel w=779/1000 or matched U(1) q=w^3.

Block V: spatial links of the closed box [0,L]^3 at times 0..tau-1 (L=0: one spatial link per time).
Boundary eta == identity (all links outside V frozen to 1; temporal links = 1).
For each outside link z sharing a plaquette with V and rotation generator a:
  K_V(z) >= sum_{l in V} (w_l/w_z) * | d/de E[<n_l, u_l>] |_{e=0},  z -> exp(e*e_a) z,
because Phi = sum_l (w_l/w_z) <n_l,u_l> is 1-Lipschitz for the weighted product
metric and W1 >= |E Phi - E' Phi| (Kantorovich).  The derivative is the
covariance r_l = Cov(u_l, D_z), D_z = sum_{p ni z} (f'/f)(x_p) * dx_p/de.
The l-sum of |r_l| is estimated without noise bias by a split-half projection
(n_l fixed from half A, value from half B), which is itself a valid lower
bound functional for each fixed n_l.  Weights w_l/w_z = R^{t_l - t_z}.
Usage: python3 -P block_ds_lower.py GROUP L tau R nsweep seed
"""
import sys, time, resource
import numpy as np
G = sys.argv[1]; L = int(sys.argv[2]); TAU = int(sys.argv[3]); R = float(sys.argv[4])
NSW = int(sys.argv[5]); SEED = int(sys.argv[6])
rng = np.random.default_rng(SEED)
w = 0.779; q = w**3

# f as polynomial in x = Re(plaquette)  (Chebyshev U for SU(2), T for U(1))
if G == 'su2':
    co = [(s+1)*w**(s*(s+2)) for s in range(14)]
    def fval(x):
        U0 = np.ones_like(x); U1 = 2*x; f = co[0]*U0 + co[1]*U1
        dU0 = np.zeros_like(x); dU1 = 2*np.ones_like(x); df = co[1]*dU1
        for s in range(2, 14):
            U0, U1 = U1, 2*x*U1 - U0
            dU0, dU1 = dU1, 2*U0 + 2*x*dU1 - dU0   # careful: uses new U0 = old U1
            f = f + co[s]*U1; df = df + co[s]*dU1
        return f, df
    NA = 3
else:
    co = [q**(n*n) for n in range(1, 9)]
    def fval(x):
        th = np.arccos(np.clip(x, -1, 1)); f = 1.0 + 0*x; df = 0*x
        st = np.sin(th); st = np.where(np.abs(st) < 1e-12, 1e-12, st)
        for n, c in enumerate(co, 1):
            f = f + 2*c*np.cos(n*th); df = df + 2*c*n*np.sin(n*th)/st   # d/dx cos(n th) = n sin(n th)/sin th
        return f, df
    NA = 1

def qmul(a, b):
    a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
    b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
    return np.stack([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2,
                     a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0], -1)
def qdag(a): return a*np.array([1., -1., -1., -1.])

# ---- geometry (explicit lists) ---------------------------------------------
links = {}; linfo = []
def lid(mu, x, t):
    k = (mu, x, t)
    if k not in links:
        links[k] = len(linfo); linfo.append(k)
    return links[k]
def inbox(x): return all(0 <= c <= L for c in x)
def add(x, mu, d=1): y = list(x); y[mu] += d; return tuple(y)
block = []
for t in range(TAU):
    if L == 0:                      # single spatial link (direction 0 at the origin) per time
        block.append(lid(0, (0, 0, 0), t)); continue
    for x in np.ndindex(L+1, L+1, L+1):
        for mu in range(3):
            if inbox(add(x, mu)):
                block.append(lid(mu, x, t))
bset = set(block)
plaqs = []   # list of [(link, dagger)...] around the plaquette
seen = set()
for b in list(block):
    mu, x, t = linfo[b]
    for nu in range(3):
        if nu == mu: continue
        for base in (x, add(x, nu, -1)):
            key = ('s', min(mu, nu), max(mu, nu), base, t)
            if key in seen: continue
            seen.add(key)
            a, c = min(mu, nu), max(mu, nu)
            plaqs.append([(lid(a, base, t), 0), (lid(c, add(base, a), t), 0),
                          (lid(a, add(base, c), t), 1), (lid(c, base, t), 1)])
    for tt in (t-1, t):          # kinetic plaquette between tt and tt+1 (temporal links = 1)
        key = ('k', mu, x, tt)
        if key in seen: continue
        seen.add(key)
        plaqs.append([(lid(mu, x, tt), 0), (lid(mu, x, tt+1), 1)])
NL = len(linfo)
# forward-ordered staples for each (link, plaquette) with the link un-daggered first
def staples_of(l):
    out = []
    for p in plaqs:
        idx = [i for i, (k, d) in enumerate(p) if k == l]
        if not idx: continue
        i = idx[0]; k, d = p[i]
        seq = p[i+1:] + p[:i]
        if d == 0:
            out.append([(kk, dd) for kk, dd in seq])
        else:   # reverse orientation so that l is forward
            out.append([(kk, 1-dd) for kk, dd in reversed(seq)])
    return out
ST = {l: staples_of(l) for l in range(NL)}
zs = [l for l in range(NL) if l not in bset and ST[l]]
# colouring of block links (no two in a common plaquette)
nbr = {b: set() for b in block}
for p in plaqs:
    ks = [k for k, _ in p if k in bset]
    for a_ in ks:
        for b_ in ks:
            if a_ != b_: nbr[a_].add(b_)
colour = {}
for b in block:
    used = {colour[n] for n in nbr[b] if n in colour}
    c = 0
    while c in used: c += 1
    colour[b] = c
classes = [[b for b in block if colour[b] == c] for c in range(max(colour.values())+1)]
MAXP = max(len(ST[l]) for l in range(NL))
def pack(ls):
    """index arrays (n, MAXP, 3) of staple links / dagger flags, mask (n, MAXP), lengths"""
    n = len(ls); I = np.zeros((n, MAXP, 3), int); D = np.zeros((n, MAXP, 3), int)
    M = np.zeros((n, MAXP), bool); LEN = np.ones((n, MAXP), int)
    for i, l in enumerate(ls):
        for j, s in enumerate(ST[l]):
            M[i, j] = True; LEN[i, j] = len(s)
            for k, (kk, dd) in enumerate(s):
                I[i, j, k] = kk; D[i, j, k] = dd
    return I, D, M, LEN
PK = [pack(c) for c in classes]; PZ = pack(zs)

U = np.zeros((NL, 4)); U[:, 0] = 1.0
def staple_prod(I, D, LEN):
    S = np.zeros(I.shape[:2]+(4,)); S[..., 0] = 1.0
    for k in range(3):
        V = U[I[..., k]]; V = np.where(D[..., k, None] == 1, qdag(V), V)
        V = np.where((k < LEN)[..., None], V, np.array([1., 0, 0, 0]))
        S = qmul(S, V)
    return S
def near(n, eps):
    if G == 'su2':
        v = rng.normal(size=(n, 3))*eps; nn = np.linalg.norm(v, axis=1, keepdims=True)
        return np.concatenate([np.cos(nn), np.sin(nn)*v/np.maximum(nn, 1e-300)], 1)
    a = rng.uniform(-eps, eps, n); return np.stack([np.cos(a), np.sin(a), 0*a, 0*a], 1)
def sweep(eps):
    acc = 0; tot = 0
    for cl, (I, D, M, LEN) in zip(classes, PK):
        cl = np.array(cl); S = staple_prod(I, D, LEN)
        for _ in range(2):
            old = U[cl]; new = qmul(near(len(cl), eps), old)
            fo, _ = fval(qmul(old[:, None, :], S)[..., 0])
            fn, _ = fval(qmul(new[:, None, :], S)[..., 0])
            dS = np.where(M, np.log(fn) - np.log(fo), 0).sum(1)
            ok = np.log(rng.uniform(size=len(cl))) < dS
            U[cl[ok]] = new[ok]; acc += ok.sum(); tot += len(cl)
    return acc/tot

I_z, D_z, M_z, LEN_z = PZ
tl = np.array([linfo[b][2] for b in block]); tz = np.array([linfo[z][2] for z in zs])
WGT = R**(tl[:, None] - tz[None, :])        # w_l / w_z
nb = len(block); nz = len(zs)
def measure():
    u = U[block][:, 1:1+NA]                      # (nb, NA)
    S = staple_prod(I_z, D_z, LEN_z)             # (nz, MAXP, 4)
    v = qmul(U[zs][:, None, :], S)               # plaquette with z first
    f, df = fval(v[..., 0])
    # d/de Re(exp(e e_a) v) = -v_a
    Dz = -np.where(M_z[..., None], (df/f)[..., None]*v[..., 1:1+NA], 0).sum(1)   # (nz, NA)
    return u, Dz

t0 = time.process_time()
eps = 0.5 if G == 'su2' else 1.0
for i in range(300):
    a = sweep(eps); eps = min(eps*(1+0.5*(a-0.5)), 3.0)
acc = [dict(su=np.zeros((nb, NA)), sd=np.zeros((nz, NA)), sud=np.zeros((nb, NA, nz, NA)), sx=np.zeros(nb), n=0) for _ in range(2)]
for i in range(NSW):
    sweep(eps)
    u, Dz = measure(); A = acc[i % 2]
    A['su'] += u; A['sd'] += Dz; A['sud'] += np.einsum('lb,za->lbza', u, Dz)
    A['sx'] += U[block][:, 0]; A['n'] += 1
def cov(A):
    n = A['n']; return A['sud']/n - np.einsum('lb,za->lbza', A['su']/n, A['sd']/n)
CA, CB = cov(acc[0]), cov(acc[1]); Cf = 0.5*(CA+CB)
m = (acc[0]['sx']+acc[1]['sx'])/NSW
# split-half projected lower bound: n_l from A, value from B (and vice versa), averaged
def proj(CX, CY):
    # for each z, a: sum_l w * <unit(CX[l,:,z,a]), CY[l,:,z,a]>
    nX = np.linalg.norm(CX, axis=1, keepdims=True)
    return np.einsum('lbza,lbza,lz->za', CX/np.maximum(nX, 1e-300), CY, WGT)
P = 0.5*(proj(CA, CB) + proj(CB, CA))           # (nz, NA)
Kz = P.max(1)
naive = np.einsum('lza,lz->za', np.linalg.norm(Cf, axis=1), WGT).max(1)
Y_low = Kz.sum()/nb; Y_naive = naive.sum()/nb
R2 = 5**0.25                                     # eta = 1/5 rate, for comparison
WGT = R2**(tl[:, None] - tz[None, :])
Y_low_R2 = (0.5*(proj(CA, CB) + proj(CB, CA))).max(1).sum()/nb
# gauge sum-rule check: sum over the rotation a of all z at a vertex reproduces m_l
print(f"{G} L={L} tau={TAU} R={R} |V|={nb} |dV|={nz} sweeps={NSW} eps={eps:.3f}")
print(f"  mean block-link magnetisation m = {m.mean():.4f}  (min {m.min():.4f}, max {m.max():.4f})")
print(f"  Y_low (split-half, unbiased lower-bound functional) = {Y_low:.4f}")
print(f"  Y_naive (sum |cov|, noise-biased upward)            = {Y_naive:.4f}")
print(f"  Y_low with R = 5^(1/4) (eta = 1/5)                    = {Y_low_R2:.4f}")
print(f"  DS-COB needs Y <= alpha < 1.  Y_low > 1  =>  criterion FAILS for this block (heuristic MC)")
print(f"  cpu={time.process_time()-t0:.1f}s maxrss={resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024:.0f}MiB")
