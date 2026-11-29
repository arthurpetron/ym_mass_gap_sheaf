"""HEURISTIC Monte Carlo (NOT a certificate): relaxation rates of gauge-invariant observables
under a random-scan single-link reversible dynamics, 4D OPEN (free) boundary L^4 box: no plaquette wraps, so no Polyakov
loops / flux sectors (periodic-torus slow modes removed); matches the free-bc carrier geometry.
Purpose: falsification / U(1)-control test of head input HG (uniform gauge-invariant Glauber gap
gamma >= 0.136 => hfine_Tmin at eta = 0.958, Theorem G of BACKCHAIN-CLAY-2026-11-29).
Groups: su2 = SU(2) heat-kernel action coeff (s+1) w^{s(s+2)}, w given;
        u1  = U(1) Villain/heat-kernel f = sum q^{n^2} e^{in th}, q given.
Dynamics: each step picks one of 8 classes (direction mu, site parity) uniformly; every link of the
class is, independently with prob P, replaced by K_l(U_l, .), K_l = KH Metropolis hits
(symmetric proposal), which is mu-reversible and reads only the 18 staple links.
Q = (1/8) sum_c prod_{l in c}((1-P) I + P K_l) is self-adjoint.  Time unit: t = steps*P/8
(= mean number of K_l applications per link).
Reversibility => for any observable f, rho_f(t) <= exp(-gamma_Q t) ... and
-ln rho_f(t)/t >= gamma (spectral theorem), so each measured value is an (estimated)
UPPER bound on the gap of this dynamics.  Small = slow mode.
Usage: python3 -P glauber_relax_open.py GROUP coupling L ntherm_sweeps nunits seed
"""
import sys, time, resource
import numpy as np
G = sys.argv[1]; CPL = float(sys.argv[2]); L = int(sys.argv[3])
NTH = int(sys.argv[4]); NUN = int(sys.argv[5]); SEED = int(sys.argv[6])
P = 0.5; KH = 12; MEAS = 4   # measure every MEAS steps = 0.25 time units
rng = np.random.default_rng(SEED)
SH = (L, L, L, L)
t0 = time.process_time()
if G == 'su2':
    w = CPL; CS = [(s+1)*w**(s*(s+2)) for s in range(16)]
    def logf(a):
        U0 = np.ones_like(a); U1 = 2*a; tot = CS[0]*U0 + CS[1]*U1
        for s in range(2, 16):
            U0, U1 = U1, 2*a*U1 - U0; tot = tot + CS[s]*U1
        return np.log(tot)
    def mul(a, b):
        a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
        b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
        return np.stack([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2,
                         a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0], -1)
    CONJ = np.array([1., -1., -1., -1.])
    def dag(a): return a*CONJ
    def cl(a): return a[..., 0]          # cos theta
    def rand_near(shape, eps):
        v = rng.normal(size=shape+(3,))*eps
        n = np.linalg.norm(v, axis=-1, keepdims=True)
        return np.concatenate([np.cos(n), np.sin(n)*v/np.maximum(n, 1e-300)], -1)
    def haar(shape):
        x = rng.normal(size=shape+(4,)); return x/np.linalg.norm(x, axis=-1, keepdims=True)
    U = np.stack([haar(SH) for _ in range(4)])
else:
    q = CPL; QS = [q**(n*n) for n in range(1, 9)]
    def logf(c):
        return np.log(1.0 + sum(2*qq*np.cos((n+1)*c) for n, qq in enumerate(QS)))
    def mul(a, b): return a + b
    def dag(a): return -a
    def cl(a): return a
    def rand_near(shape, eps): return rng.uniform(-eps, eps, size=shape)
    U = rng.uniform(-np.pi, np.pi, size=(4,)+SH)
par = np.indices(SH).sum(0) % 2
IDX = np.indices(SH)
inb = [IDX[m] < L-1 for m in range(4)]
def pmask(m, n): return inb[m] & inb[n]   # plaquette (m,n) based at x exists
def sh(a, mu, d): return np.roll(a, -d, axis=mu)
def staples(mu):
    out = []
    for nu in range(4):
        if nu == mu: continue
        A = mul(mul(sh(U[nu], mu, 1), dag(sh(U[mu], nu, 1))), dag(U[nu]))
        Bm = sh(U[nu], nu, -1)
        B = mul(mul(dag(sh(Bm, mu, 1)), dag(sh(U[mu], nu, -1))), Bm)
        mA = pmask(mu, nu)                       # forward plaquette at x
        mB = np.roll(pmask(mu, nu), 1, axis=nu) & (IDX[nu] >= 1)   # plaquette at x-nu
        out += [(A, mA), (B, mB)]
    return out
eps = 0.6 if G == 'su2' else 1.0
acc_n = 0; acc_d = 0
def update(mu, parity, prob):
    global acc_n, acc_d
    St = staples(mu)
    mask = (par == parity) & (rng.random(SH) < prob) & inb[mu]
    cur = U[mu]
    S0 = sum(np.where(m, logf(cl(mul(cur, A))), 0.0) for A, m in St)
    for _ in range(KH):
        prop = mul(rand_near(SH, eps), cur)
        S1 = sum(np.where(m, logf(cl(mul(prop, A))), 0.0) for A, m in St)
        acc = mask & (np.log(rng.random(SH)) < S1 - S0)
        if G == 'su2': cur = np.where(acc[..., None], prop, cur)
        else: cur = np.where(acc, prop, cur)
        S0 = np.where(acc, S1, S0)
        acc_n += acc.sum(); acc_d += mask.sum()
    U[mu] = cur
# observables
planes = [(m, n) for m in range(4) for n in range(m+1, 4)]
kx = 2*np.pi/L
phase = [np.cos(np.pi*(np.indices(SH)[ax]+0.5)/(L-1)) + 1j*np.sin(np.pi*(np.indices(SH)[ax]+0.5)/(L-1)) for ax in range(4)]
def observe():
    rows = []
    for (m, n) in planes:
        p = mul(mul(U[m], sh(U[n], m, 1)), mul(dag(sh(U[m], n, 1)), dag(U[n])))
        c = cl(p)
        fields = [c]
        if G == 'su2': fields.append(4*c*c - 1)        # spin-1 character
        else: fields.append(np.sin(p))                 # signed flux (photon)
        pm = pmask(m, n)
        for f in fields:
            vals = [f[pm].mean()]
            for ax in range(4):
                z = (f*phase[ax])[pm].mean(); vals += [z.real, z.imag]
            rows.append(vals)
    return np.array(rows)   # 6 planes x 2 fields x (1 + 8)
# thermalise: full sweeps
for sw in range(NTH):
    for mu in range(4):
        for parity in (0, 1): update(mu, parity, 1.0)
    if sw < NTH//2 and sw % 10 == 9:
        r = acc_n/max(acc_d, 1); eps *= (1.15 if r > 0.55 else 0.87 if r < 0.45 else 1.0)
        acc_n = acc_d = 0
acc_n = acc_d = 0
nsteps = int(NUN*8/P)
obs = []
for st in range(nsteps):
    c = rng.integers(8); update(c//2, c % 2, P)
    if st % MEAS == 0: obs.append(observe())
obs = np.array(obs).reshape(-1, 6, 2, 9)   # T x 6 x 2 x 9
dt = MEAS*P/8
T = obs.shape[0]
# group observables: field f in {0,1}; mode 0 = zero momentum; modes 1..8 = lowest momentum
taus = [0.25, 0.5, 1, 2, 3, 4, 6, 8, 12, 16]
lags = [int(round(t/dt)) for t in taus]
def rho_group(series):  # series: T x k (equivalent channels), returns rho(lag) and bin errors
    x = series - series.mean(0)
    v = (x*x).mean()
    out = []
    nb = 10; bl = T//nb
    for lag in lags:
        r = (x[:-lag]*x[lag:]).mean()/v
        rb = []
        for b in range(nb):
            xb = x[b*bl:(b+1)*bl]
            rb.append((xb[:-lag]*xb[lag:]).mean()/v)
        out.append((r, np.std(rb)/np.sqrt(nb)))
    return out
print(f"# {G} coupling={CPL} L={L} therm={NTH} units={NUN} seed={SEED} P={P} KH={KH} eps={eps:.3f} acc={acc_n/max(acc_d,1):.3f} samples={T}")
names = ['fund', 'spin1' if G == 'su2' else 'sinflux']
for fi in range(2):
    for mk, sel in [('k0', [0]), ('kmin', list(range(1, 9)))]:
        ser = obs[:, :, fi, sel].reshape(T, -1)
        res = rho_group(ser)
        txt = ' '.join(f"t={t}:rho={r:.4f}+-{e:.4f},g<={(-np.log(r)/t if r > 0 else float('nan')):.3f}" for t, (r, e) in zip(taus, res))
        print(f"{names[fi]:7s} {mk:5s} {txt}")
ru = resource.getrusage(resource.RUSAGE_SELF)
print(f"# cpu {time.process_time()-t0:.1f}s maxrss {ru.ru_maxrss/1024:.1f} MiB")
