"""HEURISTIC Monte Carlo (NOT a certificate), route G decisive test (W1 of BACKCHAIN-CLAY-2026-11-29).
Relaxation of gauge-invariant observables under a random-scan single-link reversible dynamics with a
HEAT-BATH-LIKE kernel, 4D OPEN (free) boundary box of L^4 sites (links with both ends in the box).
Kernel K_l = KH independence Metropolis-Hastings steps whose proposal is the exact heat bath of a
Wilson-type surrogate exp(b_eff * sum_p Re tr(U S_p)/2) (SU(2): Creutz sampler; U(1): von Mises);
the MH correction makes K_l exactly reversible for the true heat-kernel / Villain action (tabulated
log f, linear interpolation on 16385 points).  K_l reads only the 18 staple links and is gauge-covariant.
Dynamics: each step picks one of 8 classes (direction, site parity); every link of the class is updated
independently with prob P = 1/2.  Time t = steps*P/8 = mean K_l applications per link.
Observables per plane (6) and channel (k0; lowest DCT mode cos(pi(x_a+1/2)/(L-1)) along each axis a):
  su2: plaquette characters chi_{1/2}/2, chi_1, chi_{3/2}, and the two 1x2 rectangles (fund/2);
  u1 : cos th_p, sin th_p, cos 2th_p, cos and sin of the 1x2 rectangle angle.
Series saved (float32 npz) OUTSIDE the repo: /workspace/backchain_data/.  Analysis: hb_analyze.py.
Usage: python3 -P glauber_hb_open.py GROUP coupling L therm_units units seed
"""
import sys, time, resource
import numpy as np
G = sys.argv[1]; CPL = float(sys.argv[2]); L = int(sys.argv[3])
NTH = int(sys.argv[4]); NUN = int(sys.argv[5]); SEED = int(sys.argv[6])
P = 0.5; KH = 2; MEAS = 8          # measure every 8 steps = 0.5 time units
rng = np.random.default_rng(SEED)
SH = (L, L, L, L)
t0 = time.process_time()
if G == 'su2':
    w = CPL; CS = [(s+1)*w**(s*(s+2)) for s in range(24)]
    XG = np.linspace(-1, 1, 16385)
    U0 = np.ones_like(XG); U1 = 2*XG; tot = CS[0]*U0 + CS[1]*U1
    for s in range(2, 24):
        U0, U1 = U1, 2*XG*U1 - U0; tot = tot + CS[s]*U1
    LF = np.log(tot)
    def logf(x): return np.interp(x, XG, LF)
    BEFF = (LF[-1] - np.interp(0.4, XG, LF))/0.6
    def mul(a, b):
        a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
        b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
        return np.stack([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2,
                         a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0], -1)
    CONJ = np.array([1., -1., -1., -1.])
    def dag(a): return a*CONJ
    def cl(a): return a[..., 0]
    def haar(shape):
        x = rng.normal(size=shape+(4,)); return x/np.linalg.norm(x, axis=-1, keepdims=True)
    def propose(Vc):            # sample U ~ exp(BEFF * U.Vc) dHaar  (U.Vc = sum_p Re tr(U S_p)/2)
        k = np.linalg.norm(Vc, axis=-1); n = Vc/np.maximum(k, 1e-300)[:, None]
        a = BEFF*k; m = a.shape[0]; w0 = np.empty(m); todo = np.arange(m)
        while todo.size:
            aa = np.maximum(a[todo], 1e-9); u = rng.random(todo.size)
            x = 1 + np.log1p(-u*(-np.expm1(-2*aa)))/aa
            ok = rng.random(todo.size)**2 < 1 - x*x
            w0[todo[ok]] = x[ok]; todo = todo[~ok]
        v = rng.normal(size=(m, 3)); v /= np.linalg.norm(v, axis=-1, keepdims=True)
        W = np.concatenate([w0[:, None], np.sqrt(np.maximum(1-w0*w0, 0))[:, None]*v], -1)
        return mul(W, n)
    U = np.stack([haar(SH) for _ in range(4)])
else:
    q = CPL; QS = [q**(n*n) for n in range(1, 12)]
    TG = np.linspace(-np.pi, np.pi, 16385)
    LF = np.log(1.0 + sum(2*qq*np.cos((n+1)*TG) for n, qq in enumerate(QS)))
    def logf(c): return np.interp(np.mod(c + np.pi, 2*np.pi) - np.pi, TG, LF)
    BEFF = (LF[8192] - np.interp(np.arccos(0.4), TG, LF))/0.6
    def mul(a, b): return a + b
    def dag(a): return -a
    def cl(a): return a
    def propose(Z):             # Z = sum_p e^{i phi_p}; density exp(BEFF*Re(e^{i th} Z))
        return rng.vonmises(-np.angle(Z), np.maximum(BEFF*np.abs(Z), 1e-12))
    U = rng.uniform(-np.pi, np.pi, size=(4,)+SH)
par = np.indices(SH).sum(0) % 2
IDX = np.indices(SH)
inb = [IDX[m] < L-1 for m in range(4)]
def pmask(m, n): return inb[m] & inb[n]
def sh(a, mu, d): return np.roll(a, -d, axis=mu)
CLS = []
for mu in range(4):
    for p_ in (0, 1):
        CLS.append((mu, np.nonzero(((par == p_) & inb[mu]).ravel())[0]))
def staples(mu):
    out = []
    for nu in range(4):
        if nu == mu: continue
        A = mul(mul(sh(U[nu], mu, 1), dag(sh(U[mu], nu, 1))), dag(U[nu]))
        Bm = sh(U[nu], nu, -1)
        B = mul(mul(dag(sh(Bm, mu, 1)), dag(sh(U[mu], nu, -1))), Bm)
        mA = pmask(mu, nu); mB = np.roll(pmask(mu, nu), 1, axis=nu) & (IDX[nu] >= 1)
        out += [(A, mA), (B, mB)]
    return out
acc_n = 0; acc_d = 0
def update(c, prob):
    global acc_n, acc_d
    mu, sites = CLS[c]
    sel = sites[rng.random(sites.size) < prob]
    if sel.size == 0: return
    St = staples(mu)
    if G == 'su2':
        Ss = [(A.reshape(-1, 4)[sel], m.ravel()[sel]) for A, m in St]
        cur = U[mu].reshape(-1, 4)[sel]
        Vc = sum(np.where(m[:, None], dag(A), 0.0) for A, m in Ss)   # x_p = U.conj(A)
        def act(X): return sum(np.where(m, logf(cl(mul(X, A))) - BEFF*cl(mul(X, A)), 0.0) for A, m in Ss)
    else:
        Ss = [(A.ravel()[sel], m.ravel()[sel]) for A, m in St]
        cur = U[mu].ravel()[sel]
        Vc = sum(np.where(m, np.exp(1j*A), 0.0) for A, m in Ss)
        def act(X): return sum(np.where(m, logf(X + A) - BEFF*np.cos(X + A), 0.0) for A, m in Ss)
    R0 = act(cur)
    for _ in range(KH):
        prop = propose(Vc); R1 = act(prop)
        acc = np.log(rng.random(sel.size)) < R1 - R0
        cur = np.where(acc[:, None], prop, cur) if G == 'su2' else np.where(acc, prop, cur)
        R0 = np.where(acc, R1, R0); acc_n += acc.sum(); acc_d += acc.size
    if G == 'su2': U[mu].reshape(-1, 4)[sel] = cur
    else: U[mu].ravel()[sel] = cur
planes = [(m, n) for m in range(4) for n in range(m+1, 4)]
modes = [None] + [np.cos(np.pi*(IDX[a]+0.5)/(L-1)) for a in range(4)]
def observe():
    rows = []
    for (m, n) in planes:
        p = mul(mul(U[m], sh(U[n], m, 1)), mul(dag(sh(U[m], n, 1)), dag(U[n])))
        um2 = mul(U[m], sh(U[m], m, 1))                      # rectangle 2 along m
        r1 = mul(mul(um2, sh(U[n], m, 2)), mul(dag(sh(um2, n, 1)), dag(U[n])))
        un2 = mul(U[n], sh(U[n], n, 1))                      # rectangle 2 along n
        r2 = mul(mul(U[m], sh(un2, m, 1)), mul(dag(sh(U[m], n, 2)), dag(un2)))
        pm = pmask(m, n); rm1 = pm & (IDX[m] < L-2); rm2 = pm & (IDX[n] < L-2)
        x = cl(p)
        if G == 'su2':
            fl = [(x, pm), (4*x*x - 1, pm), (8*x**3 - 4*x, pm), (cl(r1), rm1), (cl(r2), rm2)]
        else:
            fl = [(np.cos(x), pm), (np.sin(x), pm), (np.cos(2*x), pm), (np.cos(r1), rm1), (np.sin(r1), rm1)]
        for f, msk in fl:
            rows.append([f[msk].mean()] + [(f*md)[msk].mean() for md in modes[1:]])
    return np.array(rows).T          # 5 channels x 30 ops (op = plane*5 + field)
nunit_steps = int(8/P)
for st in range(int(NTH*nunit_steps)): update(rng.integers(8), P)
acc_n = acc_d = 0
obs = []
for st in range(int(NUN*nunit_steps)):
    update(rng.integers(8), P)
    if st % MEAS == 0: obs.append(observe())
obs = np.array(obs, dtype=np.float32)
fn = f"/workspace/backchain_data/hb_{G}_{CPL:.4f}_L{L}_s{SEED}.npz"
np.savez_compressed(fn, obs=obs, dt=MEAS*P/8, L=L, G=G, cpl=CPL)
ru = resource.getrusage(resource.RUSAGE_SELF)
print(f"# {G} coupling={CPL} L={L} therm={NTH} units={NUN} seed={SEED} P={P} KH={KH} beff={BEFF:.4f} "
      f"acc={acc_n/max(acc_d,1):.3f} samples={obs.shape[0]} -> {fn}")
print(f"# cpu {time.process_time()-t0:.1f}s maxrss {ru.ru_maxrss/1024:.1f} MiB")
