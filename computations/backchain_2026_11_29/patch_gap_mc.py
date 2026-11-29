"""Knabe-hypothesis test (route G, Lemma KN of BACKCHAIN-CLAY-2026-11-29 §5.5): HEURISTIC upper bounds on the
patch gap g(B, eta) = gap of H_B = sum_{l in B} (I - E_l) on the fibre over a FIXED outside configuration eta,
for B = links of an n^4 block of sites (n = 2: the tesseract, 32 links; also the single-plaquette patch, 4 links),
SU(2) heat kernel w = 0.779.  The fibre dynamics is the rate-1 random-scan heat-bath-like single-link dynamics
restricted to B (outside frozen); for reversible dynamics -ln lambda_max(t)/t over any operator basis is an
UPPER bound on g(B, eta) (up to MC error).  Basis: plaquette patch: traces (spin 1/2, spin 1) of every
plaquette containing a patch link + the 4 quaternion components of each patch link (58 ops); tesseract: traces
(spin 1/2, spin 1) of the 24 internal plaquettes + the real part of each of the 32 link quaternions (80 ops) (fibre functions need not be gauge invariant:
the frozen outside breaks the gauge symmetry at every block site).
Outside classes: 'typical' (equilibrium configuration of an open (n+4)^4 box), 'cold' (all outside links = 1),
'haar' (independent Haar outside links), 'twist' (outside links = random centre elements +-1: frustrated).
Knabe thresholds (Lemma KN): gap(H) >= (n g_n - 1)/(n - 1); positivity needs g_n > 1/n, gamma >= 0.137 needs
g_n >= (1 + 0.137 (n-1))/n  (n = 2: 0.5 / 0.5685).
Usage: python3 -P patch_gap_mc.py"""
import time, resource, math
import numpy as np
rng = np.random.default_rng(777)
w = 0.779; CS = [(s+1)*w**(s*(s+2)) for s in range(24)]
XG = np.linspace(-1, 1, 16385); U0 = np.ones_like(XG); U1 = 2*XG; tot = CS[0]*U0 + CS[1]*U1
for s in range(2, 24): U0, U1 = U1, 2*XG*U1 - U0; tot = tot + CS[s]*U1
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
def haar(shape):
    x = rng.normal(size=shape+(4,)); return x/np.linalg.norm(x, axis=-1, keepdims=True)
def propose(Vc):
    k = np.linalg.norm(Vc, axis=-1); nn = Vc/np.maximum(k, 1e-300)[:, None]
    a = BEFF*k; m = a.shape[0]; w0 = np.empty(m); todo = np.arange(m)
    while todo.size:
        aa = np.maximum(a[todo], 1e-9); u = rng.random(todo.size)
        x = 1 + np.log1p(-u*(-np.expm1(-2*aa)))/aa
        ok = rng.random(todo.size)**2 < 1 - x*x
        w0[todo[ok]] = x[ok]; todo = todo[~ok]
    v = rng.normal(size=(m, 3)); v /= np.linalg.norm(v, axis=-1, keepdims=True)
    Wq = np.concatenate([w0[:, None], np.sqrt(np.maximum(1-w0*w0, 0))[:, None]*v], -1)
    return mul(Wq, nn)
class Box:
    def __init__(s, L):
        s.L = L; s.SH = (L,)*4; s.U = np.stack([haar(s.SH) for _ in range(4)])
        s.IDX = np.indices(s.SH); s.par = s.IDX.sum(0) % 2
        s.inb = [s.IDX[m] < L-1 for m in range(4)]
    def sh(s, a, mu, d): return np.roll(a, -d, axis=mu)
    def pmask(s, m, n): return s.inb[m] & s.inb[n]
    def staples(s, mu):
        U = s.U; out = []
        for nu in range(4):
            if nu == mu: continue
            A = mul(mul(s.sh(U[nu], mu, 1), dag(s.sh(U[mu], nu, 1))), dag(U[nu]))
            Bm = s.sh(U[nu], nu, -1)
            B = mul(mul(dag(s.sh(Bm, mu, 1)), dag(s.sh(U[mu], nu, -1))), Bm)
            mA = s.pmask(mu, nu); mB = np.roll(s.pmask(mu, nu), 1, axis=nu) & (s.IDX[nu] >= 1)
            out += [(A, mA), (B, mB)]
        return out
    def update(s, mu, sites):
        if sites.size == 0: return
        St = s.staples(mu)
        Ss = [(A.reshape(-1, 4)[sites], m.ravel()[sites]) for A, m in St]
        cur = s.U[mu].reshape(-1, 4)[sites]
        Vc = sum(np.where(m[:, None], dag(A), 0.0) for A, m in Ss)
        def act(X): return sum(np.where(m, logf(mul(X, A)[..., 0]) - BEFF*mul(X, A)[..., 0], 0.0) for A, m in Ss)
        R0 = act(cur)
        for _ in range(2):
            prop = propose(Vc); R1 = act(prop)
            acc = np.log(rng.random(sites.size)) < R1 - R0
            cur = np.where(acc[:, None], prop, cur); R0 = np.where(acc, R1, R0)
        s.U[mu].reshape(-1, 4)[sites] = cur
    def plaqs(s):
        U = s.U; out = []
        for m in range(4):
            for n in range(m+1, 4):
                p = mul(mul(U[m], s.sh(U[n], m, 1)), mul(dag(s.sh(U[m], n, 1)), dag(U[n])))
                out.append((m, n, p[..., 0]))
        return out
def run_patch(box, linkmask, units, P=0.5, dt_meas=0.25, internal_only=False, ncomp=4):
    """fibre dynamics on links with linkmask[mu][x] True; returns T x nops series."""
    L = box.L
    cls = []
    for mu in range(4):
        for p_ in (0, 1):
            cls.append((mu, np.nonzero(((box.par == p_) & linkmask[mu]).ravel())[0]))
    # plaquettes containing a patch link
    pm_sel = []
    for m in range(4):
        for n in range(m+1, 4):
            ex = box.pmask(m, n)
            touch = linkmask[m] | box.sh(linkmask[n], m, 1) | box.sh(linkmask[m], n, 1) | linkmask[n]
            inside = linkmask[m] & box.sh(linkmask[n], m, 1) & box.sh(linkmask[m], n, 1) & linkmask[n]
            pm_sel.append(ex & (inside if internal_only else touch))
    lk = [np.nonzero(linkmask[mu].ravel())[0] for mu in range(4)]
    steps_per_unit = int(8/P); meas = int(dt_meas*steps_per_unit)
    obs = []
    for st in range(int(units*steps_per_unit)):
        mu, sites = cls[rng.integers(8)]
        box.update(mu, sites[rng.random(sites.size) < P])
        if st % meas == 0:
            row = []
            for (m, n, x), msk in zip(box.plaqs(), pm_sel):
                xs = x[msk]; row += list(xs) + list(4*xs*xs - 1)
            for mu in range(4): row += list(box.U[mu].reshape(-1, 4)[lk[mu]][:, :ncomp].ravel())
            obs.append(row)
    return np.array(obs), dt_meas
def var_bound(x, dt, ts=(0.5, 1, 2, 3, 4), NB=10):
    x = x - x.mean(0); sd = x.std(0); x = x[:, sd > 1e-9]/sd[sd > 1e-9]
    T = len(x); bl = T//NB
    def Cmat(xx, lag):
        a = xx[:len(xx)-lag]; c = xx[lag:]; m = a.T @ c/len(a); return 0.5*(m + m.T)
    def bound(xx):
        C0 = Cmat(xx, 0); d, V = np.linalg.eigh(C0); keep = d > 1e-2*d.max(); Wm = V[:, keep]/np.sqrt(d[keep])
        return [np.linalg.eigvalsh(Wm.T @ Cmat(xx, int(round(t/dt))) @ Wm).max() for t in ts]
    full = np.array(bound(x))
    jk = np.array([bound(np.concatenate([x[:b*bl], x[(b+1)*bl:]])) for b in range(NB)])
    err = np.sqrt((NB-1)*((jk - jk.mean(0))**2).mean(0))
    return [(t, -math.log(l)/t if l > 0 else float('nan'), e/(l*t) if l > 0 else float('nan')) for t, l, e in zip(ts, full, err)], x.shape[1]
t0 = time.process_time()
n = 2; Lb = n + 4; lo = 2
print(f"# w={w} BEFF={BEFF:.4f}; patch = links of the {n}^4 block [{lo},{lo+n-1}]^4 inside an open {Lb}^4 box; also the single plaquette (0,1) at x=({lo},..)")
eq = Box(Lb)
allsites = [np.nonzero(((eq.par == p_) & eq.inb[mu]).ravel())[0] for mu in range(4) for p_ in (0, 1)]
for sw in range(300):
    for c in range(8): eq.update(c//2, allsites[c])
I = eq.IDX
blk = np.all((I >= lo) & (I <= lo+n-1), axis=0)
tess = [blk & eq.sh(blk, mu, 1) & eq.inb[mu] for mu in range(4)]
plq = [np.zeros(eq.SH, bool) for _ in range(4)]
x0 = (lo,)*4
plq[0][x0] = True; plq[1][(lo+1, lo, lo, lo)] = True
plq[0][(lo, lo+1, lo, lo)] = True; plq[1][x0] = True
for pname, lm, units, io, nc in [("plaquette(4 links)", plq, 3000, False, 4), ("tesseract(32 links)", tess, 2500, True, 1)]:
    for cname in ["typical#1", "typical#2", "cold", "haar", "twist"]:
        b = Box(Lb); b.U = eq.U.copy()
        if cname == "typical#2":
            for sw in range(100):
                for c in range(8): b.update(c//2, allsites[c])
        outside = [~lm[mu] for mu in range(4)]
        for mu in range(4):
            if cname == "cold": b.U[mu][outside[mu]] = np.array([1., 0, 0, 0])
            if cname == "haar": b.U[mu][outside[mu]] = haar((int(outside[mu].sum()),))
            if cname == "twist":
                sgn = rng.choice([-1., 1.], size=int(outside[mu].sum()))
                b.U[mu][outside[mu]] = sgn[:, None]*np.array([1., 0, 0, 0])
        series, dt = run_patch(b, lm, units, internal_only=io, ncomp=nc)
        res, nops = var_bound(series, dt)
        print(f"{pname:20s} outside={cname:10s} ops={nops:4d} samples={len(series)}  -ln lam_max(t)/t: " +
              " ".join(f"t={t:g}:{g:.3f}±{e:.3f}" for t, g, e in res), flush=True)
ru = resource.getrusage(resource.RUSAGE_SELF)
print(f"# cpu {time.process_time()-t0:.1f}s maxrss {ru.ru_maxrss/1024:.1f} MiB")
