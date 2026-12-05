"""Heuristic Monte Carlo (NOT a certificate): transfer-matrix second eigenvalue
lambda1(W) of 4D SU(2) heat-kernel LGT at w=0.779 on the repo's carrier geometry
(spatial box [0,W]^3, free spatial boundary: plaquettes need all coords < W;
time periodic of length Lt as a proxy for the infinite-time joint limit),
and the matched U(1) control (Villain/heat-kernel f = sum q^{n^2} e^{in th},
q = w^3 = 0.4727...).

Estimator: GEVP on all individual spatial plaquettes of a time slice.
lam_var(tau) = lambda_max(C0^{-1/2} C(tau) C0^{-1/2})^{1/tau} is (up to noise)
a Rayleigh-quotient LOWER bound on lambda1, so m_var = -log lam_var is an
(estimated) UPPER bound on the gap m_W = -log lambda1(W).
Usage: python3 -P mc_width.py GROUP W Lt ntherm nmeas seed
"""
import sys, time, resource
import numpy as np

G = sys.argv[1]; W = int(sys.argv[2]); Lt = int(sys.argv[3])
NTH = int(sys.argv[4]); NME = int(sys.argv[5]); SEED = int(sys.argv[6])
rng = np.random.default_rng(SEED)
w = 0.779; q = w**3
N = W + 1
SH = (N, N, N, Lt)
assert Lt % 2 == 0

if G == 'su2':
    CS = [(s+1)*w**(s*(s+2)) for s in range(14)]
    def logf(a):  # a = cos theta = Re tr/2
        U0 = np.ones_like(a); U1 = 2*a; tot = CS[0]*U0 + CS[1]*U1
        for s in range(2, 14):
            U0, U1 = U1, 2*a*U1 - U0; tot = tot + CS[s]*U1
        return np.log(tot)
else:
    QS = [q**(n*n) for n in range(1, 8)]
    def logf(c):  # c = theta (angle)
        tot = 1.0 + sum(2*qq*np.cos((n+1)*c) for n, qq in enumerate(QS))
        return np.log(tot)

# ---- group ops -------------------------------------------------------------
if G == 'su2':
    def mul(a, b):
        a0, a1, a2, a3 = a[..., 0], a[..., 1], a[..., 2], a[..., 3]
        b0, b1, b2, b3 = b[..., 0], b[..., 1], b[..., 2], b[..., 3]
        return np.stack([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2,
                         a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0], -1)
    def dag(a):
        return a*np.array([1, -1, -1, -1])
    def retr(a):
        return a[..., 0]
    def ident(shape):
        x = np.zeros(shape+(4,)); x[..., 0] = 1; return x
    def near(shape, eps):
        v = rng.normal(size=shape+(3,))*eps
        n = np.linalg.norm(v, axis=-1, keepdims=True)
        return np.concatenate([np.cos(n), np.sin(n)*v/np.maximum(n, 1e-300)], -1)
else:
    def mul(a, b): return a + b
    def dag(a): return -a
    def retr(a): return a
    def ident(shape): return np.zeros(shape)
    def near(shape, eps): return rng.uniform(-eps, eps, size=shape)

U = [ident(SH) for _ in range(4)]   # links mu=0,1,2 spatial, 3 time
coords = np.indices(SH)
par = coords.sum(0) % 2

def sh(a, mu, d):  # value at s + d*e_mu  (periodic roll; masks kill wraps)
    return np.roll(a, -d, axis=mu)

# existence masks
inb = [coords[m] < W for m in range(3)] + [np.ones(SH, bool)]
def plaq_mask(mu, nu):  # plaquette (mu,nu) based at s exists
    return inb[mu] & inb[nu]

def staples(mu):
    """list of (C, mask) with plaquette value = U_mu(s) C  (trace-equivalent)"""
    out = []
    for nu in range(4):
        if nu == mu: continue
        # forward: U_mu(s) U_nu(s+mu) U_mu(s+nu)^dag U_nu(s)^dag
        A = mul(mul(sh(U[nu], mu, 1), dag(sh(U[mu], nu, 1))), dag(U[nu]))
        out.append((A, plaq_mask(mu, nu)))
        # backward plaquette based at s-nu: trace = tr(U_mu(s) B) with
        # B = U_nu(s-nu+mu)^dag U_mu(s-nu)^dag U_nu(s-nu)
        Bm = mul(mul(dag(sh(sh(U[nu], nu, -1), mu, 1)), dag(sh(U[mu], nu, -1))),
                 sh(U[nu], nu, -1))
        out.append((Bm, sh(plaq_mask(mu, nu), nu, -1) & (coords[nu] >= 1 if nu < 3 else True)))
    return out

def link_mask(mu):
    return inb[mu]

def sweep(eps, hits=2):
    acc = 0; tot = 0
    for mu in range(4):
        for p in (0, 1):
            st = staples(mu)
            sel = (par == p) & link_mask(mu)
            for _ in range(hits):
                Unew = mul(near(SH, eps), U[mu])
                dS = np.zeros(SH)
                for C, m in st:
                    dS += np.where(m, logf(retr(mul(Unew, C))) - logf(retr(mul(U[mu], C))), 0.0)
                ok = sel & (np.log(rng.uniform(size=SH)) < dS)
                if G == 'su2':
                    U[mu] = np.where(ok[..., None], Unew, U[mu])
                else:
                    U[mu] = np.where(ok, Unew, U[mu])
                acc += ok.sum(); tot += sel.sum()
    return acc/tot

KMAX = 1
def slice_ops():
    """(nops, Lt): all spatial plaquettes if few, else low cosine modes per
    orientation; U(1) adds the C-odd sin(theta_p) (one-photon) operators."""
    rows = []
    for mu in range(3):
        for nu in range(mu+1, 3):
            P = mul(mul(U[mu], sh(U[nu], mu, 1)), mul(dag(sh(U[mu], nu, 1)), dag(U[nu])))
            m = plaq_mask(mu, nu)
            vals = [retr(P)] if G == 'su2' else [np.cos(P), np.sin(P)]
            for v in vals:
                if 3*W*W*N <= 36:
                    rows.append(v[m].reshape(-1, Lt))
                else:
                    X = [(coords[d][..., 0] + (0.5 if d in (mu, nu) else 0.0)) for d in range(3)]
                    mm = m[..., 0]
                    for kx in range(KMAX+1):
                        for ky in range(KMAX+1):
                            for kz in range(KMAX+1):
                                ph = np.cos(np.pi*kx*X[0]/(N-1 if 0 in (mu,nu) else N))*\
                                     np.cos(np.pi*ky*X[1]/(N-1 if 1 in (mu,nu) else N))*\
                                     np.cos(np.pi*kz*X[2]/(N-1 if 2 in (mu,nu) else N))
                                rows.append(np.einsum('xyz,xyzt->t', ph*mm, v)[None, :])
    return np.concatenate(rows, 0)

t0 = time.process_time()
eps = 0.5 if G == 'su2' else 1.0
for i in range(NTH):
    a = sweep(eps)
    eps = min(eps*(1.0 + 0.5*(a - 0.5)), 3.14)
TAUS = (0, 1, 2, 3, 4)
NBLK = 10
per = max(1, NME//NBLK)
B = []; Bm = []
for b in range(NBLK):
    Cs = None; ms = None
    for i in range(per):
        sweep(eps)
        O = slice_ops()
        if Cs is None:
            n = O.shape[0]; Cs = np.zeros((len(TAUS), n, n)); ms = np.zeros(n)
        ms += O.sum(1)
        for k, tau in enumerate(TAUS):
            Cs[k] += O @ np.roll(O, -tau, axis=1).T
    B.append(Cs/(per*Lt)); Bm.append(ms/(per*Lt))
B = np.array(B); Bm = np.array(Bm)

def estimate(Cav, mav):
    C = Cav - mav[None, :, None]*mav[None, None, :]
    C = 0.5*(C + C.transpose(0, 2, 1))
    out = {}
    for t0_ in (0, 1, 2):
        ev0, V0 = np.linalg.eigh(C[t0_])
        keep = ev0 > 1e-3*ev0.max()   # drop noise directions
        Wh = V0[:, keep]/np.sqrt(ev0[keep])
        M = Wh.T @ C[t0_+1] @ Wh
        out[t0_] = np.linalg.eigvalsh(0.5*(M+M.T)).max()
    return out

full = estimate(B.mean(0), Bm.mean(0))
jk = [estimate(np.delete(B, b, 0).mean(0), np.delete(Bm, b, 0).mean(0)) for b in range(NBLK)]
cpu = time.process_time()-t0
rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024
print(f"{G} W={W} Lt={Lt} nops={n} therm={NTH} meas={per*NBLK} eps={eps:.3f} <O0>={Bm.mean(0)[0]:.4f}")
for t0_ in (0, 1, 2):
    v = full[t0_]; js = np.array([j[t0_] for j in jk])
    err = np.sqrt((NBLK-1)*np.mean((js-js.mean())**2))
    m = -np.log(v) if v > 0 else float('nan')
    merr = err/abs(v)
    print(f"  ratio C({t0_+1})/C({t0_}): lam_var={v:.4f} +- {err:.4f}  m_var={m:.3f} +- {merr:.3f}  lam_var^4={v**4:.4f}")
# diagonal effective-mass channel scan (not variational; converges to the
# lowest state each operator overlaps as tau0 grows)
def diag(Cav, mav):
    C = Cav - mav[None, :, None]*mav[None, None, :]
    return np.array([np.diag(C[k]) for k in range(len(TAUS))])
Df = diag(B.mean(0), Bm.mean(0))
Dj = np.array([diag(np.delete(B, b, 0).mean(0), np.delete(Bm, b, 0).mean(0)) for b in range(NBLK)])
for t0_ in (0, 1, 2):
    r = Df[t0_+1]/Df[t0_]; rj = Dj[:, t0_+1]/Dj[:, t0_]
    er = np.sqrt((NBLK-1)*np.mean((rj-rj.mean(0))**2, 0))
    good = (r > 0) & (er < 0.25*np.abs(r))
    if good.any():
        i = np.argmax(np.where(good, r, -1))
        print(f"  diag C_ii({t0_+1})/C_ii({t0_}): best op {i}: ratio={r[i]:.4f} +- {er[i]:.4f}  m_eff={-np.log(r[i]):.3f}  ({good.sum()} ops resolved)")
    else:
        print(f"  diag C_ii({t0_+1})/C_ii({t0_}): no op resolved to 25%")
print(f"  cpu={cpu:.1f}s maxrss={rss:.0f}MiB")
