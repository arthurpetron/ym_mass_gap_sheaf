"""(2) Trajectory-uniform two-step estimates for multi-link pinned patterns, NUMERIC.
Same bound as the P4adj certificate: for every trajectory, tau(P_{2n}) <= sup_adv tau(K D_adv K)^n and
tau(K D K) <= (1 - rho_min)/(1 + rho_min), rho = G(x,y)/sqrt(G(x,x)G(y,y)), G = K D K (Cauchy-Schwarz).
Here rho_min is estimated by local minimisation (an UPPER estimate of the true min, so the resulting rate is optimistic
by the optimisation error; the rho-bound itself is a valid bound once rho_min is certified).
Patterns without interior vertices (K = product of per-link heat kernels, per-link translations absorb the pinned links):
  P4adj : D = f(z) f(b_t z)                                  (validation against the certificate)
  P3U   : D = f(z1) f(z2) f(z1 A z2^-1 B), (A,B) in SU(2)^2   (cycle rank 3)
  P2opp : D = f(z1 z2^-1) f(z2 z3^-1) f(z3 z4^-1) f(z4 b1 z1^-1 b0), classes (t0,t1)   (cycle rank 2)
Integrals by Hopf-coordinate cubature (degree n per link; full f)."""
import numpy as np, sys, time, os, resource
from scipy.optimize import minimize
W = 0.779
def f(c, S=14):
    U0 = np.ones_like(c); U1 = 2 * c; out = 1.0 + 2 * W ** 3 * U1
    for s in range(2, S + 1):
        U0, U1 = U1, 2 * c * U1 - U0; out = out + (s + 1) * W ** (s * (s + 2)) * U1
    return out
def cub(n):
    M = n + 1; m = n // 4 + 1
    gx, gw = np.polynomial.legendre.leggauss(m); u = (gx + 1) / 2; uw = gw / 2
    a = 2 * np.pi * np.arange(M) / M
    U, A, B = np.meshgrid(u, a, a, indexing='ij'); ce, se = np.sqrt(1 - U), np.sqrt(U)
    Z = np.stack([ce * np.cos(A), se * np.cos(B), se * np.sin(B), ce * np.sin(A)], -1).reshape(-1, 4)
    return Z, np.broadcast_to(uw[:, None, None] / M ** 2, U.shape).reshape(-1).copy()
def qmul(p, q):
    p0, p1, p2, p3 = np.moveaxis(p, -1, 0); q0, q1, q2, q3 = np.moveaxis(q, -1, 0)
    return np.stack([p0*q0 - p1*q1 - p2*q2 - p3*q3, p0*q1 + p1*q0 + p2*q3 - p3*q2,
                     p0*q2 - p1*q3 + p2*q0 + p3*q1, p0*q3 + p1*q2 - p2*q1 + p3*q0], -1)
def unit(v): v = np.asarray(v, float).reshape(-1, 4); return v / np.linalg.norm(v, axis=1)[:, None]
def cls(t): return np.array([np.cos(t), 0, 0, np.sin(t)])
class P3U:
    nl = 2
    def __init__(s, n=20): s.Z, s.w = cub(n); s.f0 = f(s.Z[:, 0])
    def set_adv(s, A, B):
        Q = qmul(qmul(B[None, :], s.Z), A[None, :]); s.C = f(Q @ s.Z.T)      # Re(z_i A z_j^-1 B) = (B z_i A).z_j
    def G(s, x, y):
        u = s.w * s.f0 * f(s.Z @ x[0]) * f(s.Z @ y[0]); v = s.w * s.f0 * f(s.Z @ x[1]) * f(s.Z @ y[1])
        return u @ s.C @ v
class P2opp:
    nl = 4
    def __init__(s, n=12): s.Z, s.w = cub(n); s.Cp = f(s.Z @ s.Z.T)
    def set_adv(s, t0, t1):
        Q = qmul(qmul(cls(t0)[None, :], s.Z), cls(t1)[None, :]); s.C41 = f(Q @ s.Z.T)
    def G(s, x, y):
        Wd = [s.w * f(s.Z @ x[a]) * f(s.Z @ y[a]) for a in range(4)]
        M = Wd[0][:, None] * s.Cp                     # W1 C12
        M = (M * Wd[1][None, :]) @ s.Cp               # W1 C12 W2 C23
        M = (M * Wd[2][None, :]) @ s.Cp               # ... W3 C34
        M = (M * Wd[3][None, :])                      # ... W4
        return np.einsum('ij,ji->', M, s.C41)        # tr(... C41)
class P4adj:
    nl = 1
    def __init__(s, n=32): s.Z, s.w = cub(n)
    def set_adv(s, t): s.D = s.w * f(s.Z[:, 0]) * f(np.cos(t) * s.Z[:, 0] - np.sin(t) * s.Z[:, 3])
    def G(s, x, y): return (s.D * f(s.Z @ x[0]) * f(s.Z @ y[0])).sum()
def logrho(P, v):
    x = unit(v[:4 * P.nl]); y = unit(v[4 * P.nl:])
    return np.log(P.G(x, y)) - 0.5 * np.log(P.G(x, x)) - 0.5 * np.log(P.G(y, y))
def minrho(P, rng, starts=12, iters=1500):
    best = (np.inf, None)
    for k in range(starts):
        v0 = rng.normal(size=8 * P.nl)
        r = minimize(lambda v: logrho(P, v), v0, method='Powell', options={'maxfev': iters, 'xtol': 1e-3, 'ftol': 1e-6})
        if r.fun < best[0]: best = (r.fun, r.x)
    return best
def res(tag):
    mem = int([l for l in open('/proc/meminfo') if l.startswith('MemAvailable')][0].split()[1]) / 2 ** 20
    print(f'  [{tag}] cpu {time.process_time():.0f}s rss {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024:.0f}MiB MemAvailable {mem:.1f}GiB load1 {os.getloadavg()[0]:.2f}', flush=True)
def report(name, lr, adv):
    rho = np.exp(lr); tau = (1 - rho) / (1 + rho)
    print(f'{name} adv={adv}: min rho ~ {rho:.5f}  -> tau(KDK) <= {tau:.5f}, per-step rate >= {-0.5*np.log(tau):.4f}, eta = tau^2 = {tau*tau:.4f}', flush=True)
if __name__ == '__main__':
    which = sys.argv[1]; rng = np.random.default_rng(5)
    if which == 'P4adj':
        P = P4adj()
        for t in [0, np.pi / 2, np.pi]:
            P.set_adv(t); lr, _ = minrho(P, rng, 4); report('P4adj', lr, f'theta={t:.3f}')
    if which == 'P3U':
        P = P3U(24)
        # accuracy check of the cubature (n=24 vs n=32) at a random point
        A, B = unit(rng.normal(size=4))[0], unit(rng.normal(size=4))[0]; x = unit(rng.normal(size=8)); y = unit(rng.normal(size=8))
        P.set_adv(A, B); g24 = P.G(x, y); P.C = None; P.__init__(20); P.set_adv(A, B); print('cubature check n=24 vs 20:', g24, P.G(x, y), flush=True)
        out = []
        for tA, tB, phis in [(0, 0, [0]), (np.pi, 0, [0]), (0, np.pi, [0]), (np.pi, np.pi, [0]), (np.pi / 2, np.pi / 2, [0, np.pi / 2])]:
                for phi in phis:
                    A = cls(tA); B = np.array([np.cos(tB), np.sin(tB) * np.sin(phi), 0, np.sin(tB) * np.cos(phi)])
                    P.set_adv(A, B); lr, v = minrho(P, rng, 3, 600); out.append((lr, tA, tB, phi))
                    report('P3U', lr, f'A~{tA:.2f} B~{tB:.2f} axis-angle {phi:.2f}')
        res('P3U grid')
        # random adversaries
        for k in range(2):
            A, B = unit(rng.normal(size=4))[0], unit(rng.normal(size=4))[0]; P.set_adv(A, B)
            lr, v = minrho(P, rng, 3, 600); report('P3U', lr, f'random #{k}'); out.append((lr, 'rand', k, 0))
        lr = min(o[0] for o in out); report('P3U WORST', lr, [o for o in out if o[0] == lr][0][1:])
        res('P3U end')
    if which == 'P2opp':
        P = P2opp()
        x = unit(rng.normal(size=16)); y = unit(rng.normal(size=16)); P.set_adv(np.pi, np.pi); g16 = P.G(x, y)
        P2 = P2opp(16); P2.set_adv(np.pi, np.pi); print('cubature check n=12 vs 16:', g16, P2.G(x, y), flush=True); del P2
        out = []
        for t0, t1 in [(0, 0), (np.pi, 0), (np.pi, np.pi)]:
            P.set_adv(t0, t1); lr, v = minrho(P, rng, 2, 600); out.append((lr, t0, t1)); report('P2opp', lr, f'({t0:.2f},{t1:.2f})')
            res('P2opp')
        lr = min(o[0] for o in out); report('P2opp WORST', lr, [o for o in out if o[0] == lr][0][1:])
