"""Companion to lipschitz_cap.py: the 'gradient' (alignment) reweight log alpha = log beta = -Lam_g * sum_{ring a~b} d(z_a,z_b),
which is L1-Lipschitz with constant Lam = (#neighbours)*Lam_g per link and confines link DIFFERENCES while leaving the
collective mode free.  Expectation (argued in the note): rho -> 1 like 1 - c/n (collective diffusion), i.e. the
Lipschitz-restricted cap is extensive only POLYNOMIALLY, whereas Birkhoff is exponential.  U(1), q = w^3.
Usage: python3 -P lipschitz_gradient.py"""
import numpy as np, itertools, math, time, resource
q = 0.472729139
def kfun(t): return 1 + sum(2*q**(m*m)*np.cos(m*t) for m in range(1, 12))
tt = np.linspace(-np.pi, np.pi, 20001); Lk = np.max(np.abs(np.gradient(np.log(kfun(tt)), tt)))
def rho_of(n, N, Lam):
    g = 2*np.pi*np.arange(N)/N
    th = g[np.array(list(itertools.product(range(N), repeat=n)))]
    K = np.ones((len(th), len(th)))
    idx = np.array(list(itertools.product(range(N), repeat=n))); kt = kfun(2*np.pi*np.arange(N)/N)
    for a in range(n): K *= kt[(idx[:, a][:, None] - idx[:, a][None, :]) % N]
    pairs = [(a, (a+1) % n) for a in range(n)] if n > 2 else ([(0, 1)] if n == 2 else [])
    nb = 2 if n > 2 else 1
    lw = np.zeros(len(th))
    for a, b in pairs:
        d = np.abs(th[:, a] - th[:, b]); lw -= (Lam/nb)*np.minimum(d, 2*np.pi - d)
    w = np.exp(lw - lw.max()); P = w[:, None]*K*w[None, :]
    r = P.sum(1); c = P.sum(0); s = np.linalg.svd(P/np.sqrt(np.outer(r, c)), compute_uv=False); return s[1]/s[0]
t0 = time.process_time()
print(f"# U(1) q={q}, L_k={Lk:.4f}")
for lamf in (1.0, 3.0):
    for n, N in [(1, 64), (2, 32), (3, 16), (4, 7)]:
        r = rho_of(n, N, lamf*Lk)
        print(f"Lam={lamf:.0f}*L_k  n={n} (N={N}): rho={r:.4f}  rate={-math.log(r):.4f}  n*(1-rho)={n*(1-r):.3f}", flush=True)
print(f"# cpu {time.process_time()-t0:.1f}s maxrss {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024:.1f} MiB")
