"""Phase 4 (1): certified strict local max of h_num (s<=2) at the slice argmax, via EXACT derivatives.
Chart: x = at(xh, xi), xi in prod_l T_{xh_l} S^3 (12 dims).  Along any ray t -> at(xh, t w), each link moves on a great circle at speed |w_l|,
so q(t) = (c D - N)/s0 is a trig polynomial with frequencies <= 2 sum_l s_l|w_l| (s_l <= 2).  Hence gradient and Hessian entries are obtained
EXACTLY (up to rounding) from DFT samples (no FD error).  Third derivative along unit rays: |q'''| <= c M3 (moments.py, products of link
geodesics with sum w^2 = 1).  Gauge U(1) zero mode removed (11-dim transversal).  Bound along every unit ray w perp gauge:
q(t) >= q(0) - |grad| t + lam t^2/2 - c M3 t^3/6."""
import numpy as np, sys, json, time, itertools
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01')
from kern import *
from scipy.optimize import minimize
a, b, tag, x0file = float(sys.argv[1]), float(sys.argv[2]), sys.argv[3], sys.argv[4]
K = Kern([(np.pi / 2 + a, np.pi / 2 + b)] * 7, cut=1e-9)
mom = json.load(open('results/moments.json')); m = mom['m']; M3 = 2 * (m[0] * m[3] + 3 * m[1] * m[2]) * (1 + 1e-9); Kc = 0.69 * M3
def H(Q): hh, tl, u2 = K.h(Q.reshape(-1, 16)); return hh, u2
def at(base, v):
    nv = np.linalg.norm(v, axis=-1, keepdims=True); return np.cos(nv) * base + np.where(nv > 0, np.sin(nv) / np.where(nv > 0, nv, 1), 1) * v
def basis(x):   # orthonormal tangent basis per link: 12 vectors (4,4)
    E = []
    for l in range(4):
        P = np.eye(4) - np.outer(x[l], x[l]); U, S, Vt = np.linalg.svd(P); B = U[:, :3]
        for k in range(3): e = np.zeros((4, 4)); e[l] = B[:, k]; E.append(e)
    return np.array(E)
def slice_max(x):   # maximise h over slice (q0=q1=0) by angles
    A0 = np.arctan2(x[:, 3], x[:, 2])
    def f(A): Q = np.zeros((1, 4, 4)); Q[0, :, 2] = np.cos(A); Q[0, :, 3] = np.sin(A); return -H(Q)[0][0]
    r = minimize(f, A0, method='Nelder-Mead', options=dict(xatol=1e-12, fatol=1e-16, maxiter=4000))
    Q = np.zeros((4, 4)); Q[:, 2] = np.cos(r.x); Q[:, 3] = np.sin(r.x); return Q
def jet(x, c):
    """exact gradient & Hessian of q = (c - h) u2 in the 12-dim chart"""
    E = basis(x); n = 12; g = np.zeros(n); Hs = np.zeros((n, n)); link = np.repeat(np.arange(4), 3)
    def series(w, deg, speed):   # q along at(x, t w); w has per-link speeds 'speed'; sample in u = t*speed so integer freqs <= deg
        N = 2 * deg + 1; u = np.arange(N) * 2 * np.pi / N; Q = at(x[None], (u / speed)[:, None, None] * w[None])
        hh, u2 = H(Q); qv = (c - hh) * u2; C = np.fft.fft(qv) / N; mm = np.fft.fftfreq(N, 1 / N)
        d1 = np.real((C * 1j * mm).sum()) * speed; d2 = np.real((C * -(mm ** 2)).sum()) * speed ** 2; return d1, d2, np.real(C.sum())
    for i in range(n):
        d1, d2, q0 = series(E[i], 4, 1.0); g[i] = d1; Hs[i, i] = d2
    for i in range(n):
        for j in range(i + 1, n):
            w = (E[i] + E[j]) / np.sqrt(2)
            if link[i] == link[j]: d1, d2, _ = series(w, 4, 1.0)
            else: d1, d2, _ = series(w, 8, 1 / np.sqrt(2))     # both links at speed 1/sqrt2: freqs multiples of 1/sqrt2 up to 8/sqrt2
            Hs[i, j] = Hs[j, i] = d2 - (Hs[i, i] + Hs[j, j]) / 2
    return g, Hs, q0, E
t0 = time.process_time()
x = np.array(json.load(open(x0file))['argmax']); x = slice_max(x)
for it in range(4):   # Newton refine within the 11-dim transversal (gauge null direction removed)
    c = float(H(x[None])[0][0]); g, Hs, q0, E = jet(x, c)
    ev, V = np.linalg.eigh(Hs); k0 = np.argmin(np.abs(ev)); P = np.delete(V, k0, axis=1)
    step = -P @ np.linalg.solve(P.T @ Hs @ P, P.T @ g)
    print(it, 'c', c, '|grad|', np.linalg.norm(g), 'gauge eig', ev[k0], 'min other eig', np.delete(ev, k0).min(), flush=True)
    if np.linalg.norm(g) < 1e-13: break
    x = at(x, np.tensordot(step, E, 1)); x /= np.linalg.norm(x, axis=1, keepdims=True)
c = float(H(x[None])[0][0]); g, Hs, q0, E = jet(x, c)
ev, V = np.linalg.eigh(Hs); k0 = np.argmin(np.abs(ev)); nvec = V[:, k0]; P = np.delete(V, k0, axis=1)
# gauge check: q constant along the null direction?
tt = np.linspace(-1, 1, 7); gq = [(c - H(at(x[None], t * np.tensordot(nvec, E, 1)[None]))[0][0]) for t in tt]
lam_raw = np.linalg.eigvalsh(P.T @ Hs @ P).min(); rnd = 1e-9                                   # generous rounding allowance on exact-DFT entries
lam = lam_raw - 11 * rnd; G = np.linalg.norm(P.T @ g) + 1e-12
# along unit ray w perp gauge: q(t) >= q0 - G t + lam t^2/2 - Kc t^3/6 ; positive for rho < t < r
ts = np.logspace(-16, 0, 20001); val = -abs(q0) - G * ts + lam * ts ** 2 / 2 - Kc * ts ** 3 / 6; pos = ts[val > 0]
rho, r = (float(pos.min()), float(pos.max())) if len(pos) else (None, None)
hD = H(x[None])
out = dict(tag=tag, a=a, b=b, h_max=c, xhat=x.tolist(), grad_perp=G, gauge_eig=float(ev[k0]), gauge_flatness=float(np.ptp(gq)), lam_min_q=float(lam_raw),
           hess_h_eigs=(-np.linalg.eigvalsh(P.T @ Hs @ P) / float(hD[1][0])).tolist(), M3=M3, Kc=Kc, rho=rho, r_basin=r, r_conv=float(lam / Kc), q0=float(q0), cpu=time.process_time() - t0)
print(json.dumps(out), flush=True); json.dump(out, open(f'results/lmax_{tag}.json', 'w'), indent=1); res('end')
