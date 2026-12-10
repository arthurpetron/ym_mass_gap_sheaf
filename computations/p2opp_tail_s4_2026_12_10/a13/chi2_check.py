"""A13: numeric sanity check of Lemma P' (chi^2 transport) on discrete positive kernels over S^3 (numeric; the lemma is measure-agnostic,
so a Monte-Carlo u-measure gives an exact instance).  F(x0,z) = sum_u k_4(d(x0,u)) R(u,z), R >= 0, e signed with Fe > 0.
Path x0(t) = exp(t * i) (unit-speed geodesic).  Reports max |d/dt atan sqrt h| / L_4 (must be <= 1) and max |d/dt log(1+h)| / (4 L_4)
(Lemma P, must be <= 1), plus the decomposition 2 E_mu[(1-w) a] and the bound 2 sqrt(h) sd_mu(a) (pointwise in t).
Families: 'smooth' (R = sums of k bumps), 'spiky' (R concentrated near theta ~ 2.34 on the path axis; adversarial for |a| ~ L)."""
import numpy as np, json, sys, time, resource
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
w = 0.779; L4 = 3.3909
def k(th, S):
    x = np.cos(th); U0 = np.ones_like(x); U1 = 2 * x; K = U0 + (2 * w ** 3 * U1 if S >= 1 else 0); Kx = 2 * w ** 3 * 2 * np.ones_like(x)
    D0 = np.zeros_like(x); D1 = 2 * np.ones_like(x)
    for s in range(2, S + 1):
        U2 = 2 * x * U1 - U0; D2 = 2 * U1 + 2 * x * D1 - D0; c = (s + 1) * w ** (s * (s + 2)); K = K + c * U2; Kx = Kx + c * D2
        U0, U1, D0, D1 = U1, U2, D1, D2
    return K, -np.sin(th) * Kx   # k, dk/dtheta
def haar(n):
    q = rng.normal(size=(n, 4)); return q / np.linalg.norm(q, axis=1, keepdims=True)
def dist(P, Q): return np.arccos(np.clip(np.abs(P @ Q.T) * 0 + (P @ Q.T), -1, 1))
NU, M = 30000, 48
U = haar(NU)
def x0(t): return np.array([np.cos(t), np.sin(t), 0, 0])   # exp(t i) as quaternion (1, i, j, k)
res = {}
for fam in ('smooth', 'spiky', 'mixed'):
    if fam == 'smooth':
        C = haar(M); R = k(dist(U, C), 30)[0]
    elif fam == 'spiky':
        th0 = 2.34; C = np.array([[np.cos(th0 + 0.3 * rng.normal()), np.sin(th0 + 0.3 * rng.normal()), 0.2 * rng.normal(), 0.2 * rng.normal()] for _ in range(M)])
        C /= np.linalg.norm(C, axis=1, keepdims=True); R = np.exp(-dist(U, C) ** 2 / (2 * 0.15 ** 2))
    else:
        C = np.vstack([haar(M // 2), -haar(M - M // 2) * 0 + np.array([[np.cos(2.34), np.sin(2.34), 0, 0]])]); R = np.exp(-dist(U, C) ** 2 / 0.08)
    e = R.T.mean(1) * 0 + rng.normal(size=M); 
    ts = np.linspace(0, np.pi, 2001); H = []; dec = []
    for t in ts:
        th = dist(U, x0(t)[None, :])[:, 0]; kk, dk = k(th, 4)
        # d theta / dt along x0(t): theta = angle between x0(t) and u; d cos(theta)/dt = <x0'(t), u>
        xp = np.array([-np.sin(t), np.cos(t), 0, 0]); dth = -(U @ xp) / np.maximum(np.sin(th), 1e-300)
        F = kk @ R / NU; dF = (dk * dth) @ R / NU
        H.append((F, dF))
    Fs = np.array([a for a, b in H]); dFs = np.array([b for a, b in H])
    # choose e = a positive combination of F rows plus signed noise so Fe > 0 on the path
    e = Fs[::200].mean(0) + 0.3 * rng.normal(size=M) * Fs.mean(0); e /= np.linalg.norm(e)
    Fe = Fs @ e; assert (Fe > 0).all(), fam
    h = (Fs ** 2).sum(1) / Fe ** 2 - 1
    lg = np.log1p(h); phi = np.arctan(np.sqrt(np.maximum(h, 0)))
    dlg = 2 * (Fs * dFs).sum(1) / (Fs ** 2).sum(1) - 2 * (dFs @ e) / Fe
    a = dFs / Fs; mu = Fs ** 2 / (Fs ** 2).sum(1, keepdims=True); Ea = (mu * a).sum(1); sd = np.sqrt((mu * (a - Ea[:, None]) ** 2).sum(1))
    bound = 2 * np.sqrt(h) * sd; amax = np.abs(a).max(1)
    dphi = dlg / (2 * np.sqrt(h) * (1 + h)) * (1 + h) / (1 + h) * 1  # d atan sqrt h / dt = dlg / (2 sqrt h)
    dphi = dlg / (2 * np.sqrt(h))
    fd = np.gradient(lg, ts); 
    res[fam] = dict(h_range=[float(h.min()), float(h.max())], max_abs_a_over_L4=float(amax.max() / L4),
                    max_dphi_over_L4=float(np.abs(dphi).max() / L4), max_dlog_over_4L4=float(np.abs(dlg).max() / (4 * L4)),
                    max_dlg_over_chi2bound=float((np.abs(dlg) / bound).max()), max_sd_over_L4=float(sd.max() / L4),
                    fd_vs_analytic_relerr=float(np.abs(fd[5:-5] - dlg[5:-5]).max() / np.abs(dlg).max()))
    print(fam, res[fam], flush=True)
r = resource.getrusage(resource.RUSAGE_SELF); res.update(cpu_s=r.ru_utime, maxrss_MiB=r.ru_maxrss / 1024, NU=NU, M=M)
json.dump(res, open(__file__.replace('.py', '.json'), 'w'), indent=1)
