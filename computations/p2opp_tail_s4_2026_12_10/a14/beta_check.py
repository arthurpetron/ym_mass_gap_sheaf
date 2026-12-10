"""A14 numeric check (float; NOT rigorous): (1) beta_Psi(theta) = E[n_x^2 | theta] <= beta*(theta) of Lemma D for the A13 maximiser and random
centre configurations; (2) the class-relaxation floor of the decoupled route (Gaussian profiles in C'(kappa_tot) with f = l4^2 beta*)."""
import numpy as np, json, resource
w = 0.779
def kser(x, S):
    U0 = np.ones_like(x); U1 = 2 * x; K = U0 + 2 * w ** 3 * U1; D0 = np.zeros_like(x); D1 = 2 * np.ones_like(x); Kx = 2 * w ** 3 * D1
    for s in range(2, S + 1):
        U2 = 2 * x * U1 - U0; D2 = 2 * U1 + 2 * x * D1 - D0; c = (s + 1) * w ** (s * (s + 2)); K = K + c * U2; Kx = Kx + c * D2; U0, U1, D0, D1 = U1, U2, D1, D2
    return K, Kx
KT = 4.99462; G0 = 3.3909 + 2 * 3.3010
ss = (np.arange(4000) + 0.5) * np.pi / 2 / 4000
def bstar(kp, G):
    lb = np.where(kp * ss < G, kp * ss * ss / 2, G * G / (2 * kp) + G * (ss - G / kp)); wt = np.exp(-lb) * np.sin(ss); return (np.cos(ss) ** 2 * wt).sum() / wt.sum()
NT, NS = 120, 2000
th = (np.arange(NT) + 0.5) * np.pi / NT
i = np.arange(NS) + 0.5; zc = 1 - 2 * i / NS; ph = np.pi * (1 + 5 ** 0.5) * i; n = np.stack([np.sqrt(1 - zc ** 2) * np.cos(ph), np.sqrt(1 - zc ** 2) * np.sin(ph), zc], 1)
Bs = np.array([bstar(np.sin(t) ** 2 * KT + np.sin(t) * abs(np.cos(t)) * G0, np.sin(t) * G0) for t in th])
K4t, K4xt = kser(np.cos(th), 4); l = -np.sin(th) * K4xt / K4t
def cen(v):
    v = np.asarray(v, float); r = np.linalg.norm(v); return np.r_[np.cos(r), (np.sin(r) / r if r > 1e-12 else 1.0) * v]
def check(p):
    cs = [cen(p[0:3]), cen(p[3:6]), cen(p[6:9])]; worst = -1; num = den = 0
    for j, t in enumerate(th):
        P = np.column_stack([np.full(NS, np.cos(t)), np.sin(t) * n])
        lw = sum(np.log(kser(np.clip(P @ c, -1, 1), S)[0]) for c, S in zip(cs, (4, 30, 30)))
        m = np.exp(lw - lw.max()); bet = (m * n[:, 0] ** 2).sum() / m.sum(); worst = max(worst, bet - Bs[j])
        wt = K4t[j] * np.sin(t) ** 2 * np.exp(lw.max()) * m.mean(); num += wt * l[j] ** 2 * bet; den += wt
    return worst, np.sqrt(num / den)
A13 = json.load(open('../a13/l2_config.json'))['best_params']
rng = np.random.default_rng(14); res = []
for k, p in enumerate([A13] + [rng.uniform(-1, 1, 9) * 3.0 for _ in range(40)] + [np.r_[[a, 0, 0] * 3] for a in (1.0, 1.6, 2.0, 2.6, 3.0)]):
    wv, L2 = check(p); res.append(dict(cfg='A13 maximiser' if k == 0 else 'random/aligned %d' % k, max_beta_minus_bstar=float(wv), sqrtEg2=float(L2)))
out = dict(n_configs=len(res), max_violation=max(r['max_beta_minus_bstar'] for r in res), max_sqrtEg2=max(r['sqrtEg2'] for r in res), A13_check=res[0])
# class floor: Gaussian e^{-KT d(u,p)^2/2} profiles, f = l4^2 beta*
NT2 = 2000; tt = (np.arange(NT2) + 0.5) * np.pi / NT2; K4, K4x = kser(np.cos(tt), 4); l2 = (np.sin(tt) * K4x / K4) ** 2
B2 = np.array([bstar(np.sin(t) ** 2 * KT + np.sin(t) * abs(np.cos(t)) * G0, np.sin(t) * G0) for t in tt]); W = K4 * np.sin(tt) ** 2; tq = np.linspace(-1, 1, 401)
best = (0, None)
for al in np.linspace(0, np.pi, 181):
    d = np.arccos(np.clip(np.cos(tt)[:, None] * np.cos(al) + np.sin(tt)[:, None] * np.sin(al) * tq[None, :], -1, 1)); Phi = np.exp(-KT * d ** 2 / 2).mean(1)
    v = (l2 * B2 * W * Phi).sum() / (W * Phi).sum()
    if v > best[0]: best = (v, al)
out['class_floor_gaussian'] = dict(sqrt=float(np.sqrt(best[0])), centre_alpha=float(best[1]))
r = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r.ru_utime, maxrss_MiB=r.ru_maxrss / 1024); out['runs'] = res
json.dump(out, open('beta_check.json', 'w'), indent=1); print({k: v for k, v in out.items() if k != 'runs'})
