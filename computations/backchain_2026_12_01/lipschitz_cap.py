"""Test of the key claim of outline O-A2 (BACKCHAIN-CLAY-2026-12-01): the cap theorem (PINNED-HALF A3: sup over
ARBITRARY positive reweights of the maximal correlation of a reweighted kernel = Birkhoff tau, which is extensive in
the number of links) does not bind the actual pinned chain, because its Doob reweights alpha_u = D_u * K alpha_{u-1}
are log-Lipschitz (constant <= Lam per link coordinate, L1 metric).  Claim tested: sup over Lam-Lipschitz reweights
alpha, beta of rho_max[alpha(x) K(x,y) beta(y)] is (i) well below the Birkhoff cap and (ii) does not grow toward 1 with
the number n of links.  Model: U(1)^n, per-link kinetic heat kernel k(t) = sum_m q^{m^2} e^{imt} at the matched
q = w^3 = 0.4727 (U(1)-TRUE structural test; the lemma is group-blind), N grid points per link.
Reweights: McShane cones log alpha = Lam * min_j (c_j + d_1(x, p_j)) (every such function is Lam-Lipschitz in d_1 and
every Lam-Lipschitz function is a min of such cones), J = 6 cones, random search + hill climbing; plus structured starts
(antipodal 2-point bumps = the cap's extremiser, smoothed to the Lipschitz class).  HEURISTIC: maxima found are LOWER
bounds on the sup.  Usage: python3 -P lipschitz_cap.py"""
import numpy as np, time, resource, math, itertools
rng = np.random.default_rng(12)
q = 0.472729139
def kfun(t): return 1 + sum(2*q**(m*m)*np.cos(m*t) for m in range(1, 12))
tt = np.linspace(-np.pi, np.pi, 20001); kk = kfun(tt)
Lk = np.max(np.abs(np.gradient(np.log(kk), tt)))
R1 = kk.max()/kk.min()
def setup(n, N):
    g = 2*np.pi*np.arange(N)/N
    X = np.array(list(itertools.product(range(N), repeat=n)))
    th = g[X]                                        # states x links
    K = np.ones((len(X), len(X)))
    for a in range(n): K *= kfun(th[:, a][:, None] - th[:, a][None, :])
    return th, K
def dist1(th, p):                                    # L1 circle distance from all states to point p
    d = np.abs(th - p[None, :]); return np.minimum(d, 2*np.pi - d).sum(1)
def logw(th, P, C, Lam): return Lam*np.min(np.stack([C[j] + dist1(th, P[j]) for j in range(len(C))]), 0)
def rho(K, la, lb):
    a = np.exp(la - la.max()); b = np.exp(lb - lb.max()); Pm = a[:, None]*K*b[None, :]
    r = Pm.sum(1); c = Pm.sum(0); s = np.linalg.svd(Pm/np.sqrt(np.outer(r, c)), compute_uv=False); return s[1]/s[0]
def search(th, K, Lam, n, iters, J=6):
    best = (-1, None)
    starts = []
    # structured: two antipodal bumps (cap extremiser, smoothed) for alpha and beta
    P = np.array([np.zeros(n), np.full(n, np.pi)] + [rng.uniform(0, 2*np.pi, n) for _ in range(J-2)])
    C = np.array([0., 0.] + [10.]*(J-2)); starts.append((P.copy(), C.copy(), P.copy(), C.copy()))
    for _ in range(3):
        starts.append((rng.uniform(0, 2*np.pi, (J, n)), rng.uniform(0, 2, J), rng.uniform(0, 2*np.pi, (J, n)), rng.uniform(0, 2, J)))
    for Pa, Ca, Pb, Cb in starts:
        cur = rho(K, logw(th, Pa, Ca, Lam), logw(th, Pb, Cb, Lam)); eps = 0.8
        for it in range(iters):
            Pa2 = Pa + rng.normal(size=Pa.shape)*eps; Ca2 = Ca + rng.normal(size=Ca.shape)*eps
            Pb2 = Pb + rng.normal(size=Pb.shape)*eps; Cb2 = Cb + rng.normal(size=Cb.shape)*eps
            v = rho(K, logw(th, Pa2, Ca2, Lam), logw(th, Pb2, Cb2, Lam))
            if v > cur: Pa, Ca, Pb, Cb, cur = Pa2, Ca2, Pb2, Cb2, v
            elif it % 30 == 29: eps *= 0.75
        if cur > best[0]: best = (cur, None)
    return best[0]
t0 = time.process_time()
print(f"# U(1) per-link kinetic kernel q={q}: log-Lipschitz L_k={Lk:.4f}, R=k_max/k_min={R1:.3f}")
print(f"# no reweight (Haar): rho_max = q^1 normalised coefficient = {q:.4f} (any n, tensorisation)")
for n, N, iters in [(1, 64, 150), (2, 24, 150), (3, 12, 60)]:
    th, K = setup(n, N)
    capD = n*2*math.log(R1); cap = math.tanh(capD/4)
    for lamf in (1.0, 3.0):
        Lam = lamf*Lk
        r = search(th, K, Lam, n, iters)
        print(f"n={n} links (N={N}/link, {len(th)} states)  Lam={lamf:.0f}*L_k={Lam:.3f}:  max rho found={r:.4f}  "
              f"(rate -ln rho={-math.log(r):.4f})   Birkhoff cap tau={cap:.6f} (rate {-math.log(cap):.5f})", flush=True)
ru = resource.getrusage(resource.RUSAGE_SELF)
print(f"# cpu {time.process_time()-t0:.1f}s maxrss {ru.ru_maxrss/1024:.1f} MiB")
