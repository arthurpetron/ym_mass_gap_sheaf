"""A12 item 4: rigorous (arb, python-flint) log-Lipschitz constants L_S = sup_{theta in [0,pi]} |d/dtheta log k_S(theta)| for the
truncated heat kernels k_S = sum_{s<=S} (s+1) w^{s(s+2)} U_s(cos theta), w = 0.779, and for the full kernel (s <= 30 + tail ball, as rig_epsl1.py).
theta = geodesic distance on S^3 = SU(2); d/dtheta k = -sin(theta) K_x.  Also certifies min k_S > 0 (needed by Lemma P).
Usage: rig_Lk.py NCELLS"""
from flint import arb, ctx
import json, sys, time, resource
ctx.prec = 110; t0 = time.time()
w = arb(779) / 1000; SM = 30; PI = arb.pi(); N = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
coef = [(s + 1) * w ** (s * (s + 2)) for s in range(SM + 1)]
tailK = arb(0, (sum(arb((s + 1) ** 6) * w ** (s * (s + 2)) for s in range(SM + 1, SM + 60)) * 4).upper())
def series(x, S):
    U0, U1 = x * 0 + 1, 2 * x; D0, D1 = x * 0, x * 0 + 2
    K = coef[0] * U0 + (coef[1] * U1 if S >= 1 else 0); Kx = (coef[1] * D1 if S >= 1 else x * 0)
    for s in range(2, min(S, SM) + 1):
        U2 = 2 * x * U1 - U0; D2 = 2 * U1 + 2 * x * D1 - D0
        K += coef[s] * U2; Kx += coef[s] * D2; U0, U1, D0, D1 = U1, U2, D1, D2
    if S >= SM: K += tailK; Kx += tailK
    return K, Kx
out = {}
for S in (2, 3, 4, SM):
    L = 0.0; kmin = 1e9; arg = None
    for i in range(N):
        th = (PI * (2 * i + 1) / (2 * N)) + arb(0, (PI / (2 * N)).upper()); x = th.cos()
        K, Kx = series(x, S)
        if not K.lower() > 0: L = float('inf'); kmin = min(kmin, float(K.lower())); continue
        kmin = min(kmin, float(K.lower())); r = abs(th.sin() * Kx / K); u = float(r.upper())
        if u > L: L = u; arg = float(th.mid())
    out['S=%d' % S if S < SM else 'full'] = dict(L_upper=L, argmax_theta=arg, k_min_lower=kmin)
    print(S, out['S=%d' % S if S < SM else 'full'], 't=%.1fs' % (time.time() - t0), flush=True)
r = resource.getrusage(resource.RUSAGE_SELF); out.update(N=N, prec=110, w='0.779', cpu_s=r.ru_utime, maxrss_MiB=r.ru_maxrss / 1024)
json.dump(out, open(sys.argv[0].replace('.py', '.json'), 'w'), indent=1); print(json.dumps(out))
