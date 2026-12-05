"""(T0) Quantify the per-plaquette compression gap: M_t = (P4P3P2P1 + P1P2P3P4)/2 (P_e = P f_e P, the code's model) vs the exact compression
M_ex = P f1 f2 f3 f4 P (intermediate spins on shared links kept up to S', S' -> convergence).  Dense pair matrices, 2 extended links at a time.
NUMERIC (float).  Usage: mgap.py S' [npow]"""
import numpy as np, sys, time, json, os
H = '/workspace/ladder_wt/scripts/pinned_half_2026_11_30'; sys.path[:0] = [H + '/base/p2opp', H]
from rotor import Ymat, fcoef, basis
from network import apply2
from p2opp_net import P2
SP = int(sys.argv[1]); NPOW = int(sys.argv[2]) if len(sys.argv) > 2 else 40
S = 2; d = 14; D = len(basis(SP)[0]); t0 = t1 = np.pi / 2; w = 0.779
Y = {}
def Ym(t, a, b):
    if (t, a, b) not in Y: Y[t, a, b] = Ymat(SP, t, a, b).toarray()
    return Y[t, a, b]
def pair(tw, din, dout, T):
    """matrix of f-plaquette on (link i, link j): base f(z_i z_j^-1): sum_t c_t sum_ab Y_ab (x) Y_ab^T ; twisted (links 3,0 as (i,j)=(3,0)):
    sum_t c_t sum_ac ph Y_ac (x) Y_ac^T.  din/dout = (di, dj) leading-index slices."""
    Mx = np.zeros((dout[0] * dout[1], din[0] * din[1]), complex)
    for t in range(T + 1):
        ct = fcoef(t, w)
        for a in range(t + 1):
            for b in range(t + 1):
                ph = np.exp(1j * t1 * (2 * b - t)) * np.exp(1j * t0 * (2 * a - t)) if tw else 1.0
                A = Ym(t, a, b); Mx += ct * ph * np.kron(A[:dout[0], :din[0]], A.T[:dout[1], :din[1]])
    return Mx
T = min(S + SP, 2 * SP)
# exact compression, order: tw(3,0) -> f(2,3) -> f(1,2) -> f(0,1)
Ptw = pair(True, (d, d), (D, D), T)        # links (3,0): in 14x14 -> out DxD
P23 = pair(False, (d, D), (D, d), T)       # f(z2 z3^-1) on (2,3): link2 14->D, link3 D->14
P12 = pair(False, (d, D), (D, d), T)       # f(z1 z2^-1) on (1,2): link1 14->D, link2 D->14
P01 = pair(False, (D, D), (d, d), T)       # f(z0 z1^-1) on (0,1): link0 D->14, link1 D->14
def Mex(x):                                 # x (14,14,14,14) axes = links 0..3
    y = apply2(Ptw, x.reshape(d, d, d, d), 3, 0).reshape(D, d, d, D) if False else None
    y = np.moveaxis(x, (3, 0), (0, 1)).reshape(d * d, -1); y = (Ptw @ y).reshape(D, D, d, d); y = np.moveaxis(y, (0, 1), (3, 0))   # axes: 0:D 1:d 2:d 3:D
    z = np.moveaxis(y, (2, 3), (0, 1)).reshape(d * D, -1); z = (P23 @ z).reshape(D, d, D, d); z = np.moveaxis(z, (0, 1), (2, 3))  # 0:D 1:d 2:D 3:d
    u = np.moveaxis(z, (1, 2), (0, 1)).reshape(d * D, -1); u = (P12 @ u).reshape(D, d, D, d); u = np.moveaxis(u, (0, 1), (1, 2))  # 0:D 1:D 2:d 3:d
    v = np.moveaxis(u, (0, 1), (0, 1)).reshape(D * D, -1); v = (P01 @ v).reshape(d, d, d, d)
    return v
P = P2(S); P.setM(t0, t1)
kh = (w ** (P.net.diagK / 2))
Th = lambda x, M: kh * M(kh * x)
rng = np.random.default_rng(0)
out = dict(SP=SP)
if SP == S:                                  # sanity: exact-with-S'=S equals one ordering of the code's product -> compare with code M (sym)
    x = rng.normal(size=(d,) * 4) + 1j * rng.normal(size=(d,) * 4)
    yc = P.tw(P.base[0](P.base[1](P.base[2](x))))      # code ordering P1 P2 P3 P4? compare both
    out['check_vs_code_order'] = float(np.abs(Mex(x) - P.base[0](P.base[1](P.base[2](P.tw(x))))).max() / np.abs(Mex(x)).max())
    print(out, flush=True)
# power iterations (Perron of T_t and T_ex), start from Perron-ish positive vector
def power(M, v, n):
    lam = 0
    for i in range(n):
        y = Th(v, M); lam = np.vdot(v, y).real / np.vdot(v, v).real; v = y / np.linalg.norm(y)
    return lam, v
v0 = kh.copy().astype(complex); v0 /= np.linalg.norm(v0)
lt, ut = power(P.M, v0, NPOW); le, ue = power(Mex, ut, NPOW // 2)
y = Th(ut, Mex); rq = np.vdot(ut, y).real; res = np.linalg.norm(y - rq * ut)
dT = Th(ut, Mex) - Th(ut, P.M)
out.update(lam_t=lt, lam_ex=le, rayleigh_ex_at_ut=rq, resid_ex_at_ut=float(res), rel_dlam=(le - lt) / lt, overlap=float(abs(np.vdot(ut, ue))),
           dT_on_ut_rel=float(np.linalg.norm(dT) / lt))
# ||Kh (M_ex - M_t) Kh|| by power iteration on the Hermitian difference
v = rng.normal(size=(d,) * 4) + 0j; v /= np.linalg.norm(v); nrm = 0
for i in range(NPOW):
    y = Th(v, Mex) - Th(v, P.M); nrm = np.linalg.norm(y); v = y / nrm
out['norm_dT_rel'] = float(nrm / lt)
print(json.dumps(out, indent=1), flush=True)
np.save(f'mgap_u_SP{SP}.npy', np.stack([ut, ue]))
import resource; out["maxrss_MiB"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024; out["cpu_s"] = time.process_time()
json.dump(out, open(f"mgap_SP{SP}.json", "w"), indent=1); print("rss", out["maxrss_MiB"], "cpu", out["cpu_s"])
