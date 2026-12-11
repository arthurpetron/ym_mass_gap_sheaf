"""A26 = verify25.py plus an extra allowance EXTRA (env) added to allow.  A pass certifies lambda_min(G_b(psi) + L) > 0 on the window
for EVERY twist b with sup_psi ||G_b(psi) - G_a(psi)||_op <= EXTRA (Weyl): a twist-ball statement conditional on the twist-difference bound.
Original doc: A25 strict K-real verifier (rigorous*, float, no directed rounding) for a constant (D = 0) multiplier at an off-centre twist, same standard as
verify18b.py / reach21.py:  F(psi) = G'(psi) + L' in the K-real basis (real symmetric 2744), G'(psi) = sum_k w_k(psi) C_k (degree 4, build25.py).
  * Lam = sum_m m (||A_m|| + ||C_m||) (op norms, eigvalsh) x (1 + 1e-6) x LAMF   (LAMF = 1.05 for the stress test);
  * eig_err = 10 n eps max|ev|, used x 10;
  * rv = 1.001 ||P_V (U L' U^*)||_F (multiplier leakage into V);
  * delta_K = 18 * max_j ||K-odd part of G'(psi_j)||_F + n * asym_max (parts dropped by the K-real reduction; zero in exact arithmetic,
    since [K, P_V G_a] = 0 is proved; 18 bounds the Fourier/degree-4 amplification sum_k |w_k| * 2);
  * recon = max(1e-14 sum_k ||C_k||, n * max off-grid |G' - sum w_k C_k|);
  * Weyl walk: r = (lmin - 10 eig_err - allow) / Lam, step 1.5 r, contiguous cover required.
usage: verify25.py Lspec start up_to [down_to]     (env DATA25, BTAG, LAMF, TAG)"""
import numpy as np, sys, os, json, time, resource
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from common25 import *
spec, start, upto = sys.argv[1], float(sys.argv[2]), float(sys.argv[3]); downto = float(sys.argv[4]) if len(sys.argv) > 4 else None
RMIN = float(os.environ.get('RMIN', '1e-6')); LAMF = float(os.environ.get('LAMF', '1.0')); TAG = os.environ.get('TAG', 'v')
L = loadL(spec); rv = 1.001 * PV_fro(L); nk = BINFO['nk']
Lam = sum(m * (nk[m] + nk[4 + m]) for m in range(1, 5)) * (1 + 1e-6) * LAMF
delta = 18 * BINFO['K_leak_max_fro'] + n * BINFO['asym_max']; recon = max(1e-14 * sum(nk), n * max(BINFO['offgrid_abs']))
EXTRA = float(os.environ.get("EXTRA", "0")); allow = rv + delta + recon + EXTRA; print("EXTRA", EXTRA, 'Lam', Lam, 'rv', rv, 'delta', delta, 'recon', recon, flush=True)
Cs = [loadC(k) for k in range(9)]; Cs[0] += L; del L; res('loaded'); eps = np.finfo(float).eps; F = np.empty((n, n)); t0 = time.time()
def lmin(p):
    global F
    w = coefs(p); np.multiply(Cs[0], w[0], out=F)
    for k in range(1, 9): F += w[k] * Cs[k]
    ev = np.linalg.eigvalsh(F); return float(ev[0]), float(10 * n * eps * np.abs(ev).max())
pts = []
def walk(st, stop, sgn):
    ps = st; covered = st
    while True:
        lm, er = lmin(ps); r = (lm - 10 * er - allow) / Lam; pts.append(dict(psi=ps, lmin=lm, radius=r))
        if len(pts) % 25 == 0: print(len(pts), pts[-1], 'covered', covered, 'wall', round(time.time() - t0), flush=True)
        if r <= RMIN or sgn * (covered - ps) + r < 0: return covered, False      # r <= RMIN: Zeno accumulation at the reach end -> stop (reach = covered)
        covered = ps + sgn * r
        if sgn * (covered - stop) >= 0: return stop, True
        ps = ps + sgn * 1.5 * r
up, okU = walk(start, upto, 1); out = dict(spec=spec, start=start, LAMF=LAMF, EXTRA=EXTRA, Lam=Lam, rv=rv, delta=delta, recon=recon, up=up, up_complete=okU)
if downto is not None:
    dn, okD = walk(start, downto, -1); out.update(down=dn, down_complete=okD)
out.update(n_eval=len(pts), lmin_min=min(p['lmin'] for p in pts), min_radius=min(p['radius'] for p in pts), wall_s=time.time() - t0,
           pts_sample=pts[::max(1, len(pts) // 40)])
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024)
json.dump(out, open(os.path.join(HERE, f'verify26_{TAG}.json'), 'w'), indent=1); print('VERIFY26', {k: v for k, v in out.items() if k != 'pts_sample'}, flush=True); res('end')
