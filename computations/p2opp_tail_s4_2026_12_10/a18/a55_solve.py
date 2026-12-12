"""A55: single-psi K-real multiplier re-solve at an interior twist of the minimal triangle (NUMERIC search; witness re-checked by full eigvalsh = rigorous* (float) at the point).
G'(psi) = sum_k w_k(psi) C_k from build25 (env DATA25, BTAG; c = 0.715, cut + tau, exactly the edge pipeline).  L in V_perp, real symmetric in the K-real basis.
Step = the A41/A42 bottom-eigenspace trust-region ascent of node44.py (direction pool of P_V-projected bottom lifts, 24-dim spectral sub-solve, accept/double, reject/quarter).
usage: a55_solve.py PSI BUDGET_S OUTDIR WARM1[,WARM2,...]   WARM = c:NAME (data18 centre multiplier) | f:/abs/path.bin (raw K-real n x n).
The best warm start (largest lambda_min) is used.  Writes OUTDIR/L.bin (NOT committed) and OUTDIR/res.json (copied into a55 json by the chain)."""
import numpy as np, scipy.linalg as sl, sys, os, json, time, resource, glob
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from common25 import n, dd, rotor_parts, kreal, res, Gp, loadL, PV_fro
psi, budget, OUT, warms = float(sys.argv[1]), float(sys.argv[2]), sys.argv[3], sys.argv[4].split(',')
K = int(os.environ.get('K', '16')); Q = int(os.environ.get('Q', '2')); NPOOL = int(os.environ.get('NPOOL', '24')); os.makedirs(OUT, exist_ok=True); t00 = time.time()
def PVk(Yk):
    Mr, Mi = rotor_parts(Yk); Pr = dd.PVfull(Mr); del Mr; Pim = dd.PVfull(Mi); del Mi; Z, _ = kreal(Pr, Pim); del Pr, Pim; return 0.5 * (Z + Z.T)
def Qp(X): Pv = PVk(X); X = X - Pv; del Pv; return 0.5 * (X + X.T)
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def sv(p, A): np.ascontiguousarray(A, dtype=np.float64).tofile(p)
def getL(s): return loadL(s) if s.startswith('c:') else ld(s[2:])
G = Gp(psi); G = 0.5 * (G + G.T)
def l1(Lc): return float(sl.eigh(G + Lc, eigvals_only=True, subset_by_index=[0, 0], driver='evr', check_finite=False)[0])
wv = {}
for s in warms:
    try: wv[s] = l1(getL(s))
    except Exception as e: wv[s] = None; print('warm fail', s, e, flush=True)
print('warms', json.dumps(wv), flush=True)
best = max((s for s in wv if wv[s] is not None), key=lambda s: wv[s]); L = getL(best); L = 0.5 * (L + L.T)
out = dict(psi=psi, n=n, K=K, Q=Q, NPOOL=NPOOL, budget_s=budget, warm_values=wv, warm=best, lmin_G_alone=l1(np.zeros((n, n))))
def eig(Lc):
    S = G + Lc; ev, V = sl.eigh(S, subset_by_index=[0, K - 1], driver='evr', overwrite_a=True, check_finite=False); del S; return ev, V
def solve(C, ev, r, iters=800):
    nd = len(C); beta = np.zeros(nd); bestb = (float(ev[0]), beta.copy())
    for it in range(iters):
        A = np.diag(ev).copy()
        for dI in range(nd): A += beta[dI] * C[dI]
        w, U = np.linalg.eigh(A); f = w[0]
        if f > bestb[0]: bestb = (float(f), beta.copy())
        mu = max(1e-12, 0.05 * (w[min(3, len(w) - 1)] - f) + 1e-10); wt = np.exp(-(w - f) / mu); wt[wt < 1e-8] = 0; wt /= wt.sum()
        g = np.array([sum(wt[i] * float(U[:, i] @ C[dI] @ U[:, i]) for i in range(len(w)) if wt[i] > 0) for dI in range(nd)])
        gn = np.linalg.norm(g)
        if gn == 0: break
        eta = r * 0.1 * (1 - it / iters) + r * 1e-3; beta = beta + eta * g / gn; bn = np.linalg.norm(beta)
        if bn > r: beta *= r / bn
    return bestb
t_s = time.time(); ev, V = eig(L); t_eig = time.time() - t_s; f = float(ev[0]); out['init_lmin'] = f; print('init', f, flush=True); sv(f'{OUT}/L.bin', L)
for f_ in glob.glob(f'{OUT}/B*.bin'): os.remove(f_)
r = float(os.environ.get('R0', '1e-5')); hist = []; nacc = 0; pool = []; nb = 0
def left(): return budget - (time.time() - t00)
while left() > 2 * t_eig + 15 and r > 1e-12:
    t_s = time.time(); w_ = np.maximum(ev[-1] - ev, 0.0); w_ /= max(w_.max(), 1e-300)
    seeds = [(V * w_) @ V.T] + [np.outer(V[:, a], V[:, a]) for a in range(Q - 1)]
    for X in seeds:
        B = Qp(X); B /= np.linalg.norm(B); fn = f'{OUT}/B{nb}.bin'; nb += 1; sv(fn, B); pool.append(fn); del B
    while len(pool) > NPOOL: os.remove(pool.pop(0))
    C = []
    for fn in pool: B = ld(fn); C.append(V.T @ (B @ V)); del B
    while left() > t_eig + 10:
        pf, beta = solve(C, ev, r); dL = np.zeros((n, n))
        for dI, fn in enumerate(pool):
            if beta[dI] != 0: dL += beta[dI] * ld(fn)
        Ln = L + 0.5 * (dL + dL.T); del dL; evn, Vn = eig(Ln); fn_ = float(evn[0])
        rec = dict(r=r, pred=pf, exact=fn_, wall=round(time.time() - t00, 1)); hist.append(rec); print('trial', json.dumps(rec), flush=True)
        if fn_ > f:
            L, ev, V, f = Ln, evn, Vn, fn_; r *= 2; nacc += 1; sv(f'{OUT}/L.bin', L); break
        del Ln, evn, Vn; r /= 4
        if r < 1e-12: break
out.update(trials=len(hist), accepted=nacc, final_model_lmin=f, hist_tail=hist[-6:])
for f_ in glob.glob(f'{OUT}/B*.bin'): os.remove(f_)
del V; Lk = ld(f'{OUT}/L.bin'); o = dict(L_PV_fro=PV_fro(Lk), L_sym=float(np.abs(Lk - Lk.T).max()), L_fro=float(np.linalg.norm(Lk)))
e = np.linalg.eigvalsh(G + Lk); o['lmin_full'] = float(e[0]); o['low5'] = [float(x) for x in e[:5]]; o['n_eigs'] = int(len(e)); out['recheck'] = o
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(f'{OUT}/res.json', 'w'), indent=1); print('RECHECK', json.dumps(o), flush=True); res('end')
