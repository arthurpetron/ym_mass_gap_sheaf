"""A110 (copy of a109_node.py; ONLY change: scratch dir from env NODEDIR, so the A109 witness is not overwritten).
A109 (copy of node41.py, A41): rebuild of the E0 = (3pi/4, 0) node witness after the /tmp wipe.  Changes vs node41.py ONLY: G read from env GPATH (fresh mkG40 rebuild),
warm start = best of the candidate witnesses in env WARM (comma list of surviving V_perp witnesses on disk, chosen by exact bottom eigenvalue) instead of the wiped A40 p = 4 family,
scratch /tmp/ym35/a109/node, output a109_node.json.  Same ascent, same re-check (full eigvalsh).
A41 driver: DECOUPLED single-node primal trust-region ascent on the psi-independent edge t1 = 0 (S = 2, c0 = 0.715, psi = pi/2,
psi-independent by Thm J; K-real basis n = 2744).  One node t_k = k pi/8 per run; usage: node41.py k budget_s  -> node41_k<k>.json.
By the Decoupled Piecewise-Linear Chord Theorem (A41 sec. 1, proved) the node witnesses L_k in V_perp are COMPLETELY independent: the chord
bound needs only lmin(G'_k + L_k) >= m_k at each node and the chord remainder of G' (L cancels), no bound on ||L_{k+1} - L_k||.
Warm start: L_k^0 = sum_{m<4} cos(m t_k) L_m^{A40,p=4} (/tmp/ym35/a40p4/Lbest{m}.bin; in V_perp since V_perp is a linear subspace).
Step = joint39/joint40 bottom-eigenspace trust-region step for one node, with a direction POOL: each round adds Q new directions
B = Qp(X)/||X||_F for X = V diag(w) V^T (w_a = ev_{K-1} - ev_a: cluster-weighted lift of the whole bottom-K cluster) and X = v_a v_a^T (a < Q-1) to a pool (on disk, <= NPOOL, oldest dropped); compressions C_d = V^T B_d V (K x K);
model f(beta) = lmin(diag(ev) + sum_d beta_d C_d) (concave) maximised over ||beta|| <= r by projected soft-min super-gradient ascent;
exact trial accepted iff exact lmin rises (r *= 2) else r /= 4.  Re-check from disk: full eigvalsh(G'_k + L_k), ||P_V L_k||_F, symmetry, ||L_k||_op.
Scratch /tmp/ym35/node41/k<k>/ (pool B*.bin deleted at the end; witness L.bin kept).  Nothing binary is committed."""
import numpy as np, scipy.linalg as sl, sys, os, json, time, resource, glob
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.setdefault('DATA25', os.path.join(HERE, 'data27', 'kc00')); os.environ.setdefault('BTAG', 'kc00')
from common25 import n, dd, rotor_parts, kreal, res
k, budget = int(sys.argv[1]), float(sys.argv[2]); K = int(os.environ.get('K', '16')); Q = int(os.environ.get('Q', '2')); NPOOL = int(os.environ.get('NPOOL', '24'))
SCR = '/tmp/ym35'; OUT = os.environ['NODEDIR']; os.makedirs(OUT, exist_ok=True); t00 = time.time(); tk = k * np.pi / 8
GP = {0: f'{SCR}/G0.bin', 2: f'{SCR}/G1.bin', 4: f'{SCR}/G2.bin', 8: f'{SCR}/G3.bin'}; GP.update({j: f'{SCR}/grid8/G{j}.bin' for j in (1, 3, 5, 6, 7)})
SRC = os.environ.get('SRC', f'{SCR}/a40p4'); P0 = 4
def PVk(Yk):
    Mr, Mi = rotor_parts(Yk); Pr = dd.PVfull(Mr); del Mr; Pim = dd.PVfull(Mi); del Mi; Z, _ = kreal(Pr, Pim); del Pr, Pim; return 0.5 * (Z + Z.T)
def Qp(X): Pv = PVk(X); X = X - Pv; del Pv; return 0.5 * (X + X.T)
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def sv(p, A): np.ascontiguousarray(A, dtype=np.float64).tofile(p)
for f_ in glob.glob(f'{OUT}/B*.bin'): os.remove(f_)
G = ld(os.environ['GPATH']); cw = []; cand = {}
for p_ in [x for x in os.environ.get('WARM', '').split(',') if x]:
    Lc_ = ld(p_); Lc_ = 0.5 * (Lc_ + Lc_.T); S_ = G + Lc_; cand[p_] = float(sl.eigh(S_, subset_by_index=[0, 0], eigvals_only=True, check_finite=False)[0]); del S_, Lc_; print('cand', p_, cand[p_], flush=True)
S_ = G.copy(); cand['zero'] = float(sl.eigh(S_, subset_by_index=[0, 0], eigvals_only=True, check_finite=False)[0]); del S_; print('cand zero', cand['zero'], flush=True)
best_ = max(cand, key=cand.get); L = np.zeros((n, n)) if best_ == 'zero' else ld(best_); L = 0.5 * (L + L.T)
out = dict(k=k, t0=tk, psi=np.pi / 2, c0=0.715, n=n, K=K, Q=Q, NPOOL=NPOOL, budget_s=budget, warm=best_, warm_candidates=cand, GPATH=os.environ['GPATH'])
def eig(Lc):
    S = G + Lc; ev, V = sl.eigh(S, subset_by_index=[0, K - 1], driver='evr', overwrite_a=True, check_finite=False); del S; return ev, V
def solve(C, ev, r, iters=800):
    nd = len(C); beta = np.zeros(nd); best = (float(ev[0]), beta.copy())
    for it in range(iters):
        A = np.diag(ev).copy()
        for dI in range(nd): A += beta[dI] * C[dI]
        w, U = np.linalg.eigh(A); f = w[0]
        if f > best[0]: best = (float(f), beta.copy())
        mu = max(1e-12, 0.05 * (w[min(3, len(w) - 1)] - f) + 1e-10); wt = np.exp(-(w - f) / mu); wt[wt < 1e-8] = 0; wt /= wt.sum()
        g = np.array([sum(wt[i] * float(U[:, i] @ C[dI] @ U[:, i]) for i in range(len(w)) if wt[i] > 0) for dI in range(nd)])
        gn = np.linalg.norm(g)
        if gn == 0: break
        eta = r * 0.1 * (1 - it / iters) + r * 1e-3; beta = beta + eta * g / gn; bn = np.linalg.norm(beta)
        if bn > r: beta *= r / bn
    return best
t_s = time.time(); ev, V = eig(L); t_eig = time.time() - t_s; f = float(ev[0]); out['init_lmin'] = f; out['t_eig_s'] = t_eig
print('init', k, f, 'eig s', round(t_eig, 2), flush=True); res('init'); sv(f'{OUT}/L.bin', L)
r = float(os.environ.get('R0', '4e-6')); hist = []; nacc = 0; pool = []; nb = 0
def left(): return budget - (time.time() - t00)
while left() > 2 * t_eig + 15 and r > 1e-12:
    t_s = time.time()
    wv = np.maximum(ev[-1] - ev, 0.0); wv /= max(wv.max(), 1e-300)
    seeds = [(V * wv) @ V.T] + [np.outer(V[:, a], V[:, a]) for a in range(Q - 1)]   # cluster-weighted lift + bottom rank-1 seeds
    for X in seeds:
        B = Qp(X); B /= np.linalg.norm(B); fn = f'{OUT}/B{nb}.bin'; nb += 1; sv(fn, B); pool.append(fn); del B
    del seeds, X
    while len(pool) > NPOOL: os.remove(pool.pop(0))
    C = []
    for fn in pool: B = ld(fn); C.append(V.T @ (B @ V)); del B
    t_dir = time.time() - t_s
    while left() > t_eig + 10:
        pf, beta = solve(C, ev, r); dL = np.zeros((n, n))
        for dI, fn in enumerate(pool):
            if beta[dI] != 0: dL += beta[dI] * ld(fn)
        Ln = L + 0.5 * (dL + dL.T); del dL
        evn, Vn = eig(Ln); fn_ = float(evn[0])
        rec = dict(r=r, pred=pf, exact=fn_, npool=len(pool), beta_norm=float(np.linalg.norm(beta)), t_dir=t_dir, wall=time.time() - t00); hist.append(rec)
        print('trial', json.dumps(rec), flush=True)
        if fn_ > f:
            L, ev, V, f = Ln, evn, Vn, fn_; r *= 2; nacc += 1; sv(f'{OUT}/L.bin', L); break
        del Ln, evn, Vn; r /= 4
        if r < 1e-12: break
out.update(trials=hist, accepted=nacc, final_model_lmin=f, n_dirs_made=nb)
for f_ in glob.glob(f'{OUT}/B*.bin'): os.remove(f_)
del L, V; import gc; gc.collect(); res('loop')
# ---------------- re-check from disk ----------------
Lk = ld(f'{OUT}/L.bin'); o = dict(L_PV_fro=float(np.linalg.norm(PVk(Lk))), L_sym=float(np.abs(Lk - Lk.T).max()))
e = np.linalg.eigvalsh(Lk); o['L_op'] = float(max(abs(e[0]), abs(e[-1]))); o['L_fro'] = float(np.linalg.norm(Lk)); del e
S = G + Lk; del Lk; o['G_sym'] = float(np.abs(G - G.T).max()); e = np.linalg.eigvalsh(S); del S
o['lmin_full'] = float(e[0]); o['low5'] = [float(x) for x in e[:5]]; o['n_eigs'] = int(len(e)); del e
o['lmin_G_alone_note'] = 'G-alone lmin from eval40_a39p3.json'
out['recheck'] = o; print('RECHECK', json.dumps(o), flush=True); res('recheck')
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, total_wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, os.environ.get('OUTJ', 'a109_node.json')), 'w'), indent=1); print('DONE', flush=True); res('end')
