"""A44 driver (copy of node42.py, A42; only changes: scratch /tmp/ym35/node44/j<j>, output node44_j<j>.json, node-matrix table extended to k = 0..8 so even-j top-ups on [5pi/8, pi] work).
A42 driver: DECOUPLED single-node primal trust-region ascent at the odd MIDPOINTS t_j = j pi/16 (j = 1, 3, 5, 7, 9) of the t1 = 0 edge
(S = 2, c0 = 0.715, psi = pi/2, psi-independent by Thm J; K-real basis n = 2744).  usage: node42.py j budget_s -> node42_j<j>.json.
Identical step to node41.py (A41; bottom-eigenspace trust region with a direction pool) except:
 * G'_j = /tmp/ym35/grid16/G<j>.bin (chain42a.sh: texb22 -> build25 -> mkG40, exactly the A40 pipeline);
 * WARM START = average of the two certified A41 neighbours: L_j^0 = (L^{A41}_{(j-1)/2} + L^{A41}_{(j+1)/2}) / 2 (/tmp/ym35/node41/k*/L.bin; in V_perp since
   V_perp is linear).  init_lmin = lmin(G'_j + L_j^0) is recorded FIRST: it tests the Decoupled Chord Theorem's midpoint prediction
   lmin(G'_j + L_j^0) >= (m_a + m_b)/2 - ||G'_j - (G'_a + G'_b)/2||_op  (concavity of lmin + Weyl; the defect is measured in mesh42.py).
EVEN j (A42 sec. 2b, top-up): the A41 node k = j/2 itself (G' = the A40/A41 node matrix), warm start = its own certified A41 witness L^{A41}_{j/2}
(continuation of the A41 ascent, independent of the A42 midpoints).  Re-check from disk: full eigvalsh(G'_j + L_j), ||P_V L_j||_F, symmetry, ||L_j||_op.  Scratch /tmp/ym35/node42/j<j>/ (pool deleted; L.bin kept). Nothing binary is committed."""
import numpy as np, scipy.linalg as sl, sys, os, json, time, resource, glob
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.setdefault('DATA25', os.path.join(HERE, 'data27', 'kc00')); os.environ.setdefault('BTAG', 'kc00')
from common25 import n, dd, rotor_parts, kreal, res
j, budget = int(sys.argv[1]), float(sys.argv[2]); K = int(os.environ.get('K', '16')); Q = int(os.environ.get('Q', '2')); NPOOL = int(os.environ.get('NPOOL', '24'))
SCR = '/tmp/ym35'; OUT = f'{SCR}/node44/j{j}'; os.makedirs(OUT, exist_ok=True); t00 = time.time(); tk = j * np.pi / 16; ka, kb = ((j - 1) // 2, (j + 1) // 2) if j % 2 else (j // 2, j // 2)
GK = {0: f'{SCR}/G0.bin', 1: f'{SCR}/grid8/G1.bin', 2: f'{SCR}/G1.bin', 3: f'{SCR}/grid8/G3.bin', 4: f'{SCR}/G2.bin', 5: f'{SCR}/grid8/G5.bin', 6: f'{SCR}/grid8/G6.bin', 7: f'{SCR}/grid8/G7.bin', 8: f'{SCR}/G3.bin'}
GJ = f'{SCR}/grid16/G{j}.bin' if j % 2 else GK[j // 2]
def PVk(Yk):
    Mr, Mi = rotor_parts(Yk); Pr = dd.PVfull(Mr); del Mr; Pim = dd.PVfull(Mi); del Mi; Z, _ = kreal(Pr, Pim); del Pr, Pim; return 0.5 * (Z + Z.T)
def Qp(X): Pv = PVk(X); X = X - Pv; del Pv; return 0.5 * (X + X.T)
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def sv(p, A): np.ascontiguousarray(A, dtype=np.float64).tofile(p)
for f_ in glob.glob(f'{OUT}/B*.bin'): os.remove(f_)
L = ld(f'{SCR}/node41/k{ka}/L.bin')
if kb != ka: L += ld(f'{SCR}/node41/k{kb}/L.bin'); L *= 0.5
L = 0.5 * (L + L.T); G = ld(GJ)
ma = json.load(open(os.path.join(HERE, f'node41_k{ka}.json')))['recheck']['lmin_full']; mb = json.load(open(os.path.join(HERE, f'node41_k{kb}.json')))['recheck']['lmin_full']
out = dict(j=j, t0=tk, psi=np.pi / 2, c0=0.715, n=n, K=K, Q=Q, NPOOL=NPOOL, budget_s=budget, warm=(f'(L41_k{ka} + L41_k{kb})/2' if kb != ka else f'L41_k{ka} (own A41 witness; top-up)'), neighbours=[ka, kb], m_neighbours=[ma, mb])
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
print('init', j, f, 'eig s', round(t_eig, 2), flush=True); res('init'); sv(f'{OUT}/L.bin', L)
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
out['recheck'] = o; print('RECHECK', json.dumps(o), flush=True); res('recheck')
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, total_wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, f'node44_j{j}.json'), 'w'), indent=1); print('DONE', flush=True); res('end')
