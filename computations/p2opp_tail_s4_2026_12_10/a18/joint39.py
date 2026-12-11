"""A39 driver: PRIMAL worst-twist ascent (degenerate-subspace max-min trust-region step) on the psi-independent edge t1 = 0,
t0 in {0, pi/4, pi/2, pi}, S = 2, c0 = 0.715, psi = pi/2 (psi-independent by Thm J), K-real basis n = 2744.   usage: joint39.py P budget_s
Family L(t0) = sum_{m<P} L_m cos(m t0), L_m in V_perp.  Warm start: SRC/Lbest{m}.bin (missing m -> 0).  Output scratch /tmp/ym35/a39p<P>.
Why not ADMM: A38's resume had rho pinned at its cap 0.025 while rp/rd = 27-31 (balance asks for 2x every 5 it), Y_lmin ~ -1.2e-4, so the LS
primal extraction L = -(Phi^T Phi)^{-1} Phi^T (I-P_V)(G + rho U) moved mass between t0 = 0 and pi/4 every check (see-saw), far from the optimum.
Step (each iteration): bottom-K eigenpairs (ev_j, V_j) of S_j = G_j + L(t_j); directions B_{i,a} = Qp(v_a v_a^T)/||.||_F (twist i, a < Q);
k x k compressions C_{j,(i,a)} = V_j^T B_{i,a} V_j;  model f(beta) = min_j lmin(diag(ev_j) + sum_{d,m} beta_{d,m} Phi_jm C_{j,d}) (concave),
maximised over ||beta||_2 <= r by projected super-gradient ascent; exact trial L_m += sum_d beta_{d,m} B_d, accept iff exact min_j lmin rises
(r *= 2) else r /= 4.  Any L_m in V_perp gives a valid lower bound; validity is re-checked from disk at the end.  Nothing binary is committed."""
import numpy as np, scipy.linalg as sl, sys, os, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.setdefault('DATA25', os.path.join(HERE, 'data27', 'kc00')); os.environ.setdefault('BTAG', 'kc00')
from common25 import n, dd, rotor_parts, kreal, res
P, budget = int(sys.argv[1]), float(sys.argv[2]); SRC = os.environ['SRC']; K = int(os.environ.get('K', '10')); Q = int(os.environ.get('Q', '2'))
TW = [0.0, np.pi / 4, np.pi / 2, np.pi]; SCR = '/tmp/ym35'; OUT = f'{SCR}/a39p{P}'; os.makedirs(OUT, exist_ok=True); t00 = time.time()
Phi = np.array([[np.cos(m * t) for m in range(P)] for t in TW]); Phi[np.abs(Phi) < 1e-15] = 0.0
def PVk(Yk):
    Mr, Mi = rotor_parts(Yk); Pr = dd.PVfull(Mr); del Mr; Pim = dd.PVfull(Mi); del Mi; Z, _ = kreal(Pr, Pim); del Pr, Pim; return 0.5 * (Z + Z.T)
def Qp(X): Pv = PVk(X); X = X - Pv; del Pv; return 0.5 * (X + X.T)
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def sv(p, A): np.ascontiguousarray(A, dtype=np.float64).tofile(p)
L = [ld(f'{SRC}/Lbest{m}.bin') if os.path.exists(f'{SRC}/Lbest{m}.bin') else np.zeros((n, n)) for m in range(P)]
out = dict(P=P, twists=TW, psi=np.pi / 2, c0=0.715, n=n, K=K, Q=Q, src=SRC, Phi=Phi.tolist(), warm_from=[os.path.exists(f'{SRC}/Lbest{m}.bin') for m in range(P)])
def S_of(j, Ls):
    S = ld(f'{SCR}/G{j}.bin')
    for m in range(P):
        if Phi[j, m] != 0: S += Phi[j, m] * Ls[m]
    return S
def eigs(Ls):
    E = []
    for j in range(4):
        S = S_of(j, Ls); ev, V = sl.eigh(S, subset_by_index=[0, K - 1], driver='evr', overwrite_a=True, check_finite=False); del S; E.append((ev, V))
    return E
def model(beta, C, E):
    lm, us = [], []
    for j in range(4):
        A = np.diag(E[j][0]).copy()
        for dI in range(len(C[j])): A += (beta[dI] @ Phi[j]) * C[j][dI]
        w, U = np.linalg.eigh(A); lm.append(w[0]); us.append(U[:, 0])
    return lm, us
def solve(C, E, r, iters=1500, mu=None):
    nd = len(C[0]); beta = np.zeros((nd, P)); best = (min(e[0][0] for e in E), beta.copy())
    for it in range(iters):
        lm, us = model(beta, C, E); f = min(lm)
        if f > best[0]: best = (f, beta.copy())
        mu_ = max(1e-12, 0.2 * (max(lm) - f) + 1e-10)  # soft-min weights over near-binding twists
        wj = np.exp(-(np.array(lm) - f) / mu_); wj /= wj.sum()
        g = np.zeros_like(beta)
        for j in range(4):
            if wj[j] < 1e-6: continue
            for dI in range(nd): g[dI] += wj[j] * float(us[j] @ C[j][dI] @ us[j]) * Phi[j]
        gn = np.linalg.norm(g)
        if gn == 0: break
        eta = r * 0.1 * (1 - it / iters) + r * 1e-3; beta = beta + eta * g / gn; bn = np.linalg.norm(beta)
        if bn > r: beta *= r / bn
    return best
RO = os.environ.get('RECHECK_ONLY') == '1'   # A39 p = 4 first run hit the 1 GiB cap in the re-check (L and Lb both resident); re-check-only rerun
if RO: out['recheck_only_rerun'] = True; L = None
t_s = time.time(); E = eigs(L) if not RO else [(np.array([np.nan]), None)] * 4; t_eig = time.time() - t_s; f = min(e[0][0] for e in E)
out['init_lmin_by_twist'] = [float(e[0][0]) for e in E]; out['t_eigs4_s'] = t_eig; print('init', out['init_lmin_by_twist'], 'eigs4 s', round(t_eig, 1), flush=True); res('init')
r = float(os.environ.get('R0', '2e-6')); hist = []; best_f = f; nacc = 0
if not RO:
    for m in range(P): sv(f'{OUT}/Lbest{m}.bin', L[m])
while not RO and time.time() - t00 < budget - 1.5 * t_eig - 30:
    t_s = time.time(); C = [[] for _ in range(4)]; dirs = []
    for i in range(4):
        ev, V = E[i]
        for a in range(Q):
            B = Qp(np.outer(V[:, a], V[:, a])); B /= np.linalg.norm(B); fn = f'{OUT}/B{len(dirs)}.bin'; sv(fn, B); dirs.append(fn)
            for j in range(4): Vj = E[j][1]; C[j].append(Vj.T @ (B @ Vj))
            del B
    t_dir = time.time() - t_s
    while True:
        pf, beta = solve(C, E, r)
        Ln = L                                   # in place (memory); rejected trials reload the exact accepted L from disk
        for dI, fn in enumerate(dirs):
            if np.any(beta[dI] != 0):
                B = ld(fn)
                for m in range(P): Ln[m] += beta[dI, m] * B
                del B
        for m in range(P): Ln[m] = 0.5 * (Ln[m] + Ln[m].T)
        En = eigs(Ln); fn_ = min(e[0][0] for e in En)
        rec = dict(r=r, pred=pf, exact=float(fn_), by_twist=[float(e[0][0]) for e in En], beta_norm=float(np.linalg.norm(beta)), t_dir=t_dir, wall=time.time() - t00)
        hist.append(rec); print('trial', json.dumps(rec), flush=True)
        if fn_ > f:
            L, E, f = Ln, En, fn_; r *= 2; nacc += 1
            for m in range(P): sv(f'{OUT}/Lbest{m}.bin', L[m])
            break
        del En; L = [ld(f'{OUT}/Lbest{m}.bin') for m in range(P)]; Ln = None; r /= 4
        if time.time() - t00 > budget - 1.5 * t_eig - 30 or r < 1e-12: break
    if r < 1e-12: break
if RO:
    prev = json.load(open(os.path.join(HERE, f'joint39_p{P}_loop.json'))) if os.path.exists(os.path.join(HERE, f'joint39_p{P}_loop.json')) else {}
    out.update({k: v for k, v in prev.items() if k in ('trials', 'accepted', 'final_model_lmin', 'init_lmin_by_twist', 't_eigs4_s')})
else: out.update(trials=hist, accepted=nacc, final_model_lmin=float(f))
del L, E; res('loop')
# ---------------- re-check from disk ----------------
o = dict(L_PV_fro=[], L_sym=[], L_op=[], L_fro=[], lmin_full=[])
for m in range(P):     # one L_m resident at a time
    Lm = ld(f'{OUT}/Lbest{m}.bin'); o['L_PV_fro'].append(float(np.linalg.norm(PVk(Lm)))); o['L_sym'].append(float(np.abs(Lm - Lm.T).max()))
    e = np.linalg.eigvalsh(Lm); o['L_op'].append(float(max(abs(e[0]), abs(e[-1])))); o['L_fro'].append(float(np.linalg.norm(Lm))); del e, Lm
for j in range(4):
    S = ld(f'{SCR}/G{j}.bin')
    for m in range(P):
        if Phi[j, m] != 0: S += Phi[j, m] * ld(f'{OUT}/Lbest{m}.bin')
    o['lmin_full'].append(float(np.linalg.eigvalsh(S)[0])); del S
o['primal_full'] = min(o['lmin_full'])
o['Lp_op_bound'] = sum(m * o['L_op'][m] for m in range(P)); o['Lpp_op_bound'] = sum(m * m * o['L_op'][m] for m in range(P))
out['recheck'] = o; print('RECHECK', json.dumps(o), flush=True); res('recheck')
if os.environ.get('DUAL') == '1':   # A38 p = 3 dual certificate from disk: Yf = (Ybest + delta I)/Tr, Yf_j >= 0, (I - P_V) sum_j Phi_jm Yf_j = 0
    dl = float(json.load(open(os.path.join(HERE, 'joint38_p3.json')))['best_dual']['delta']); YD = f'{SCR}/p3'
    tr = sum(float(np.trace(ld(f'{YD}/Ybest{j}.bin'))) for j in range(4)) + 4 * n * dl; num = 0.0; ylm = []; qres = []
    for m in range(P):
        Acc = None
        for j in range(4):
            Y = ld(f'{YD}/Ybest{j}.bin'); Y[np.diag_indices(n)] += dl; Y /= tr
            if m == 0: ylm.append(float(np.linalg.eigvalsh(Y)[0])); num += float(np.sum(Y * ld(f'{SCR}/G{j}.bin')))
            Acc = Phi[j, m] * Y if Acc is None else Acc + Phi[j, m] * Y; del Y
        qres.append(float(np.linalg.norm(Acc - PVk(Acc)))); del Acc
    out['dual'] = dict(delta=dl, Yf_lmins=ylm, Yf_lmin=min(ylm), Vperp_leak_fro=qres, dual_upper=num); print('DUAL', json.dumps(out['dual']), flush=True)
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, total_wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, f'joint39_p{P}.json'), 'w'), indent=1); print('DONE', flush=True); res('end')
