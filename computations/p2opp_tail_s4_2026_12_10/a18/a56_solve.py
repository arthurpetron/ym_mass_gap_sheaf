"""A56: converged K-real multiplier search at an interior point of Delta* (NUMERIC witness search; every reported L is re-checked by FULL eigvalsh = rigorous* (float) pointwise).
Upgrades over a55_solve.py: (i) multi-psi objective  max_L min_{psi in PSIS} lambda_min(G'(psi) + L)  (single psi = one entry);
(ii) richer direction pool per round: softmax-weighted bottom projector + Q individual bottom lifts v_a v_a^T + NPAIR pair lifts (v_a v_b^T + v_b v_a^T), all P_V-projected (Qp);
(iii) larger spectral window K; (iv) inner model = max_beta min_psi lambda_min(diag(ev_psi) + sum_d beta_d C_{psi,d}) (smoothed softmin ascent);
(v) after each accepted step a momentum probe L + MOM*(L - L_prev) (one extra eig per psi, accepted only if it increases the exact objective).
usage: a56_solve.py PSIS(comma) BUDGET_S OUTDIR WARM1[,WARM2..]  (WARM = c:NAME | f:/abs/L.bin).  Writes OUTDIR/L.bin (NOT committed) and OUTDIR/res.json."""
import numpy as np, scipy.linalg as sl, sys, os, json, time, resource, glob
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from common25 import n, dd, rotor_parts, kreal, res, Gp, loadL, PV_fro
psis = [float(x) for x in sys.argv[1].split(',')]; budget = float(sys.argv[2]); OUT = sys.argv[3]; warms = sys.argv[4].split(',')
K = int(os.environ.get('K', '32')); Q = int(os.environ.get('Q', '6')); NPAIR = int(os.environ.get('NPAIR', '4')); NPOOL = int(os.environ.get('NPOOL', '48'))
MOM = float(os.environ.get('MOM', '0.6')); os.makedirs(OUT, exist_ok=True); t00 = time.time(); NP = len(psis)
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def sv(p, A): np.ascontiguousarray(A, dtype=np.float64).tofile(p)
for i, p in enumerate(psis):
    G = Gp(p); sv(f'{OUT}/G{i}.bin', 0.5 * (G + G.T)); del G
def PVk(Yk):
    Mr, Mi = rotor_parts(Yk); Pr = dd.PVfull(Mr); del Mr; Pim = dd.PVfull(Mi); del Mi; Z, _ = kreal(Pr, Pim); del Pr, Pim; return 0.5 * (Z + Z.T)
def Qp(X): Pv = PVk(X); X = X - Pv; del Pv; return 0.5 * (X + X.T)
def getL(s): return loadL(s) if s.startswith('c:') else ld(s[2:])
tim = dict(eig=[], qp=[])
def eig1(i, Lc, k=K):
    t = time.time(); S = ld(f'{OUT}/G{i}.bin'); S += Lc
    ev, V = sl.eigh(S, subset_by_index=[0, k - 1], driver='evr', overwrite_a=True, check_finite=False); del S; tim['eig'].append(time.time() - t); return ev, V
def evalL(Lc, k=K):
    E = [eig1(i, Lc, k) for i in range(NP)]; return min(float(e[0][0]) for e in E), E
wv = {}
for s in warms:
    try: wv[s] = evalL(getL(s), 1)[0]
    except Exception as e: wv[s] = None; print('warm fail', s, e, flush=True)
print('warms', json.dumps(wv), flush=True)
best = max((s for s in wv if wv[s] is not None), key=lambda s: wv[s]); L = getL(best); L = 0.5 * (L + L.T)
out = dict(psis=psis, n=n, K=K, Q=Q, NPAIR=NPAIR, NPOOL=NPOOL, MOM=MOM, budget_s=budget, warm_values=wv, warm=best)
def solve(Cs, evs, r, iters=600):
    nd = len(Cs[0]); beta = np.zeros(nd); f0 = min(float(e[0]) for e in evs); bestb = (f0, beta.copy())
    for it in range(iters):
        ws, Us, fs = [], [], []
        for C, ev in zip(Cs, evs):
            A = np.diag(ev).copy()
            for dI in range(nd): A += beta[dI] * C[dI]
            w, U = np.linalg.eigh(A); ws.append(w); Us.append(U); fs.append(w[0])
        f = min(fs)
        if f > bestb[0]: bestb = (float(f), beta.copy())
        g = np.zeros(nd); gap = [w[min(3, len(w) - 1)] - w[0] for w in ws]; mu = max(1e-12, 0.05 * min(gap) + 1e-10)
        tot = 0.0
        for w, U, C in zip(ws, Us, Cs):
            wt = np.exp(-(w - f) / mu); wt[wt < 1e-8] = 0; tot += wt.sum()
            idx = np.nonzero(wt)[0]
            for dI in range(nd):
                CU = C[dI] @ U[:, idx]; g[dI] += float(np.sum(wt[idx] * np.einsum('ij,ij->j', U[:, idx], CU)))
        g /= tot; gn = np.linalg.norm(g)
        if gn == 0: break
        eta = r * 0.1 * (1 - it / iters) + r * 1e-3; beta = beta + eta * g / gn; bn = np.linalg.norm(beta)
        if bn > r: beta *= r / bn
    return bestb
f, E = evalL(L); out['init_lmin'] = f; print('init', f, flush=True); sv(f'{OUT}/L.bin', L); Lprev = None
for f_ in glob.glob(f'{OUT}/B*.bin'): os.remove(f_)
r = float(os.environ.get('R0', '2e-5')); hist = []; nacc = 0; nmom = 0; pool = []; nb = 0
def left(): return budget - (time.time() - t00)
def teig(): return np.mean(tim['eig'][-NP:]) * NP if tim['eig'] else 10.0
while left() > 2 * teig() + 20 and r > 1e-12:
    specs = []
    for i in range(NP):
        ev, V = E[i]
        if ev[0] - f > 1.2e-5: continue   # psi far from active: skip its seeds
        specs.append((i, 'w', 0)); specs += [(i, 'd', a) for a in range(min(Q, K))]; specs += [(i, 'p', a) for a in range(NPAIR)]
    t = time.time()
    for (i, kind, a) in specs:
        ev, V = E[i]
        if kind == 'w':
            w_ = np.maximum(ev[-1] - ev, 0.0); w_ /= max(w_.max(), 1e-300); X = (V * w_) @ V.T
        elif kind == 'd': X = np.outer(V[:, a], V[:, a])
        else: X = np.outer(V[:, a], V[:, a + 1]); X += X.T
        B = Qp(X); del X; nrm = np.linalg.norm(B)
        if nrm < 1e-12: continue
        B /= nrm; fn = f'{OUT}/B{nb}.bin'; nb += 1; sv(fn, B); pool.append(fn); del B
    tim['qp'].append(time.time() - t)
    while len(pool) > NPOOL: os.remove(pool.pop(0))
    Cs = [[] for _ in range(NP)]
    for fn in pool:
        B = ld(fn)
        for i in range(NP): V = E[i][1]; Cs[i].append(V.T @ (B @ V))
        del B
    evs = [e[0] for e in E]
    while left() > teig() + 15:
        pf, beta = solve(Cs, evs, r); dL = np.zeros((n, n))
        for dI, fn in enumerate(pool):
            if beta[dI] != 0: dL += beta[dI] * ld(fn)
        Ln = L + 0.5 * (dL + dL.T); del dL; fn_, En = evalL(Ln)
        rec = dict(r=r, pred=pf, exact=fn_, wall=round(time.time() - t00, 1)); hist.append(rec); print('trial', json.dumps(rec), flush=True)
        if fn_ > f:
            Lprev, L, E, f = L, Ln, En, fn_; r *= 2; nacc += 1; sv(f'{OUT}/L.bin', L)
            if MOM > 0 and left() > 2 * teig() + 20:
                Lm = L + MOM * (L - Lprev); fm, Em = evalL(Lm)
                print('mom', json.dumps(dict(exact=fm, wall=round(time.time() - t00, 1))), flush=True)
                if fm > f: L, E, f = Lm, Em, fm; nmom += 1; sv(f'{OUT}/L.bin', L)
                del Lm, Em
            break
        del Ln, En; r /= 4
        if r < 1e-12: break
out.update(trials=len(hist), accepted=nacc, momentum_accepted=nmom, final_model_lmin=f, hist=hist, t_eig_mean=float(np.mean(tim['eig'])), t_qp_round_mean=float(np.mean(tim['qp'])) if tim['qp'] else None)
for f_ in glob.glob(f'{OUT}/B*.bin'): os.remove(f_)
del E; Lk = ld(f'{OUT}/L.bin'); o = dict(L_PV_fro=PV_fro(Lk), L_sym=float(np.abs(Lk - Lk.T).max()), L_fro=float(np.linalg.norm(Lk)), per_psi=[])
for i, p in enumerate(psis):
    S = ld(f'{OUT}/G{i}.bin'); S += Lk; e = np.linalg.eigvalsh(S); del S
    o['per_psi'].append(dict(psi=p, lmin_full=float(e[0]), low5=[float(x) for x in e[:5]], n_eigs=int(len(e))))
o['lmin_full_min'] = min(d['lmin_full'] for d in o['per_psi']); out['recheck'] = o
for f_ in glob.glob(f'{OUT}/G*.bin'): os.remove(f_)
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(f'{OUT}/res.json', 'w'), indent=1); print('RECHECK', json.dumps(o), flush=True); res('end')
