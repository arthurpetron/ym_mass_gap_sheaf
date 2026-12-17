# PORTED by cellchain/port.py from ../a152_smooth.py (A160); do not edit by hand -- edit the substitutions in cellchain/build_ports.py
"""A152 (a152_smooth.py): rigorous (verified binary64 + arb) version of the A142 8 x 8 subcell bound: G'_poly <= G'_smooth on C1 x [0, 2 pi).  U(1)-false.
Convention: T_b(t) := Hermitian part of the stored 85-term Fourier sum (only T_0 can carry an anti-Hermitian part, ah <= 6.3e-17; A147/A151 include ah in their bounds, so they hold for this
definition too).  Stored binary64 data (T_k, Q, Pi1, kh) are exact inputs; c, tau are the binary64 constants of a122.
Identity (proved, A142 sec. 1 + linearity): G'_smooth - G'_poly = (tau/n) Phi(I) - 2 Phi(N), Phi(M) = sym Kreal(Q^T PV(Re M) Q, Q^T PV(Im M) Q), N = sum_b S_b N_b S_b^* >= 0,
N_b = sum_{lam_i(T_b) < 0} |lam_i|^7 / s0 v_i v_i^*.  ||Phi(X)||_op <= ||Phi(X)||_F <= ||Q||^2 ||Pi1||^3 ||X||_F and ||X||_F <= tr X (X >= 0);  tr N <= S2 sum_b tr N_b, S2 = sup_psi ||S||^2 (A147).
lam_min Phi(I) >= lam_min(Q^T PV(I) Q) >= 1 - devQ - ||Q||^2 ||PV(I) - I||_F.
Per subcell (centre c~ binary64, half-width h_u = pi/1024 + 1e-12 covering the exact subcell), per block: T~ = fl Fourier sum at c~ with ||T~ - T(c~)||_F <= dl (a147 build);
eigh: V, w; ||T(c~) - V w V^H||_2 <= eta = ||E~||_F + rounding + dl;  Ostrowski: lam_i(V w V^H) = theta_i w_i, theta_i in [1 - dev, 1 + dev], dev >= ||V^H V - I||_F;
so lam_i(T(c~)) >= mu_i := w_i - dev |w_i| - eta;  Weyl on the subcell: lam_i(T(t)) >= mu_i - eps_b, eps_b = h_u sum_{85 k} (|k0| + |k1|) nb_k;
tr N_b(t) <= sum_i max(eps_b - mu_i, 0)^7 / s0_lo, s0_lo = ((1 - dev) w_max(T_00) - eta_00 - eps_00)^7 (Perron eigenvalue lower bound on the subcell).
Bound: lam_min(G'_smooth - G'_poly) >= tau_eff - B, tau_eff = (tau/n)(1 - devQ - q2 dPV), B = 2 q2 p^3 S2 sum_b sum_i max(eps_b - mu_i, 0)^7 / s0_lo.
Stages: pvI | norms | sub q,q,... | run | combine.  Scratch /tmp/ym35/a152."""
import sys as _s, os as _o; _s.path.insert(0, _o.path.dirname(_o.path.abspath(__file__))); _s.path.insert(1, _o.path.dirname(_o.path.dirname(_o.path.abspath(__file__))))
import numpy as np, sys, os, json, math, time, resource, subprocess
import cellcfg as K; HERE = K.A18; H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H)
argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']
from famsdp import phis_q   # sets up the kern import path (as a151)
import kern as KM
sys.argv = argv
sys.path.insert(0, HERE)
import a147_M_cert as MC
from a147_vf import fro_ub, nb_ub, herm_op_ub, gamA, cdot, up, lo, U, SAFE
from flint import arb, ctx
ctx.prec = 106
PI = math.pi; n = 2744; tau = (1e-7 + 1e-8) * 285.7400595219444; G8 = 8; SC = f'{K.sd("a152")}'; os.makedirs(SC, exist_ok=True); t00 = time.time()
keys = list(KM.keys); sizes = [len(KM.BLK[k]) for k in keys]; b0 = keys.index((0, 0))
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, round(time.time() - t00, 1), 's rss', rss(), 'MiB memavail', mem(), 'MiB', flush=True)
def src(key): return (MC.TK0, 'T_') if key == (0, 0) else (MC.TK1, f'b{key[0]}_{key[1]}_T_')
def jl(fn): return [json.loads(l) for l in open(f'{SC}/{fn}')] if os.path.exists(f'{SC}/{fn}') else []
def orth_dev_c(X):
    m = X.shape[0]; fx = fro_ub(X); Gm = X.conj().T @ X; Gm[np.diag_indices(Gm.shape[0])] -= 1.0
    return up(arb(fro_ub(Gm)) + (cdot(m) * arb(fx) ** 2 + 2 * arb(U) * (arb(fx) ** 2 + arb(Gm.shape[0]).sqrt())) * SAFE)
def stage_pvI():
    from common18 import Data
    Z = np.load(os.path.join(HERE, 'data18', 'basis.npz')); Q = np.ascontiguousarray(np.hstack([Z[f'Q{i}'] for i in range(4)])); Pi1 = np.array(Z['Pi1']); del Z
    class _D(Data):
        def __init__(self): self.Pi1 = Pi1
    dd = _D(); pP, _ = herm_op_ub(Pi1.astype(float)); aP = nb_ub(Pi1)[2]
    I = np.eye(n); Y = dd.PVfull(I); Y[np.diag_indices(n)] -= 1.0; fY = fro_ub(Y); del Y
    pvfac = (arb(pP) + cdot(196) * arb(aP) * SAFE) ** 3 - arb(pP) ** 3
    dPV = up((arb(fY) + pvfac * arb(n).sqrt() + arb(U) * arb(n).sqrt()) * SAFE)          # ||PV_exact(I) - I||_F
    devQ = orth_dev_c(Q.astype(float)); q2 = up(1 + arb(devQ))
    taun = arb(tau) / arb(n); teff = lo(taun * (1 - arb(devQ) - arb(q2) * arb(dPV))); FAC = up(arb(q2) * arb(pP) ** 3)
    out = dict(dPV=dPV, devQ=devQ, q2=q2, pPi1=pP, tau_over_n=[lo(taun), up(taun)], tau_eff_lb=teff, PhiFAC=FAC, S2=json.load(open(f'{K.sd("a147")}/s2.json'))['S2_sup_ub'])
    json.dump(out, open(f'{SC}/pvI.json', 'w'), indent=1); log('pvI', json.dumps(out))
def stage_norms():
    done = {r['b'] for r in jl('norms.jsonl')}
    for b, key in enumerate(keys):
        if b in done: continue
        d_, pref = src(key); ks = MC.halfks(d_, pref); assert len(ks) == 43; S = arb(0); nbs = {}
        for k in ks:
            X = MC.load(d_, pref, k); v = nb_ub(X)[0]; nbs[f'{k[0]},{k[1]}'] = v; del X
            if k != (0, 0): S += 2 * (abs(k[0]) + abs(k[1])) * arb(v)
        open(f'{SC}/norms.jsonl', 'a').write(json.dumps(dict(b=b, key=list(key), S01=up(S), nb=nbs)) + '\n')
        if b % 20 == 0: log('norms', b)
def centre(q):
    i, j = divmod(q, G8); h = K.DELTA / G8; return (K.TS[0] - K.DELTA + (2 * i + 1) * h, K.TS[1] - K.DELTA + (2 * j + 1) * h)
def stage_sub(qs):
    import scipy.linalg as sl
    NR = {r['b']: r for r in jl('norms.jsonl')}; assert len(NR) == len(keys), 'run norms'
    TKR = [json.loads(l) for l in open(f'{K.sd("a147")}/tk_perron.jsonl')]; assert len(TKR) == 43   # A147 rigorous spectral norms (Gram + Cholesky) of the Perron coefficients
    NR[b0] = dict(NR[b0], S01=up(sum((2 * (abs(r_['k'][0]) + abs(r_['k'][1])) * arb(r_['best']) for r_ in TKR if tuple(r_['k']) != (0, 0)), arb(0))))
    hu = arb(PI) / 1024 * 0 + arb.pi() / 1024 + arb(1e-12); done = {r['q'] for r in jl('sub.jsonl')}
    for q in qs:
        if q in done: continue
        t = centre(q); tq = time.time(); tot = arb(0); cnt = 0; nneg = 0; minw = 9.0; worst = dict(eta=0.0, dev=0.0); s0info = None
        for b, key in enumerate(keys):
            d_, pref = src(key); X, dl, ah, fro = MC.build(d_, pref, t, names=('A',)); T = X['A']; del X; m = T.shape[0]
            w, V = sl.eigh(T); Vw = V * w; P = Vw @ V.conj().T; E = T - P
            fE = arb(fro_ub(E)); fVw = arb(fro_ub(Vw)); fV = arb(fro_ub(V)); fT = arb(fro_ub(T)); fP = arb(fro_ub(P)); del E, P, Vw, T
            eta = up((fE + (cdot(m) + arb(U)) * fVw * fV * (1 + arb(U)) + arb(U) * (fT + fP) + arb(dl['A'])) * SAFE)
            dev = orth_dev_c(V); del V; assert dev < 0.5
            eps_b = hu * arb(NR[b]['S01']); eu = up(eps_b)
            if b == b0:
                wmax = float(w[-1]); lam0_lo = arb(wmax) * (1 - arb(dev)) - arb(eta) - eps_b; s0_lo = lo(lam0_lo ** 7); s0info = dict(lam0_lo=lo(lam0_lo), s0_lo=s0_lo, wmax=wmax, eta=eta, dev=dev, eps00=eu)
                w = w[:-1]
            minw = min(minw, float(w.min())); nneg += int((w < 0).sum()); worst['eta'] = max(worst['eta'], eta); worst['dev'] = max(worst['dev'], dev)
            mask = w - dev * np.abs(w) - eta < eu + 1e-9; cnt += int(mask.sum())
            for wi in w[mask]:
                g = eps_b - (arb(float(wi)) - arb(dev) * abs(arb(float(wi))) - arb(eta))
                if up(g) > 0:
                    gp = arb(max(up(g), 0.0)); tot += gp ** 7
        P2 = json.load(open(f'{SC}/pvI.json')); B = 2 * arb(P2['PhiFAC']) * arb(P2['S2']) * tot / arb(s0info['s0_lo'])
        rec = dict(q=q, t=list(t), B_ub=up(B), tau_eff_lb=P2['tau_eff_lb'], margin_lb=lo(arb(P2['tau_eff_lb']) - B), ok=lo(arb(P2['tau_eff_lb']) - B) > 0, sum7_ub=up(tot),
                   n_terms=cnt, n_neg_centre=nneg, min_w_nonperron=minw, perron=s0info, worst=worst, wall_s=round(time.time() - tq, 1), rss_MiB=rss(), memavail_MiB=mem(), at=time.strftime('%Y-%m-%dT%H:%M:%S%z'))
        open(f'{SC}/sub.jsonl', 'a').write(json.dumps(rec) + '\n'); log('sub', json.dumps(rec))
def stage_run():
    me = [sys.executable, '-P', os.path.abspath(__file__)]
    if not os.path.exists(f'{SC}/pvI.json') and subprocess.run(me + ['pvI']).returncode: return 1
    if len(jl('norms.jsonl')) < len(keys) and subprocess.run(me + ['norms']).returncode: return 1
    for q in range(G8 * G8):
        if q in {r['q'] for r in jl('sub.jsonl')}: continue
        if subprocess.run(me + ['sub', str(q)]).returncode: log('FAILED sub', q); return 1
    log('driver done'); return 0
def stage_combine():
    R = {r['q']: r for r in jl('sub.jsonl')}; assert sorted(R) == list(range(64)), sorted(R)
    P2 = json.load(open(f'{SC}/pvI.json')); A142 = {r['k']: r['bound_2N'] for r in (json.loads(l) for l in open(f'{K.sd("a142")}/sub_8.jsonl'))}
    surp = {L: v for L, v in json.load(open(K.out('a151_lmi_poly.json')))['surplus']['rigorous']['layers'].items()}
    mx = max(R.values(), key=lambda r: r['B_ub'])
    out = dict(addendum='A152', tag='U(1)-false', pvI=P2, n=64, all_ok=all(r['ok'] for r in R.values()), max_B_ub=mx['B_ub'], worst_q=mx['q'], min_margin_lb=min(r['margin_lb'] for r in R.values()),
               ratio_B_to_A142_float=dict(min=min(R[q]['B_ub'] / A142[q] for q in R), max=max(R[q]['B_ub'] / A142[q] for q in R)),
               min_s0_lo=min(r['perron']['s0_lo'] for r in R.values()), min_lam0_lo=min(r['perron']['lam0_lo'] for r in R.values()), max_eta=max(r['worst']['eta'] for r in R.values()),
               max_dev=max(r['worst']['dev'] for r in R.values()), total_neg_at_centres=sum(r['n_neg_centre'] for r in R.values()), max_terms=max(r['n_terms'] for r in R.values()),
               transfer_condition={L: dict(surplus=s, B_lt_tau_plus_surplus=mx['B_ub'] < P2['tau_eff_lb'] + s) for L, s in surp.items()},
               max_wall_s=max(r['wall_s'] for r in R.values()), max_rss_MiB=max(r['rss_MiB'] for r in R.values()), min_memavail_MiB=min(r['memavail_MiB'] for r in R.values()),
               records=[{k: R[q][k] for k in ('q', 't', 'B_ub', 'margin_lb', 'n_terms')} for q in range(64)], generated=time.strftime('%Y-%m-%dT%H:%M:%S%z'))
    json.dump(out, open(K.out('a152_smooth.json'), 'w'), indent=1); log('combine', json.dumps({k: out[k] for k in ('all_ok', 'max_B_ub', 'worst_q', 'min_margin_lb', 'ratio_B_to_A142_float', 'min_lam0_lo')}))
if __name__ == '__main__':
    st = sys.argv[1]; log('start', st, sys.argv[2:])
    if st == 'pvI': stage_pvI()
    elif st == 'norms': stage_norms()
    elif st == 'sub': stage_sub([int(x) for x in sys.argv[2].split(',')])
    elif st == 'run': sys.exit(stage_run())
    elif st == 'combine': stage_combine()
    log('done', st)
