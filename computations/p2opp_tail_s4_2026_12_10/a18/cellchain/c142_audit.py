# PORTED by cellchain/port.py from ../a142_audit.py (A160); do not edit by hand -- edit the substitutions in cellchain/build_ports.py
"""A142 (a142_audit.py): adversarial audit of G'_poly <= G'_true on C1 x [0, 2pi) (A118/A121/A123/A128 chain).  U(1)-false.
Stages:
  neg  : rigorous* (float64) whole-cell bound on the negative-mode term 2 P_V(N), N = sum_{lam_k(T_b(t)) < 0} |r_k| S_b v_k v_k^* S_b^*,
         from the A141 centre spectra (read-only /tmp/ym35/a141/eig_cen.npz) + A121 Weyl drifts eps_b = (pi/128)(S0_b + S1_b):
         lam_k(t) >= mu_k - eps_b  =>  sum_neg |lam_k(t)|^7 <= sum_k max(eps_b - mu_k, 0)^7 ;  ||P_V(2N)||_op <= ||2N||_F <= tr(2N)
         <= 2 sup_psi||S_b||^2 sum_b sum_k max(eps_b - mu_k, 0)^7 / s0_min.  Also subcell projections (NOT certificates) and mode counts.
  pvI  : P_V(I) = I check (Pi1 on vec(I_14)), needed for G'_signed = G'_poly + (tau/n) I exactly."""
import sys as _s, os as _o; _s.path.insert(0, _o.path.dirname(_o.path.abspath(__file__))); _s.path.insert(1, _o.path.dirname(_o.path.dirname(_o.path.abspath(__file__))))
import numpy as np, sys, os, json, math, time, resource
H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H); import cellcfg as K; HERE = K.A18
argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']
from famsdp import phis_q
import kern as KM
sys.argv = argv
t00 = time.time(); PI = math.pi; CUT = 1e-7; n = 2744; TAUN = 3.1431e-5 / n
SURP = dict(L1=1.583e-7, L2=2.849e-7, L3=5.777e-8, L4=5.617e-8, L5=6.866e-8)
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
out = K.out('a142_audit.json'); J = json.load(open(out)) if os.path.exists(out) else {}
keys = list(KM.keys); b0 = keys.index((0, 0)); stage = argv[1]
if stage == 'neg':
    E = np.load(f'{K.sd("a141")}/eig_cen.npz'); A141 = json.load(open(K.out('a141_dprime.json')))
    A121 = {tuple(x['key']): x for x in json.load(open(os.path.join(HERE, 'a121_blocks.json')))['blocks']}
    lam0c = A141['cen']['lam0']; s2 = 4.12408; dl = K.DELTA
    eps = np.array([dl * (A121[k]['S0'] + A121[k]['S1']) for k in keys]); s0min = (lam0c - eps[b0]) ** 7
    mus = np.concatenate([E[str(b)] for b in range(len(keys))]); minmu = float(mus.min())
    res = {}
    for scale in [1, 1 / 2, 1 / 3, 1 / 4, 1 / 6, 1 / 9, 1 / 12, 1 / 18, 1 / 27]:
        tot = 0.0; cnt = 0
        for b in range(len(keys)):
            g = np.maximum(eps[b] * scale - E[str(b)], 0.0); tot += float((g ** 7).sum()); cnt += int((g > 0).sum())
        bnd = 2 * s2 * tot / s0min
        res[str(round(scale, 5))] = dict(n_possibly_negative=cnt, bound_2N=bnd, need_vs_tauN=bnd / TAUN, need_vs_L4=bnd / (TAUN + SURP['L4']),
                                         n_subcells=int(round(1 / scale)) ** 2)
    J['neg'] = dict(lam0_centre=lam0c, s0min=s0min, eps00=float(eps[b0]), max_eps=float(eps.max()), min_mu_centre=minmu, n_modes=int(mus.size),
                    n_mu_below_0p01=int((mus < 0.01).sum()), n_mu_below_0p05=int((mus < 0.05).sum()), n_mu_below_0p2=int((mus < 0.2).sum()),
                    tau_over_n=TAUN, by_scale=res, note='scale=1 is a rigorous* (float64) whole-cell bound; scale<1 rows assume the centre spectrum in every subcell (projection only)')
    print(json.dumps(J['neg'], indent=0)[:4000], flush=True)
elif stage == 'pvI':
    Z = np.load(os.path.join(HERE, 'data18', 'basis.npz')); Pi1 = Z['Pi1']
    I14 = np.eye(14).reshape(-1); v = Pi1 @ I14 if Pi1.shape[1] == 196 else None
    J['pvI'] = dict(Pi1_shape=list(Pi1.shape), Pi1_I_defect=None if v is None else float(np.abs(v - I14).max()),
                    Pi1_sym=float(np.abs(Pi1 - Pi1.T).max()), Pi1_idem=float(np.abs(Pi1 @ Pi1 - Pi1).max()))
    print(J['pvI'], flush=True)
elif stage == 'sub':
    # rigorous* (float64) per-subcell bound: subcell (i, j) of a G x G split of C1, half-width h = (pi/128)/G; centre spectra by eigvalsh of the exact
    # Fourier sum (A120/A121 caches, read-only); Weyl lam_k(t) >= mu_k - eps_b/G on the subcell; journal /tmp/ym35/a142/sub_G.jsonl (idempotent).
    G = int(argv[2]); idx = [int(x) for x in argv[3].split(',')]; SC = f'{K.sd("a142")}'; os.makedirs(SC, exist_ok=True); jf = f'{SC}/sub_{G}.jsonl'
    done = set(json.loads(l)['k'] for l in open(jf)) if os.path.exists(jf) else set()
    A121 = {tuple(x['key']): x for x in json.load(open(os.path.join(HERE, 'a121_blocks.json')))['blocks']}; A141 = json.load(open(K.out('a141_dprime.json')))
    eps = np.array([K.DELTA * (A121[k]['S0'] + A121[k]['S1']) for k in keys]); s0min = (A141['cen']['lam0'] - eps[b0]) ** 7; s2 = 4.12408
    half = sorted(tuple(int(x) for x in f[2:-4].split('_')) for f in os.listdir('/tmp/ym35/a120/Tk') if f.startswith('T_')); sizes = [len(KM.BLK[k]) for k in keys]
    def cf(key, k): return f'/tmp/ym35/a120/Tk/T_{k[0]}_{k[1]}.bin' if key == (0, 0) else f'/tmp/ym35/a121/Tk/b{key[0]}_{key[1]}_T_{k[0]}_{k[1]}.bin'
    def Tb(b, t):
        m = sizes[b]; A = np.zeros((m, m), complex)
        for k in half:
            X = np.fromfile(cf(keys[b], k), dtype=np.complex128).reshape(m, m); e = np.exp(1j * (k[0] * t[0] + k[1] * t[1])); A += e * X
            if k != (0, 0): A += np.conj(e) * X.conj().T
            del X
        return 0.5 * (A + A.conj().T)
    h = K.DELTA / G
    for q in idx:
        if q in done: continue
        i, j = divmod(q, G); t = (K.TS[0] - K.DELTA + (2 * i + 1) * h, K.TS[1] - K.DELTA + (2 * j + 1) * h); tq = time.time(); tot = 0.0; cnt = 0; nneg = 0; lam0 = None; minmu = 9.0
        for b in range(len(keys)):
            mu = np.linalg.eigvalsh(Tb(b, t))
            if b == b0: lam0 = float(mu[-1]); mu = mu[:-1]
            g = np.maximum(eps[b] / G - mu, 0.0); tot += float((g ** 7).sum()); cnt += int((g > 0).sum()); nneg += int((mu < 0).sum()); minmu = min(minmu, float(mu.min()))
        rec = dict(k=q, t=list(t), lam0=lam0, lam0_lb=lam0 - eps[b0] / G, min_mu=minmu, n_neg_centre=nneg, n_possibly_negative=cnt, bound_2N=2 * s2 * tot / s0min,
                   wall_s=round(time.time() - tq, 1), rss=rss(), mem=mem())
        open(jf, 'a').write(json.dumps(rec) + '\n'); print(rec, flush=True)
J.setdefault('resources', {})[stage] = dict(maxrss_MiB=rss(), memavail_MiB=mem(), wall_s=round(time.time() - t00, 2))
json.dump(J, open(out, 'w'), indent=1); print('DONE', round(time.time() - t00, 1), rss(), mem(), flush=True)
