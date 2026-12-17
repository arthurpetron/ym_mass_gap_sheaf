# PORTED by cellchain/port.py from ../a141_dprime.py (A160); do not edit by hand -- edit the substitutions in cellchain/build_ports.py
"""A141 (a141_dprime.py): rigorous* (float64) bounds on D'(t, psi) = G'_poly - G'_hard (A118/A128 sec. 3) -- simplest eigenvector-free route.
Stages:
  point TAG T0 T1 : exact per-block eigh of T_b(t) (A120/A121 Fourier caches), dropped modes |r| < 1e-7 (Perron excluded), N_b = V diag(-r) V^*;
                    for psi = pi/2 + j pi/16, j = 0..8: trace-norm bound tau_j = sum_b tr(S_b N_b S_b^*) (= sum_drop |r| ||S_b v||^2 when no negative modes)
                    and the Frobenius norms ||M||_F, ||P_V M||_F at j = 0, 8 (M = pre-P_V D'); per-block eigenvalues saved to scratch for 'weyl'.
  weyl            : uniform-over-C1 eigenvector-free bound from the centre eigenvalues + A121 per-block drift eps_b = (pi/128)(S0 + S1) (Weyl):
                    ||D'||_op <= sup_psi ||S_b||^2 * sum_b sum_k sup_{|l - mu_k| <= eps_b, |l| < lc_max} |l|^7 / s0_min.
Lemma used (proved): Pi1 symmetric idempotent => P_V orthogonal projection on (complex) matrix space; Q orthonormal => K-real G is an isometric
compression of the realification of P_V M, so ||D'||_op <= ||P_V M||_op <= ||P_V M||_F <= ||M||_F, and <u, P_V(M) u> = <P_V(uu*), M>_F gives
||D'||_op <= ||M||_1 <= sum_b tr(S_b |f|(T_b) S_b^*).  U(1)-false."""
import sys as _s, os as _o; _s.path.insert(0, _o.path.dirname(_o.path.abspath(__file__))); _s.path.insert(1, _o.path.dirname(_o.path.dirname(_o.path.abspath(__file__))))
import numpy as np, sys, os, json, math, time, resource, gc, scipy.sparse as sp
H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H); import cellcfg as K; HERE = K.A18
argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']
from famsdp import phis_q
import kern as KM
sys.argv = argv
sys.path.insert(0, HERE); from common18 import Data
d = 14; n = 2744; PI = math.pi; CUT = 1e-7; t00 = time.time(); SC = f'{K.sd("a141")}'; os.makedirs(SC, exist_ok=True)
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
half = sorted(tuple(int(x) for x in f[2:-4].split('_')) for f in os.listdir('/tmp/ym35/a120/Tk') if f.startswith('T_'))
keys = list(KM.keys); sizes = [len(KM.BLK[k]) for k in keys]; b0 = keys.index((0, 0))
def cf(key, k): return f'/tmp/ym35/a120/Tk/T_{k[0]}_{k[1]}.bin' if key == (0, 0) else f'/tmp/ym35/a121/Tk/b{key[0]}_{key[1]}_T_{k[0]}_{k[1]}.bin'
def Tb(b, t):
    m = sizes[b]; A = np.zeros((m, m), complex)
    for k in half:
        X = np.fromfile(cf(keys[b], k), dtype=np.complex128).reshape(m, m); e = np.exp(1j * (k[0] * t[0] + k[1] * t[1])); A += e * X
        if k != (0, 0): A += np.conj(e) * X.conj().T
        del X
    return 0.5 * (A + A.conj().T)
S0i = int(np.load(os.path.join(H, 'results/k3/ex9149/X.npz'))['S0']); rem = [a for a in range(4) if a != S0i]
def Smat(b, psi):
    ph = phis_q(np.array([math.sin(psi), 0, math.cos(psi), 0]))[0]; key = keys[b]
    I = KM.BLK[key]; ix = np.array(np.unravel_index(I, (d,) * 4)); row = np.ravel_multi_index(ix[rem], (d, d, d)); y = KM.kh[I] * ph[ix[S0i]]
    u_, inv = np.unique(row, return_inverse=True); return u_, sp.csr_matrix((y, (inv, np.arange(len(I)))), shape=(len(u_), len(I)))
stage = argv[1]; out = K.out('a141_dprime.json'); J = json.load(open(out)) if os.path.exists(out) else {}
if stage == 'point':
    TAG = argv[2]; t = (float(eval(argv[3])), float(eval(argv[4])))
    lam00 = np.linalg.eigvalsh(Tb(b0, t)); s0 = float(lam00[-1]) ** 7; lc = (CUT * s0) ** (1 / 7)
    psis = [PI / 2 + j * PI / 16 for j in range(9)]; Ss = {}
    tau = np.zeros(9); eig = {}; top = []; sum_r = 0.0; cnt = dict(neg=0, drop=0, kept=0); Ms = {0: np.zeros((n, n), complex), 8: np.zeros((n, n), complex)}
    for b in range(len(keys)):
        lam, V = np.linalg.eigh(Tb(b, t)); r = lam ** 7 / s0
        if b == b0: r[int(np.argmax(lam))] = 0.0; eig[str(b)] = np.delete(lam, int(np.argmax(lam)))
        else: eig[str(b)] = lam
        drop = (np.abs(r) < CUT) & (r != 0); cnt['neg'] += int((lam < 0).sum()); cnt['drop'] += int(drop.sum()); cnt['kept'] += int((np.abs(r) >= CUT).sum())
        Vd = V[:, drop]; rd = r[drop]; sum_r += float(np.abs(rd).sum()); N = (Vd * (-rd)) @ Vd.conj().T
        for j, psi in enumerate(psis):
            u_, Sr = Smat(b, psi); W = Sr @ N; tau[j] += float(np.real(np.sum(W.multiply(Sr.conj()) if sp.issparse(W) else W * Sr.conj().toarray())))
            if j in Ms: Ms[j][np.ix_(u_, u_)] += (Sr @ (W.conj().T)).conj().T
            if j == 0:
                Sv2 = np.asarray((abs(Sr.toarray() @ Vd) ** 2).sum(0)).ravel()
                for q in np.argsort(-np.abs(rd))[:5]: top.append((float(rd[q]), float(Sv2[q]), keys[b]))
            del W
        del V, Vd, N
    np.savez(f'{SC}/eig_{TAG}.npz', **eig)
    Z = np.load(os.path.join(HERE, 'data18', 'basis.npz')); Pi1 = Z['Pi1']; Q = np.hstack([Z[f'Q{i}'] for i in range(4)]); del Z
    class _D(Data):
        def __init__(self): self.Pi1 = Pi1
    dd = _D(); fro = {}
    for j, M in Ms.items():
        Pr = dd.PVfull(np.ascontiguousarray(M.real)); Pi_ = dd.PVfull(np.ascontiguousarray(M.imag))
        fro[str(j)] = dict(M_F=float(np.linalg.norm(M)), PVM_F=float(math.hypot(np.linalg.norm(Pr), np.linalg.norm(Pi_))), M_op=float(np.abs(np.linalg.eigvalsh(M)).max()))
        del Pr, Pi_; gc.collect()
    del Ms; gc.collect()
    checks = dict(Pi1_sym=float(np.abs(Pi1 - Pi1.T).max()), Pi1_idem=float(np.abs(Pi1 @ Pi1 - Pi1).max()), QtQ_I=float(np.abs(Q.T @ Q - np.eye(n)).max()))
    top.sort(key=lambda x: -abs(x[0]))
    J[TAG] = dict(t=list(t), lam0=float(lam00[-1]), s0=s0, lc=lc, counts=cnt, sum_abs_r_drop=sum_r, tau_trace_bound=list(tau), tau_max=float(tau.max()), frob=fro,
                  top_dropped_r_Sv2_key=[(a, s, list(k)) for a, s, k in top[:12]], checks=checks, maxrss_MiB=rss(), memavail_end=mem(), wall_s=time.time() - t00)
    print(json.dumps(J[TAG])[:3000], flush=True)
elif stage == 'weyl':
    TAG = argv[2]; E = np.load(f'{SC}/eig_{TAG}.npz'); A121 = {tuple(x['key']): x for x in json.load(open(os.path.join(HERE, 'a121_blocks.json')))['blocks']}
    dl = K.DELTA; s2 = 4.12408
    eps = {b: dl * (A121[keys[b]]['S0'] + A121[keys[b]]['S1']) for b in range(len(keys))}
    lam0c = J[TAG]['lam0']; e0 = eps[b0]; s0min = (lam0c - e0) ** 7; lcmax = (CUT * (lam0c + e0) ** 7) ** (1 / 7)
    res = {}
    for scale in [1, 1 / 3, 1 / 9, 1 / 27, 1 / 81]:
        tot = 0.0; nwin = 0
        for b in range(len(keys)):
            mu = E[str(b)]; ep = eps[b] * scale; lo = mu - ep; hi = mu + ep
            ok = lo < lcmax; ok &= hi > -lcmax
            amax = np.maximum(np.abs(np.clip(lo, -lcmax, lcmax)), np.abs(np.clip(hi, -lcmax, lcmax)))
            tot += float((amax[ok] ** 7).sum()); nwin += int((ok & (hi > (CUT * s0min) ** (1 / 7) * 0.9)).sum())
        res[str(round(scale, 5))] = dict(bound_trace=s2 * tot / s0min, n_near_threshold=nwin, max_eps=max(eps.values()) * scale)
    J['weyl_' + TAG] = dict(s0min=s0min, lc_max=lcmax, eps00=e0, max_eps=max(eps.values()), by_subcell_scale=res,
                            note='scale = subcell half-width / (pi/128); scale < 1 rows are the per-subcell bound IF every subcell had the centre spectrum (projection only)')
    print(json.dumps(J['weyl_' + TAG]), flush=True)
json.dump(J, open(out, 'w'), indent=1); print('DONE', round(time.time() - t00), rss(), mem(), flush=True)
