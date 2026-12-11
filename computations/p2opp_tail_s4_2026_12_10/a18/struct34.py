"""A34 structural check along the psi-independent twist edge t1 = 0 (K-real basis, c0 = 0.715, S = 2, M = 0).  usage: struct34.py
(1) P_V in K-real coordinates is U^* P_V(U . U^*) U with U = Q diag(1_{n+}, i 1_{n-}); Q, Pi1 come from data18/basis.npz (twist-independent)
    and n+ is read from each build json -> P_V identical across twists iff n+ agrees; numerically ||P_V L|| for every witness.
(2) ||L_a - L_b||_F, ||.||_op between L31_c00, L33_ch0, L33_cp0; lmin(G'(t_a) + L_b) for all a, b (psi = pi/2; psi-independent by Thm J at t1 = 0).
(3) at t = (pi/4, 0) (data34/kq40): lmin(G'(pi/4) + L) for the three corner witnesses, the linear midpoint and the cosine interpolant
    L_cos(t0) = A + B cos t0 + C cos 2 t0 through t0 = 0, pi/2, pi:  L_cos(pi/4) = (L0 + Lp + 2 Lh)/4 + (L0 - Lp)/(2 sqrt 2);
    ||G'(pi/4) - G'(t_a)||_op (naive constant-L Weyl budget).  (4) lmin(G'_cq(psi) + L32_cq) at psi = 0, pi/2 (warm-start check for item 3).
eigs: LAPACK evr partial (numeric / rigorous* float level; no arb)."""
import numpy as np, os, sys, json, time, resource
import scipy.linalg as sl
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.setdefault('DATA25', os.path.join(HERE, 'data27', 'kc00')); os.environ.setdefault('BTAG', 'kc00')
import common25 as C
n = C.n; P2 = np.pi / 2; t00 = time.time(); out = {}
D = {'c00': ('data27/kc00', 'kc00', 'L31_c00_M0.bin'), 'ch0': ('data27/kch0', 'kch0', 'L33_ch0_M0.bin'), 'cp0': ('data27/kcp0', 'kcp0', 'L33_cp0_M0.bin')}
def npl_of(bt): return int(json.load(open(os.path.join(HERE, f'build25_{bt}.json')))['n_plus'])
def lmin(S): return float(sl.eigh(S, eigvals_only=True, subset_by_index=[0, 0], driver='evr', check_finite=False)[0])
def lmax(S): return float(sl.eigh(S, eigvals_only=True, subset_by_index=[n - 1, n - 1], driver='evr', check_finite=False)[0])
def opn(S): return max(abs(lmin(S)), abs(lmax(S)))
def G_at(k, psi=P2):
    C.DATA25 = os.path.join(HERE, D[k][0]) if k in D else k; return C.Gp(psi)
out['n_plus'] = {k: npl_of(v[1]) for k, v in D.items()}
L = {k: np.fromfile(os.path.join(HERE, v[0], v[2])).reshape(n, n) for k, v in D.items()}
out['PV_L_fro'] = {k: C.PV_fro(L[k]) for k in L}; out['L_fro'] = {k: float(np.linalg.norm(L[k])) for k in L}
out['L_diff'] = {}
for a, b in [('c00', 'ch0'), ('ch0', 'cp0'), ('c00', 'cp0')]:
    X = L[a] - L[b]; out['L_diff'][f'{a}-{b}'] = dict(fro=float(np.linalg.norm(X)), op=opn(X)); del X
print(json.dumps(out), flush=True); C.res('L')
out['lmin_G_a_plus_L_b'] = {}; Gs_ref = {}
for a in D:
    G = G_at(a); r = {'L=0': lmin(G)}
    for b in D:
        S = G + L[b]; r[b] = lmin(S); del S
    out['lmin_G_a_plus_L_b'][a] = r; print(a, r, flush=True)
    if a in ('c00', 'ch0'): Gs_ref[a] = G
    else:
        X = G - Gs_ref['ch0']; out['Gop_cp0-ch0'] = opn(X); del X
    del G
X = Gs_ref['c00'] - Gs_ref['ch0']; out['Gop_c00-ch0'] = opn(X); del X; C.res('corners')
kq = os.path.join(HERE, 'data34', 'kq40')
if os.path.exists(os.path.join(kq, 'C8.bin')):
    out['n_plus_q40'] = npl_of('kq40'); G = G_at(kq); r = {'L=0': lmin(G)}
    for b in D:
        S = G + L[b]; r[b] = lmin(S); del S
    for a in ('c00', 'ch0'):
        X = G - Gs_ref[a]; out[f'Gop_q40-{a}'] = opn(X); del X
    del Gs_ref
    Lc = (L['c00'] + L['cp0'] + 2 * L['ch0']) / 4 + (L['c00'] - L['cp0']) / (2 * np.sqrt(2))
    out['PV_Lcos_fro'] = C.PV_fro(Lc); S = G + Lc; r['cos'] = lmin(S); del S
    Lc.tofile(os.path.join(kq, 'L34_q40_cos.bin')); del Lc
    Ll = 0.5 * (L['c00'] + L['ch0']); S = G + Ll; r['lin_c00_ch0'] = lmin(S); del S, Ll
    out['lmin_q40'] = r; print('q40', r, flush=True); del G
else:
    out['q40'] = 'not built'
del L
C.DATA25 = os.path.join(HERE, 'data28', 'kcq'); Lq = np.fromfile(os.path.join(C.DATA25, 'L32_cq_M0.bin')).reshape(n, n); r = {}
for nm, ps in [('psi0', 0.0), ('psi_pi2', P2)]:
    G = C.Gp(ps); r[nm + '_L0'] = lmin(G); G += Lq; r[nm + '_L32'] = lmin(G); del G
out['cq_warm'] = r; print('cq', r, flush=True)
ru = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=ru.ru_utime, maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'struct34.json'), 'w'), indent=1); print(json.dumps(out)); C.res('end')
