"""A162 (a162_bulkcurv.py): bulk interior curvature + macro-cell estimate at points A, C, E (env PT).  NUMERIC (float64).  U(1)-false.
Loads G'(centre; psi=pi/2) and its ADMM witness L, forms A = G' + L, eigenbasis E of A (low block P = eig < LC = 5e-5, as a162_cell.py).
Second differences D00 = (G(t0+h)+G(t0-h)-2G)/h^2, D11 likewise in t1, h = pi/64 (FD, step h).
Reports full op-norm ||D||, projected block norms (||P D P||, ||P D Q||, ||Q D Q||) and the FD-curvature of lambda_min along the witness.
Macro-cell model (same Schur surplus as a162_cell.py): surplus(h0,h1,sp) = m - E_PP - E_PQ^2/(Lam - m - E_QQ),
E_b = h0^2/8 |D00|_b + h1^2/8 |D11|_b + sp^2/8 M_psi_b, m = 0.95 lambda_min(A), Lam from Schur complement of A at level m.
M_psi unknown in the bulk: evaluated for three stand-ins: 0 (t0/t1-only), M_C2 (C2-edge psi majorant from a162_c2cell_*), and (A only) nothing else."""
import numpy as np, scipy.linalg as sl, os, sys, json, math, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); n = 2744; PI = math.pi; h = PI / 64; t00 = time.time()
S = '/tmp/ym35/a162'; PT = os.environ['PT']
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def sym(X): return 0.5 * (X + X.T)
G = ld(f'{S}/G/{PT}_ppi_2.bin'); L = ld(f'{S}/bulk_{PT}_pi_2/L.bin'); A = sym(G + sym(L)); del L
w, E = sl.eigh(A); LC = 5e-5; r = int(np.sum(w < LC)); lmin = float(w[0])
out = dict(PT=PT, h=h, lmin_A=lmin, rank=r, LC=LC, eig_low5=[float(x) for x in w[:5]])
def opnorm(X, sq):
    if sq: return float(abs(sl.eigvalsh(sym(X), subset_by_index=[0, X.shape[0]-1])).max())
    return float(sl.svdvals(X)[0])
def blocks(X):
    Y = sym(E.T @ sym(X) @ E)
    return dict(full=opnorm(X, True), PP=opnorm(Y[:r, :r], True), PQ=opnorm(Y[:r, r:], False), QQ=opnorm(Y[r:, r:], True))
D = {}
for ax in ('0', '1'):
    Gp_ = ld(f'{S}/G/{PT}{ax}p_ppi_2.bin'); Gm = ld(f'{S}/G/{PT}{ax}m_ppi_2.bin')
    D[ax] = (Gp_ + Gm - 2 * G) / h ** 2
    out[f'D{ax}{ax}'] = blocks(D[ax]); out[f'lmin_shift_{ax}'] = [float(sl.eigvalsh(sym(Gp_ + sym(ld(f"{S}/bulk_{PT}_pi_2/L.bin"))))[0]), float(sl.eigvalsh(sym(Gm + sym(ld(f"{S}/bulk_{PT}_pi_2/L.bin"))))[0])]
    del Gp_, Gm
# Lambda at m = 0.95 lmin
m = 0.95 * lmin; At = sym(E.T @ A @ E)
B = At[:r, :r] - m * np.eye(r); X = sl.cho_solve(sl.cho_factor(B, lower=True), At[:r, r:]); Sc = At[r:, r:] - m * np.eye(n - r) - At[:r, r:].T @ X
Lam = float(m + sl.eigvalsh(sym(Sc))[0]); out.update(m=m, Lam=Lam)
# psi majorant stand-ins
Mc2 = {}
for f in ('01', '12', '24', '46', '68'):
    d = json.load(open(os.path.join(HERE, f'a162_c2cell_{f}.json')))['psi_majorant_used']
    for b in d: Mc2[b] = max(Mc2.get(b, 0.0), d[b])
out['Mpsi_C2edge_max'] = Mc2
def sur(h0, h1, sp, M):
    e = {b: h0 * h0 / 8 * out['D00'][b] + h1 * h1 / 8 * out['D11'][b] + sp * sp / 8 * M.get(b, 0.0) for b in ('PP', 'PQ', 'QQ')}
    return m - e['PP'] - e['PQ'] ** 2 / (Lam - m - e['QQ']) if Lam - m - e['QQ'] > 0 else -1.0
def hmax(f, lo=0.0, hi=3.0):
    if f(lo) <= 0: return 0.0
    if f(hi) > 0: return hi
    for _ in range(80):
        mid = 0.5 * (lo + hi); lo, hi = (mid, hi) if f(mid) > 0 else (lo, mid)
    return lo
res = {}
for nm, M, sp in (('t0t1_only_no_psi', {}, 0.0), ('psi_layer_pi/16_MC2', Mc2, PI / 16), ('psi_layer_pi/8_MC2', Mc2, PI / 8), ('psi_layer_pi/4_MC2', Mc2, PI / 4), ('psi_full_pi/2_MC2', Mc2, PI / 2)):
    res[nm] = dict(h_square=hmax(lambda x: sur(x, x, sp, M)), h0_only=hmax(lambda x: sur(x, 0, sp, M)), h1_only=hmax(lambda x: sur(0, x, sp, M)),
                   surplus_at_s0=sur(PI / 64, PI / 64, sp, M), surplus_at_2s0=sur(PI / 32, PI / 32, sp, M), surplus_at_4s0=sur(PI / 16, PI / 16, sp, M), surplus_at_8s0=sur(PI / 8, PI / 8, sp, M))
out['macro'] = res
ru = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=ru.ru_utime, maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, f'a162_bulkcurv_{PT}.json'), 'w'), indent=1); print(json.dumps(out, indent=1))
