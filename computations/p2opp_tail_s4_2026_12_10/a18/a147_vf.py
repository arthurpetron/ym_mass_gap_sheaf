"""A147 (a147_vf.py): verified-float64 + arb helpers for the A147 certificates.  U(1)-false (pure linear algebra).
Model (proved, Higham 2002 ch. 2-3): IEEE-754 binary64, round-to-nearest, unit roundoff u = 2^-53, no overflow; underflow is absorbed by a 1e-300 absolute slack.
  gamma_n = n u / (1 - n u).  A (real or complex) dot product of length n computed in ANY order (BLAS blocking / FMA allowed) satisfies
  |fl(x.y) - x.y| <= cdot(n) |x|.|y| with cdot(n) = 2 gamma_{n+2} (complex products carry sqrt(2) gamma_2, Higham Lemma 3.5; factor 2 = safety).
All bound arithmetic is done in arb (python-flint, prec 106) from the binary64 data, which are taken as exact inputs; up()/lo() round outward.
Certificates:
  FRO   ||X||_F <= sqrt(fl(sum |x|^2) / (1 - gamma_{N+3}))   (nonnegative summands).
  NB    ||X||_2 <= sqrt(||X||_1 ||X||_inf) and <= ||X||_F  (|x| = sqrt(re^2 + im^2): IEEE sqrt correctly rounded).
  MV    ||fl(X v) - X v||_2 <= cdot(n) ||X||_F ||v||_2.
  CHOL  C float Hermitian (asserted EXACTLY Hermitian).  L = fl-Cholesky(fl(C - s I)), R = fl(fl(C - s I) - fl(L L^H)).  Then for the exact matrix C
        lambda_min(C) >= s - ||R||_F - (cdot(n) + 3u)(||C||_F + |s| sqrt(n) + ||L||_F^2)(1 + 1e-6)     (C - sI = L L^H + R_exact, R_exact >= -||R_exact||_2).
  HOP   ||X||_2 <= mu - min(lb(mu I - X), lb(mu I + X)) + u (|mu| + max|x_ii|)(1 + u)   (the last term: rounding of the diagonal shift).
"""
import numpy as np, math
from flint import arb, acb, ctx
ctx.prec = 106
U = 2.0 ** -53; SAFE = arb(1) + arb(10) ** -6
def gamA(n): return arb(n) * arb(U) / (1 - arb(n) * arb(U))
def cdot(n): return 2 * gamA(n + 2)
def up(x):
    x = arb(x); m = float(x.mid()); r = float(x.rad()); return m + r + (abs(m) + r) * 2.0 ** -49 + 1e-300
def lo(x):
    x = arb(x); m = float(x.mid()); r = float(x.rad()); return m - r - (abs(m) + r) * 2.0 ** -49 - 1e-300
def fro_ub(X):
    X = np.asarray(X)
    if np.iscomplexobj(X): s = float(np.sum(X.real * X.real)) + float(np.sum(X.imag * X.imag))
    else: s = float(np.sum(X * X))
    return up((arb(s) / (1 - gamA(X.size + 3))).sqrt())
def nb_ub(X):
    """upper bound on ||X||_2 : min(Frobenius, sqrt(||X||_1 ||X||_inf)); returns (nb, fro, onenorm_inf_bound)."""
    A = np.sqrt(X.real * X.real + X.imag * X.imag) if np.iscomplexobj(X) else np.abs(X)
    c1 = float(A.sum(0).max()); ci = float(A.sum(1).max()); del A
    g = gamA(max(X.shape) + 4); b1 = up((arb(c1) * arb(ci) / (1 - g) ** 2).sqrt()); fr = fro_ub(X)
    return min(fr, b1), fr, b1
def matvec(X, v):
    y = X @ v; e = up(cdot(X.shape[1]) * arb(fro_ub(X)) * arb(fro_ub(v)) * SAFE); return y, e
def assert_herm(C):
    assert np.array_equal(C, C.conj().T) if np.iscomplexobj(C) else np.array_equal(C, C.T), 'matrix not exactly Hermitian'
def herm_sym(X):
    """exactly Hermitian 0.5 (X + X^H); returns (Xs, extra) with extra = rounding of the symmetrisation (Frobenius)."""
    Xs = 0.5 * (X + X.conj().T); assert_herm(Xs); return Xs, up(arb(U) * arb(fro_ub(Xs)) * SAFE)
def psd_lb(C, s):
    """lower bound on lambda_min(C) (exact arithmetic on the float entries of the exactly-Hermitian C) via shifted Cholesky; None if Cholesky fails."""
    n = C.shape[0]; Cs = C.copy(); Cs[np.diag_indices(n)] -= s
    try: L = np.linalg.cholesky(Cs)
    except np.linalg.LinAlgError: return None
    P = L @ L.conj().T; Cs -= P; del P
    rf = fro_ub(Cs); del Cs; fl_ = fro_ub(L); del L
    bnd = (cdot(n) + 3 * arb(U)) * (arb(fro_ub(C)) + abs(arb(s)) * arb(n).sqrt() + arb(fl_) ** 2) * SAFE
    return lo(arb(s) - arb(rf) - bnd)
def lam_min_lb(C, scale, lf=None):
    assert_herm(C)
    if lf is None:
        import scipy.linalg as sl; lf = float(sl.eigvalsh(C, subset_by_index=[0, 0])[0])
    gap = max(1e-11 * scale, 1e-7 * abs(lf))
    for t in range(12):
        lb = psd_lb(C, lf - gap)
        if lb is not None: return dict(lb=lb, lf=lf, gap=gap, tries=t)
        gap *= 10
    raise RuntimeError('Cholesky certificate failed')
def herm_op_ub(X, ev=None):
    """certified upper bound on ||X||_2 for the exactly-Hermitian float matrix X."""
    assert_herm(X); n = X.shape[0]
    if ev is None:
        import scipy.linalg as sl; e = sl.eigvalsh(X); ev = (float(e[0]), float(e[-1])); del e
    op = max(-ev[0], ev[1]); mu = op * (1 + 1e-9) + 1e-300; dmax = float(np.abs(np.diag(X).real).max()) if n else 0.0
    C = -X; C[np.diag_indices(n)] += mu; r1 = lam_min_lb(C, max(op, 1e-300), lf=mu - ev[1])
    C = X.copy(); C[np.diag_indices(n)] += mu; r2 = lam_min_lb(C, max(op, 1e-300), lf=mu + ev[0]); del C
    shift_err = arb(U) * (arb(mu) + arb(dmax)) * (1 + arb(U)) * 2
    return up(arb(mu) - arb(min(r1['lb'], r2['lb'])) + shift_err), op
def gram_op_ub(Y):
    """certified upper bound on ||Y||_2 (any square/rectangular float Y) via the Gram matrix."""
    import scipy.linalg as sl
    n = Y.shape[1]; fy = fro_ub(Y); G = Y.conj().T @ Y
    dG = cdot(Y.shape[0]) * arb(fy) ** 2 * SAFE
    G, ex = herm_sym(G); top = float(sl.eigvalsh(G, subset_by_index=[n - 1, n - 1])[0])
    mu2 = top * (1 + 1e-9) + 1e-300; dmax = float(np.abs(np.diag(G).real).max())
    C = -G; C[np.diag_indices(n)] += mu2; r = lam_min_lb(C, max(top, 1e-300), lf=mu2 - top); del C, G
    shift_err = arb(U) * (arb(mu2) + arb(dmax)) * (1 + arb(U)) * 2
    return up((arb(mu2) - arb(r['lb']) + dG + arb(ex) + shift_err).sqrt()), math.sqrt(max(top, 0.0))
def g3(x):
    """e^x - 1 - x - x^2/2 for x >= 0 in arb (Taylor remainder majorant)."""
    x = arb(x); return x.exp() - 1 - x - x * x / 2
