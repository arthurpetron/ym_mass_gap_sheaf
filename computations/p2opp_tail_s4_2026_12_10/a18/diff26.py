"""A26 twist-difference bounds between K-real data sets (rigorous* float, given the degree-4 Fourier representation of build25.py):
sup_psi ||G'_X(psi) - G'_Y(psi)||_op <= sum_k ||C_k^X - C_k^Y||_op   (|w_k(psi)| <= 1), plus ||Delta G'(psi)||_op on a psi grid.
usage: diff26.py X1:Y1,X2:Y2,... psi1,...   (dirs; env BTAG for n_plus)"""
import numpy as np, sys, os, json, time, resource
import scipy.linalg as sl
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from common25 import *
PAIRS = [p.split(':') for p in sys.argv[1].split(',')]; PS = [float(x) for x in sys.argv[2].split(',')]; TAG = os.environ.get('TAG', 'd')
def lC(d, k): return np.fromfile(os.path.join(d, f'C{k}.bin'), dtype=np.float64).reshape(n, n)
def opn(A):
    lo = sl.eigh(A, eigvals_only=True, subset_by_index=[0, 0], driver='evr', check_finite=False)[0]
    hi = sl.eigh(A, eigvals_only=True, subset_by_index=[n - 1, n - 1], driver='evr', check_finite=False)[0]; return float(max(-lo, hi))
out = []; t0 = time.time()
for X, Y in PAIRS:
    dC = []
    for k in range(9):
        D_ = lC(X, k); D_ -= lC(Y, k); dC.append(opn(D_)); del D_
    rows = []
    for p in PS:
        w = coefs(p); D_ = np.zeros((n, n))
        for k in range(9):
            T_ = lC(X, k); T_ -= lC(Y, k); D_ += w[k] * T_; del T_
        rows.append(dict(psi=p, dG_op=opn(D_))); del D_
    out.append(dict(X=X, Y=Y, dC_op=dC, sup_bound=float(sum(dC)), rows=rows)); print(X, Y, 'sup_bound', sum(dC), rows, 'wall', round(time.time() - t0), flush=True)
r_ = resource.getrusage(resource.RUSAGE_SELF)
json.dump(dict(pairs=out, cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024), open(os.path.join(HERE, f'diff26_{TAG}.json'), 'w'), indent=1); res('end')
