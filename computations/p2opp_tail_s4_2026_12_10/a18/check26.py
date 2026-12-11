"""A26 twist-transport probe (NUMERIC grid values; the sup-over-psi difference bound is rigorous* float given the degree-4 Fourier data).
For each K-real twist data set T (build25.py output dir; MIRROR flag => apply Theorem M: G'_{-a} = D G'_a D, D = diag(1_{n+}, -1_{n-}),
so a data set built at -a yields G'_{+a} exactly) and a reference set R:
  * lambda_min(G'_T(psi) + L') for the A25 window multipliers W1, W2, W3 on a coarse psi grid;
  * ||G'_T(psi) - G'_R(psi)||_op on the grid, and the uniform bound sup_psi ||G'_T - G'_R||_op <= sum_k ||C_k^T - C_k^R||_op (|w_k| <= 1).
usage: check26.py REFDIR TDIR:BTAG:MIRROR[,...] psi1,psi2,...   (env DATA25 = dir of the multiplier files, BTAG for n_plus)"""
import numpy as np, sys, os, json, time, resource
import scipy.linalg as sl
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from common25 import *
REF = sys.argv[1]; SETS = [s.split(':') for s in sys.argv[2].split(',')]; PS = [float(x) for x in sys.argv[3].split(',')]; TAG = os.environ.get('TAG', 'chk')
def lC(d, k, mir):
    C = np.fromfile(os.path.join(d, f'C{k}.bin'), dtype=np.float64).reshape(n, n)
    if mir: C[:npl, npl:] *= -1; C[npl:, :npl] *= -1
    return C
def G(d, p, mir):
    w = coefs(p); F = np.zeros((n, n))
    for k in range(9): F += w[k] * lC(d, k, mir)
    return F
def ext(A):
    lo = sl.eigh(A, eigvals_only=True, subset_by_index=[0, 0], driver='evr', check_finite=False)[0]
    hi = sl.eigh(A, eigvals_only=True, subset_by_index=[n - 1, n - 1], driver='evr', check_finite=False)[0]; return float(lo), float(hi)
def lmin(A): return float(sl.eigh(A, eigvals_only=True, subset_by_index=[0, 0], driver='evr', check_finite=False)[0])
WS = dict(W1='k:Lgap_t0.985.bin', W2='c:cb3_81_1335', W3='k:Lend_r1.bin'); Ls = {k: loadL(v) for k, v in WS.items()}; res('loaded'); t0 = time.time()
out = dict(ref=REF, psis=PS, windows=WS, sets={})
for d, bt, mir in SETS:
    mir = mir == '1'; info = json.load(open(os.path.join(HERE, f'build25_{bt}.json'))); rec = dict(dir=d, btag=bt, mirror=mir, twist_built=info['twist_offset'])
    dC = []
    for k in range(9):
        X = lC(d, k, mir); X -= lC(REF, k, False); lo, hi = ext(X); dC.append(max(-lo, hi)); del X
    rec['dC_op'] = dC; rec['sup_psi_dG_bound'] = float(sum(dC)); rows = []
    for p in PS:
        Gt = G(d, p, mir); Gr = G(REF, p, False); Gr -= Gt; lo, hi = ext(Gr); del Gr; row = dict(psi=p, dG_op=max(-lo, hi))
        for k, L in Ls.items():
            A = Gt + L; row[k] = lmin(A); del A
        row['G_only'] = lmin(Gt.copy()); del Gt; rows.append(row); print(bt, row, 'wall', round(time.time() - t0), flush=True)
    rec['rows'] = rows; out['sets'][bt] = rec
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t0)
json.dump(out, open(os.path.join(HERE, f'check26_{TAG}.json'), 'w'), indent=1); print('DONE', json.dumps({k: (v['sup_psi_dG_bound']) for k, v in out['sets'].items()}), flush=True); res('end')
