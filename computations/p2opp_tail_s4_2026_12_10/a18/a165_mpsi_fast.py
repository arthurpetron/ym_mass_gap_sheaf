"""A165 (a165_mpsi_fast.py): fast disk-free Cholesky-certified Fourier psi-majorant for corner CORNER across all tested layers,
using each layer's exact low-block eigenbasis E_P (from PHASE=basis).  4 passes of 32 Gt() calls (k=1..2, 3..4, 5..6, 7..8); 0 MB Fourier disk; <750 MiB VmSize. U(1)-false."""
import sys, os, math, json, time, resource, gc
import numpy as np, scipy.linalg as sl, scipy.sparse.linalg as ssl
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a114_lib import Gt, n, PI, mem

t00 = time.time()
CORNER = os.environ['CORNER']; KD = os.environ['KD']; EPDIR = os.environ['EPDIR']; OUTJ = os.environ['OUTJ']
layers = [tuple(map(int, x.split('_'))) for x in os.environ['LAYERS'].split(',')]
NF = 32; SP = PI / 32.0; H = 0.5 * SP
EPs = {f'{ja}_{jb}': np.load(f'{EPDIR}/EP_{ja}_{jb}.npy') for ja, jb in layers}

CST = dict(n_chol=0, n_raise=0, n_frob=0, max_mu_over_est=0.0)
def chol_ok(X):
    try: sl.cho_factor(X, lower=True, check_finite=False, overwrite_a=True); CST['n_chol'] += 1; return True
    except np.linalg.LinAlgError: return False

def cert_sym(X):
    fro = float(np.linalg.norm(X)); p = X.shape[0]
    est = float(abs(ssl.eigsh(X, k=1, which='LM', tol=1e-10, return_eigenvectors=False)[0]))
    mu = est * (1 + 1e-3) + 1e-300
    for _ in range(8):
        if chol_ok(mu * np.eye(p) - X) and chol_ok(mu * np.eye(p) + X): break
        mu *= 1.01; CST['n_raise'] += 1
    else: CST['n_frob'] += 1; return fro, est
    CST['max_mu_over_est'] = max(CST['max_mu_over_est'], mu / est if est > 0 else 1.0)
    return min(fro, mu), est

def cert_gram(Gm, fro_est):
    p = Gm.shape[0]
    est = math.sqrt(max(0.0, float(ssl.eigsh(Gm, k=1, which='LA', tol=1e-10, return_eigenvectors=False)[0])))
    mu = est * (1 + 1e-3) + 1e-300
    for _ in range(8):
        if chol_ok(mu * mu * np.eye(p) - Gm): break
        mu *= 1.01; CST['n_raise'] += 1
    else: CST['n_frob'] += 1; return fro_est, est
    CST['max_mu_over_est'] = max(CST['max_mu_over_est'], mu / est if est > 0 else 1.0)
    return min(fro_est, mu), est

def blk_ep(X, Ep):
    # Note: overwrites X in-place to stay well under 1 GiB ulimit -v.
    T = X @ Ep                       # n x r
    Xpp = Ep.T @ T; Xpp = 0.5 * (Xpp + Xpp.T)
    pp = cert_sym(Xpp)
    Tq = T - Ep @ Xpp                # (I - P) X Ep, n x r
    del Xpp
    Gpq = Tq.T @ Tq; Gpq = 0.5 * (Gpq + Gpq.T)
    fro_pq = float(np.linalg.norm(Tq))
    pq = cert_gram(Gpq, fro_pq)
    del Gpq
    X -= T @ Ep.T
    del T
    X -= Ep @ Tq.T
    del Tq
    Y = 0.5 * (X + X.T)
    qq = cert_sym(Y)
    del Y
    gc.collect()
    return dict(PP=pp, PQ=pq, QQ=qq)

RA = {f'{ja}_{jb}': {} for ja, jb in layers}
groups = [[1, 2], [3, 4], [5, 6], [7, 8]]
for ks in groups:
    Aacc = {k: np.zeros((n, n), dtype=np.float64) for k in ks}
    Bacc = {k: np.zeros((n, n), dtype=np.float64) for k in ks}
    for j in range(NF):
        S = Gt(KD, j * PI / NF)
        for k in ks:
            ang = 2.0 * math.pi * k * j / NF
            Aacc[k] += (2.0 / NF) * math.cos(ang) * S
            Bacc[k] += (2.0 / NF) * math.sin(ang) * S
        del S; gc.collect()
    print(f'corner {CORNER} Fourier group {ks} done t={time.time()-t00:.1f}s mem={mem()}MiB', flush=True)
    for k in ks:
        Ak = Aacc.pop(k); Bk = Bacc.pop(k)
        Ak = 0.5 * (Ak + Ak.T); Bk = 0.5 * (Bk + Bk.T)
        gc.collect()
        for ja, jb in layers:
            lk = f'{ja}_{jb}'; DC = 0.5 * (ja + jb) * SP
            c_, s_ = math.cos(2 * k * DC), math.sin(2 * k * DC)
            Ar = c_ * Ak + s_ * Bk
            rA = blk_ep(Ar, EPs[lk])
            del Ar; gc.collect()
            Br = -s_ * Ak + c_ * Bk
            rB = blk_ep(Br, EPs[lk])
            del Br; gc.collect()
            RA[lk][k] = (rA, rB)
        del Ak, Bk; gc.collect()

maj = {}
for ja, jb in layers:
    lk = f'{ja}_{jb}'; mj = dict(psi_interval=[PI/2 + ja*SP, PI/2 + jb*SP], s_psi=SP)
    for b in ('PP', 'PQ', 'QQ'):
        for idx, nm in ((0, 'cert'), (1, 'lanczos_est')):
            mj[f'{b}|{nm}'] = sum((2*k)**2 * min(math.hypot(RA[lk][k][0][b][idx], RA[lk][k][1][b][idx]),
                                                 RA[lk][k][0][b][idx] + RA[lk][k][1][b][idx] * math.sin(min(2*k*H, PI/2)))
                                  for k in range(1, 9))
    maj[lk] = mj

ru = resource.getrusage(resource.RUSAGE_SELF)
out = dict(corner=CORNER, layers=maj, cholesky_stats=CST,
           cpu_s=ru.ru_utime, maxrss_MiB=ru.ru_maxrss/1024, wall_s=time.time()-t00, memavail_end_MiB=mem())
json.dump(out, open(OUTJ, 'w'), indent=1)
print('MPSI DONE', CORNER, {k: {b: round(v[f'{b}|cert'], 7) for b in ('PP', 'PQ', 'QQ')} for k, v in maj.items()}, flush=True)
