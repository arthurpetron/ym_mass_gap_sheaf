"""A25 K-real multi-psi multiplier search at an off-centre twist (NUMERIC; certificate only via verify25.py):
maximise min_j lambda_min(G'(psi_j) + L') over constant K-real L' in V_perp, by smoothed projected spectral ascent (A24 ascent24.py, now real,
several psi): direction D' = S' - U^* P_V(U S' U^*) U, S' = sum softmin-weighted v v^T over the bottom k eigenpairs at every grid psi; backtracking.
usage: solve25.py Lspec psi1,psi2,... iters outname   (env DATA25, BTAG, TAG).  Writes DATA25/<outname>.bin (raw float64, NOT committed)."""
import numpy as np, sys, os, json, time, resource
import scipy.linalg as sl
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from common25 import *
spec, ps, iters, outname = sys.argv[1], [float(x) for x in sys.argv[2].split(',')], int(sys.argv[3]), sys.argv[4]; TAG = os.environ.get('TAG', 's')
for j, p in enumerate(ps):
    G = Gp(p); G.tofile(os.path.join(DATA25, f'solveG_{j}.bin')); del G
def Gj(j): return np.fromfile(os.path.join(DATA25, f'solveG_{j}.bin'), dtype=np.float64).reshape(n, n)
L = loadL(spec); res('start'); t0 = time.time()
def lmin1(A): return float(sl.eigh(A, eigvals_only=True, subset_by_index=[0, 0], driver='evr', overwrite_a=True, check_finite=False)[0])
def obj(Lc):
    vals = []
    for j in range(len(ps)):
        A = Gj(j); A += Lc; vals.append(lmin1(A)); del A
    return min(vals), vals
best, vals = obj(L); log = [dict(it=0, obj=best, per_psi=vals)]; print('start', best, vals, flush=True); kk = 16; eta = 2e-6
for it in range(1, iters + 1):
    EV = []; VV = []
    for j in range(len(ps)):
        A = Gj(j); A += L; ev, V = sl.eigh(A, subset_by_index=[0, kk - 1], driver='evr', overwrite_a=True, check_finite=False); del A; EV.append(ev); VV.append(V)
    allev = np.concatenate(EV); e0 = allev.min(); T = max(1e-8, 0.5 * (np.sort(allev)[min(8, len(allev) - 1)] - e0))
    Mr = np.zeros((n, n)); Mi = np.zeros((n, n)); S = np.zeros((n, n)); wsum = 0.0
    for ev, V in zip(EV, VV):
        wt = np.exp(-(ev - e0) / T); wsum += wt.sum(); S += (V * wt) @ V.T
        u = Q[:, :npl] @ V[:npl] + 1j * (Q[:, npl:] @ V[npl:]); M = (u * wt) @ u.conj().T; Mr += M.real; Mi += M.imag; del M, u
    S /= wsum; Mr /= wsum; Mi /= wsum
    Pr = dd.PVfull(Mr); del Mr; Pim = dd.PVfull(Mi); del Mi; Pk, lk = kreal(Pr, Pim); del Pr, Pim
    S -= Pk; del Pk; S /= np.linalg.norm(S)
    def trial(f): return obj(L + (f * eta) * S)
    o1, v1 = trial(1.0)
    if o1 > best:
        o2, v2 = trial(2.0)
        if o2 > o1: L += (2 * eta) * S; best, vals = o2, v2; eta *= 2
        else: L += eta * S; best, vals = o1, v1
    else:
        oh, vh = trial(0.3)
        if oh > best: L += (0.3 * eta) * S; best, vals = oh, vh; eta *= 0.3
        else: eta *= 0.1
    del S
    log.append(dict(it=it, obj=best, per_psi=vals, eta=eta, T=T, kreal_leak=lk, wall=round(time.time() - t0))); print(log[-1], flush=True)
    L.tofile(os.path.join(DATA25, outname + '.bin'))
    if eta < 1e-11: break
r_ = resource.getrusage(resource.RUSAGE_SELF)
json.dump(dict(spec=spec, psis=ps, out=outname, final_obj=best, final_per_psi=vals, iters=len(log) - 1, log=log, cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024,
               note='NUMERIC search; certificate via verify25.py'), open(os.path.join(HERE, f'solve25_{TAG}.json'), 'w'), indent=1); res('end')
