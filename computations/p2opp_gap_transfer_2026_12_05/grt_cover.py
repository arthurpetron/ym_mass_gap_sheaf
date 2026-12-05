"""psi-Lipschitz constant and rigorous* psi-cover for the transfer certificate F(psi) = S + P_V(C(psi) - S) (S from grt_admm).
phi(q(psi)) = sum_{|m|<=2} a_m e^{i m psi} exactly (fit residual recorded), so C(psi) = sum_{|m|<=4} C_m e^{i m psi} with
C_m = sum_{m1-m2=m} R(a_m1) A R(a_m2)^H, and ||F(psi)-F(psi')|| <= Lambda_F |psi-psi'|, Lambda_F = 2 sum_{m=1..4} m ||P_V C_m||_op.
Cover: from psi_k step up/down with radius (lambda_min - eig_err - resid)/Lambda_F.  Usage: grt_cover.py r dual.npz psi_k lo hi"""
import numpy as np, scipy.sparse as sp, scipy.linalg as SL, sys, os, json, time, resource
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from grt_common import *
from elimk import single_Y
r, dual, psk, lo_t, hi_t = float(sys.argv[1]), sys.argv[2], float(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5])
Ys = single_Y()[0]; Bm = np.array([Y.toarray().ravel() for Y in Ys]).astype(complex); Bm /= np.linalg.norm(Bm, axis=1)[:, None]; Pi1 = Bm.T @ Bm.conj()
def to_T(Am): return np.ascontiguousarray(Am.reshape(14, 14, 14, 14, 14, 14).transpose(0, 3, 1, 4, 2, 5)).reshape(196, -1)
def from_T(T): return np.ascontiguousarray(T.reshape(14, 14, 14, 14, 14, 14).transpose(0, 2, 4, 1, 3, 5)).reshape(n, n)
def PVt(T):
    T = Pi1 @ T; T = np.ascontiguousarray(T.reshape(196, 196, 196).transpose(1, 0, 2)).reshape(196, -1); T = Pi1 @ T
    T = np.ascontiguousarray(T.reshape(196, 196, 196).transpose(2, 1, 0)).reshape(196, -1); T = Pi1 @ T
    return np.ascontiguousarray(T.reshape(196, 196, 196).transpose(1, 2, 0)).reshape(196, -1)
def PV(Am): return from_T(PVt(to_T(Am)))
lipf = os.path.join(HERE, f'grt_lip_{r}.json')
if not os.path.exists(lipf):
    J = 16; pj = 2 * np.pi * np.arange(J) / J; Ph = np.array([phis_q(q_of(p))[0] for p in pj]); ms = np.arange(-2, 3)
    Psi = np.exp(1j * np.outer(pj, ms)); a = np.linalg.lstsq(Psi, Ph, rcond=None)[0]; fit = float(np.abs(Psi @ a - Ph).max())   # a[m+2] (14,)
    lip = dict(r=r, fit_resid=fit, op={})
    for m in range(1, 5):
        Cm = np.zeros((n, n), complex)
        for b, k in enumerate(KEYS):
            I = BL.BLK[k]; i0 = BL.IDX4[0, I]; Fi = FIDX[b]; A = r * rd(0, b) - rd(1, b)
            for m1 in range(-2, 3):
                m2 = m1 - m
                if m2 < -2: continue
                P1 = sp.csr_matrix((a[m1 + 2][i0], (Fi, np.arange(len(I)))), shape=(n, len(I))); P2 = sp.csr_matrix((a[m2 + 2][i0], (Fi, np.arange(len(I)))), shape=(n, len(I)))
                X = P1 @ A; Cm += (P2.conj() @ X.T).T
        Cm /= S0; P = PV(Cm); del Cm; lip['op'][m] = float(np.linalg.norm(P, 2)); del P; print('m', m, lip['op'][m], flush=True)
    lip['Lambda_F'] = 2 * sum(m * lip['op'][m] for m in range(1, 5)); json.dump(lip, open(lipf, 'w'), indent=1)
lip = json.load(open(lipf)); LF = lip['Lambda_F']; print('Lambda_F', LF, 'fit', lip['fit_resid'], flush=True)
w = np.load(dual); S = (-float(w['rho']) * w['U']).astype(complex); del w; S = 0.5 * (S + S.conj().T)
def lam(ps):
    (B,), (E,) = build_pair([ps]); Dm = r * B - E - S; del B, E
    T = to_T(Dm); del Dm; Ev = PVt(T); rv = float(np.linalg.norm(PVt(Ev.copy()) - Ev)); F = from_T(Ev); del Ev
    F += S; F = 0.5 * (F + F.conj().T); ev = SL.eigh(F, eigvals_only=True, driver='evr', overwrite_a=True, check_finite=False); del F
    return float(ev[0]), float(10 * n * np.finfo(float).eps * np.abs(ev).max()), rv
def march(start, sgn, stop):
    ps = start; edge = start; pts = []
    while True:
        lm, er, rv = lam(ps); rr = (lm - er - rv) / LF; pts.append(dict(psi=ps, lmin=lm, eig_err=er, resid=rv, radius=rr, g_lower=n * (lm - er - rv))); print(pts[-1], flush=True)
        if rr <= 0 or sgn * (edge - (ps - sgn * rr)) < -1e-15: return edge, pts, False
        edge = ps + sgn * rr
        if (sgn < 0 and edge <= stop) or (sgn > 0 and edge >= stop): return edge, pts, True
        ps = ps + sgn * 1.9 * max(rr, 1e-4)
if psk > lo_t: lo, p1, okd = march(psk, -1, lo_t)
else: lo, p1, okd = lo_t, [], True
hi, p2, oku = march(psk, +1, hi_t)
out = dict(r=r, dual=dual, psik=psk, Lambda_F=LF, reached_low=bool(okd), reached_high=bool(oku), interval=[max(lo, lo_t), min(hi, hi_t)], pts=p1 + p2,
           cpu_s=time.process_time(), maxrss_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024)
print('INTERVAL', out['interval'], flush=True); json.dump(out, open(os.path.join(HERE, f'grt_cover_{psk}_{r}.json'), 'w'), indent=1)
