"""A29 single-psi dual SDP by ADMM in the K-real basis (DATA25, BTAG).  usage: admm29.py Lwarm psi M wall_budget_s TAG
Dual:  min Tr(Y Gpen)  over  Y >= 0, Tr Y = 1, P_V(Y) = Y,   Gpen = G'(c0) + M B,  B = x0 x0^* (K-real, rank 1, from data B28_<tag>.bin).
ADMM split Y (affine: P_V(Y)=Y, Tr Y=1; exact projection Pi_aff(X) = P_V(X) + (1 - Tr P_V X)/n I, valid since P_V(I)=I, P_V self-adjoint)
and Z (PSD; eigh clipping).  Warm start from the primal ascent L (V_perp):  Z0 = softmin bottom eigvecs of Gpen+L,  rho U0 = -(Gpen + L - lmin I).
Certificate (rigorous* float): Yp = current Y (in V by construction), delta = max(0,-lmin(Yp))(1+1e-9) + 1e-12, Yf = (Yp + delta I)/Tr;  Yf >= 0, Tr Yf = 1, Yf in V.
Then for EVERY L in V_perp and every c >= c0:  lmin(G'(c) + L) <= Tr(Yf G'(c)) = b0 + (c - c0) bB,  bB = x0^* Yf x0 >= 0   (Lemma C / A28 sec 3),
so b0 < 0 gives  c*(t) >= c0 + (-b0)/bB."""
import numpy as np, sys, os, json, resource, time
import scipy.linalg as sl
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
Lfile, psi, Mpen, budget, TAG = sys.argv[1], float(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]), sys.argv[5]
from common25 import *
c0 = float(BINFO['c']); t00 = time.time(); out = dict(btag=BTAG, twist=[np.pi / 2 + BINFO['twist_offset'][0], np.pi / 2 + BINFO['twist_offset'][1]], psi=psi, M=Mpen, Lwarm=Lfile, c0=c0)
Bm = np.fromfile(os.path.join(DATA25, f'B28_{TAG}.bin')).reshape(n, n); eb, vb = sl.eigh(Bm, subset_by_index=[n - 1, n - 1], driver='evr'); del Bm
bvec = vb[:, 0] * np.sqrt(eb[0]); out['x0_norm2'] = float(eb[0]); del vb
G = Gp(psi); trG = float(np.trace(G)); out['trG'] = trG; out['bB_identity'] = float(bvec @ bvec) / n
def trB(Y): return float(bvec @ (Y @ bvec))
Gpen = G; Gpen += Mpen * np.outer(bvec, bvec); del G     # Gpen = G' + M B  (in place);  Tr(Y G') = Tr(Y Gpen) - M bB
def PVk(Yk):
    Mr, Mi = rotor_parts(Yk); Pr = dd.PVfull(Mr); del Mr; Pim = dd.PVfull(Mi); del Mi; Z, _ = kreal(Pr, Pim); del Pr, Pim; return 0.5 * (Z + Z.T)
def proj_aff(X):
    P = PVk(X); P[np.diag_indices(n)] += (1.0 - np.trace(P)) / n; return P
L = np.fromfile(os.path.join(DATA25, Lfile), dtype=np.float64).reshape(n, n); S = Gpen + L; del L
ev, V = sl.eigh(S, subset_by_index=[0, 63], driver='evr', check_finite=False); lam0 = float(ev[0]); out['warm_lmin_GpenL'] = lam0; out['warm_bottom8'] = ev[:8].tolist()
S[np.diag_indices(n)] -= lam0
wt = np.exp(-(ev - ev[0]) / 1e-6); wt /= wt.sum(); Z = (V * wt) @ V.T; del V
rho = float(np.linalg.norm(S) / max(np.linalg.norm(Z), 1e-30)) * float(os.environ.get("RHOF", "0.05")); U = -S / rho; del S; res('init')
out['rho0'] = rho; log = []; certs = []; best = None
def cert(Y, it):
    e0 = float(sl.eigh(Y, eigvals_only=True, subset_by_index=[0, 0], driver='evr', check_finite=False)[0])
    dl = max(0.0, -e0) * (1 + 1e-9) + 1e-12; tr = float(np.trace(Y)) + n * dl
    tpen = float(np.sum(Y * Gpen)); tb = trB(Y); tg = tpen - Mpen * tb
    b0 = (tg + dl * trG) / tr; bB = (tb + dl * out['x0_norm2']) / tr
    r = dict(it=it, Y_lmin=e0, delta=dl, trY=float(np.trace(Y)), TrYG=tg, b0=b0, bB=bB, cstar_lb=(c0 - b0 / bB) if b0 < 0 else None, cpu=time.process_time(), wall=time.time() - t00)
    print('cert', r, flush=True); return r
it = 0
while time.time() - t00 < budget:
    W = Z - U - Gpen / rho; Y = proj_aff(W); del W
    W = Y + U; e, Qv = np.linalg.eigh(W); Zn = (Qv * np.maximum(e, 0)) @ Qv.T; del Qv
    U = W - Zn; del W
    rp = float(np.linalg.norm(Y - Zn)); rd = float(rho * np.linalg.norm(Zn - Z)); Z = Zn; del Zn; it += 1
    obj = float(np.sum(Z * Gpen)) / float(np.trace(Z))
    info = dict(it=it, rp=rp, rd=rd, rho=rho, objZ=obj, wall=time.time() - t00); log.append(info); print(info, flush=True)
    if it % 4 == 0 or time.time() - t00 > budget:
        r = cert(Y, it); certs.append(r)
        if best is None or (r['b0'] < 0 and (best['b0'] >= 0 or (r['cstar_lb'] or 0) > (best['cstar_lb'] or 0))) or (best['b0'] >= 0 and r['b0'] < best['b0']):
            best = r; Y.tofile(os.path.join(DATA25, f'Y29_{TAG}_M{Mpen:g}.bin'))
        json.dump(dict(out, it=it, log=log, certs=certs, best=best), open(os.path.join(HERE, f'admm29_{TAG}_M{Mpen:g}.json'), 'w'), indent=1)
    if it % 6 == 0 and it < 200:      # residual balancing
        sp, sd = rp, rd / rho
        if sp > 4 * sd: rho *= 2; U /= 2
        elif sd > 4 * sp: rho /= 2; U *= 2
    del Y
# final rigorous* re-check of the best witness
del U
Y = np.fromfile(os.path.join(DATA25, f'Y29_{TAG}_M{Mpen:g}.bin')).reshape(n, n); dl = best['delta']; Y[np.diag_indices(n)] += dl; Y /= np.trace(Y)
Yv = PVk(Y); out['final_Yf_PVperp_fro'] = float(np.linalg.norm(Y - Yv)); out['final_Yf_sym'] = float(np.abs(Y - Y.T).max()); del Yv
ea = np.linalg.eigvalsh(Y); out['final_Yf_lmin'] = float(ea[0]); out['final_Yf_trace'] = float(np.trace(Y))
tg = float(np.sum(Y * Gpen)) - Mpen * trB(Y); tb = trB(Y); out['final_b0'] = tg; out['final_bB'] = tb; out['final_cstar_lb'] = (c0 - tg / tb) if tg < 0 else None
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00, iters=it)
json.dump(dict(out, log=log, certs=certs, best=best), open(os.path.join(HERE, f'admm29_{TAG}_M{Mpen:g}.json'), 'w'), indent=1)
print(json.dumps({k: v for k, v in out.items()})); res('end')

