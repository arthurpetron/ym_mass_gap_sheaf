"""A156 (a157_admm.py): a60_admm.py with ONE change: if env GPATH is set, G is read from that file (a stored corner matrix, e.g. a transported Gt) instead of Gp(psi) from DATA25.  A60 docstring follows.
A60 (= A59 a59_admm.py + optional dual warm start WARMZ=Zs.bin (trace-normalized Z in V from the previous run) and early stop STOPLB=x once the
certified primal LB >= x; everything else identical).  A59 docstring follows.
A59 (= A58 a58_admm.py with psi from env PSI, default pi/2; run with ADAPT=0 for fixed rho): full-rank ADMM / Douglas-Rachford for the interior SDP at c = 0.715 (K-real basis, n = 2744):
  p* = min { <G',X> : X >= 0, tr X = 1, P_V X = X }  =  max { lambda_min(G' + L) : L = L^T K-real, P_V L = 0 }.
Iterates kept in 'L-form' (rho-invariant): H = G' + L, L = rho * U_perp.  Since Z in V and U in V-perp after step 1:
  X <- Proj_{psd, tr 1}( Z - H/rho )        (top-k eigh with exactness check on the simplex threshold)
  Y = P_V X  (exact, via rank-r lift + U1 mode contractions + block kreal);  Z <- a*Y + (1-a)*Z;  H <- H + rho*a*(X - Y)
Certificates (rigorous* (float), every CHK iters and at end):
  primal  p* >= lambda_min(G' + L_c), L_c = L - P_V L (cleaned), full eigvalsh;
  dual    p* <= (<G',Zs> + d trG')/(1 + n d), Zs = sym(Z)/tr, d = max(0, -lambda_min(Zs)) (A57 identity-shift lemma, needs Zs in V, I in V).
usage: a58_admm.py MODE OUTDIR [WARM_L.bin RHO0 ITERS BUDGET_S ALPHA]   MODE in {bench, run}"""
import numpy as np, scipy.linalg as sl, sys, os, json, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from common25 import n, dd, rotor_parts, kreal, res, Gp, Q, npl, Pi1
t00 = time.time(); MODE = sys.argv[1]; OUT = sys.argv[2]; os.makedirs(OUT, exist_ok=True); psi = float(os.environ.get('PSI', repr(np.pi / 2)))
w_, Wv = np.linalg.eigh(Pi1); U1 = np.ascontiguousarray(Wv[:, w_ > 0.5]); r1 = U1.shape[1]
Qp = np.ascontiguousarray(Q[:, :npl]); Qm = np.ascontiguousarray(Q[:, npl:])
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def sv(p, A): np.ascontiguousarray(A, dtype=np.float64).tofile(p)
def PVo(M):
    """exact P_V = Pi1^{(x)3} on a real n x n matrix in the original basis via U1 (196 x 55) mode contractions."""
    T = np.ascontiguousarray(M.reshape(14, 14, 14, 14, 14, 14).transpose(0, 3, 1, 4, 2, 5)).reshape(196, 196, 196)
    T = np.tensordot(U1, T, axes=([0], [0]))          # a, m2, m3
    T = np.tensordot(T, U1, axes=([1], [0]))          # a, m3, b
    T = np.tensordot(T, U1, axes=([1], [0]))          # a, b, c   (55^3)
    T = np.tensordot(U1, T, axes=([1], [0]))          # m1, b, c
    T = np.tensordot(T, U1, axes=([1], [1]))          # m1, c, m2
    T = np.tensordot(T, U1, axes=([1], [1]))          # m1, m2, m3
    return np.ascontiguousarray(T.reshape(14, 14, 14, 14, 14, 14).transpose(0, 2, 4, 1, 3, 5)).reshape(n, n)
def kreal_f(Pr, Pim):
    """block kreal: Gk = [[Q+^T Pr Q+, (Q-^T Pim Q+)^T], [Q-^T Pim Q+, Q-^T Pr Q-]] (Pr sym, Pim antisym)."""
    Gk = np.empty((n, n)); Gk[:npl, :npl] = Qp.T @ (Pr @ Qp); Gk[npl:, npl:] = Qm.T @ (Pr @ Qm)
    B = Qm.T @ (Pim @ Qp); Gk[npl:, :npl] = B; Gk[:npl, npl:] = B.T; return Gk
def rotor_f(Lk):
    Mr = Qp @ (Lk[:npl, :npl] @ Qp.T); Mr += Qm @ (Lk[npl:, npl:] @ Qm.T)
    A = Qm @ (Lk[npl:, :npl] @ Qp.T); Mi = A - A.T; del A; return Mr, Mi
def PVk(Lk):
    Lk = 0.5 * (Lk + Lk.T); Mr, Mi = rotor_f(Lk); Pr = PVo(Mr); del Mr; Pim = PVo(Mi); del Mi
    Z = kreal_f(Pr, Pim); del Pr, Pim; return 0.5 * (Z + Z.T)
def PVlow(V, s):
    """P_V(V diag(s) V^T) for K-real V (n x r): lift Ar = Q+ V+, Ai = Q- V-; Mr = Ar S Ar^T + Ai S Ai^T, Mi = Ai S Ar^T - Ar S Ai^T."""
    Ar = Qp @ V[:npl]; Ai = Qm @ V[npl:]
    Mr = (Ar * s) @ Ar.T; Mr += (Ai * s) @ Ai.T; Pr = PVo(Mr); del Mr
    Mi = (Ai * s) @ Ar.T; Mi -= Mi.T.copy(); Pim = PVo(Mi); del Mi
    Z = kreal_f(Pr, Pim); del Pr, Pim; return 0.5 * (Z + Z.T)
def simplex(y):
    u = np.sort(y)[::-1]; cs = np.cumsum(u) - 1; k = np.nonzero(u - cs / np.arange(1, len(u) + 1) > 0)[0][-1]; return cs[k] / (k + 1)
out = dict(mode=MODE, n=n, psi=psi, rank_U1=r1, DATA25=os.environ.get('DATA25'))
if MODE == 'bench':
    rng = np.random.default_rng(58); M = rng.standard_normal((n, n)); M = M + M.T
    t = time.time(); P_old = dd.PVfull(M); out['t_PVfull_old'] = time.time() - t
    t = time.time(); P_new = PVo(M); out['t_PVo_new'] = time.time() - t
    out['PVo_vs_old_fro'] = float(np.linalg.norm(P_new - P_old)); out['PVo_vs_old_rel'] = out['PVo_vs_old_fro'] / float(np.linalg.norm(P_old))
    out['PVo_idem'] = float(np.linalg.norm(PVo(P_new) - P_new) / np.linalg.norm(P_new)); del M, P_old, P_new
    # K-real: compare against A57 route
    Y = rng.standard_normal((n, n)); Y = Y + Y.T
    t = time.time(); Mr, Mi = rotor_parts(Y); Pr = dd.PVfull(Mr); Pim = dd.PVfull(Mi); del Mr, Mi; Zo, lk = kreal(Pr, Pim); Zo = 0.5 * (Zo + Zo.T); del Pr, Pim; out['t_PVk_old'] = time.time() - t; out['kleak_old'] = lk
    t = time.time(); Zn = PVk(Y); out['t_PVk_new'] = time.time() - t; out['PVk_vs_old_fro'] = float(np.linalg.norm(Zn - Zo)); out['PVk_rel'] = out['PVk_vs_old_fro'] / float(np.linalg.norm(Zo)); del Zo, Zn, Y
    G = Gp(psi); G = 0.5 * (G + G.T); out['G_fro'] = float(np.linalg.norm(G)); out['Pperp_G_fro'] = float(np.linalg.norm(G - PVk(G)))
    V = np.linalg.qr(rng.standard_normal((n, 20)))[0]; s = rng.random(20); s /= s.sum()
    t = time.time(); Zl = PVlow(V, s); out['t_PVlow_r20'] = time.time() - t; out['PVlow_vs_PVk'] = float(np.linalg.norm(Zl - PVk((V * s) @ V.T)))
    for k in [40, 160]:
        A = G.copy(); t = time.time(); sl.eigh(A, subset_by_index=[n - k, n - 1], driver='evr', overwrite_a=True, check_finite=False); out[f't_eigh_top{k}'] = time.time() - t
    A = G.copy(); t = time.time(); e = sl.eigvalsh(A, overwrite_a=True, check_finite=False); out['t_eigvalsh_full'] = time.time() - t; out['lmin_G'] = float(e[0])
    A = G.copy(); t = time.time(); sl.eigh(A, driver='evd', overwrite_a=True, check_finite=False); out['t_eigh_full_evd'] = time.time() - t
    del A; r_ = resource.getrusage(resource.RUSAGE_SELF); out['maxrss_MiB'] = r_.ru_maxrss / 1024
    json.dump(out, open(f'{OUT}/bench.json', 'w'), indent=1); print(json.dumps(out, indent=1)); res('end'); sys.exit(0)
# ---- run ----
WARM = sys.argv[3]; rho = float(sys.argv[4]); ITERS = int(sys.argv[5]); BUDGET = float(sys.argv[6]); al = float(sys.argv[7]); CHK = int(os.environ.get('CHK', '10'))
G = ld(os.environ['GPATH']) if os.environ.get('GPATH') else Gp(psi); G = 0.5 * (G + G.T); sv(f'{OUT}/G.bin', G); trG = float(np.trace(G))
H = ld(WARM); H = 0.5 * (H + H.T); out['warm_PV_fro'] = float(np.linalg.norm(PVk(H))); H += G; del G
Z = np.zeros((n, n)) if not os.environ.get('WARMZ') else ld(os.environ['WARMZ']); Z = 0.5 * (Z + Z.T); out['warmZ'] = os.environ.get('WARMZ'); out['warmZ_perp'] = float(np.linalg.norm(Z - PVk(Z))) if os.environ.get('WARMZ') else 0.0
STOPLB = float(os.environ.get('STOPLB', 'inf')); k = int(os.environ.get('K0', '60')); hist = []; best = dict(LB=-np.inf, UB=np.inf); out.update(warm=WARM, rho0=rho, alpha=al, trG=trG)
def check(it):
    G = ld(f'{OUT}/G.bin'); L = H - G; PL = PVk(L); L -= PL; pl0 = float(np.linalg.norm(PL)); del PL; pl = float(np.linalg.norm(PVk(L)))
    S = G + L; e = sl.eigvalsh(S, overwrite_a=True, check_finite=False); LB = float(e[0]); del S
    Zs = 0.5 * (Z + Z.T); tz = float(np.trace(Zs)); Zs /= tz; zp = float(np.linalg.norm(Zs - PVk(Zs)))
    gz = float(np.sum(G * Zs)); ez = sl.eigvalsh(Zs.copy(), overwrite_a=True, check_finite=False); d = max(0.0, -float(ez[0])); UB = (gz + d * trG) / (1 + n * d)
    c = dict(it=it, LB=LB, low3=[float(x) for x in e[:3]], PVL_before=pl0, PVL_after=pl, L_fro=float(np.linalg.norm(L)), UB=UB, gZ=gz, d=d, trZ=tz, Zperp=zp, Zrank_pos=int((ez > 1e-12).sum()))
    if LB > best['LB']: best.update(LB=LB, LB_it=it, PVL=pl); sv(f'{OUT}/L.bin', L)
    if UB < best['UB']: best.update(UB=UB, UB_it=it, Zperp=zp, d=d); sv(f'{OUT}/Zs.bin', Zs)
    del G, L, Zs, e, ez; print('CHK', json.dumps(c), flush=True); return c
chks = []
for it in range(ITERS):
    if time.time() - t00 > BUDGET: break
    tt = time.time()
    while True:
        Y = Z - H / rho; ev, V = sl.eigh(Y, subset_by_index=[n - k, n - 1], driver='evr', overwrite_a=True, check_finite=False); del Y
        th = simplex(ev); 
        if ev[0] - th <= 0 or k >= n: break
        k = min(n, 2 * k)
    s = np.maximum(ev - th, 0); m = s > 0; V = V[:, m]; s = s[m]; r = len(s); k = max(20, min(n, int(1.5 * r) + 10))
    PX = PVlow(V, s); Zo = Z; Z = al * PX + (1 - al) * Zo
    X = (V * s) @ V.T; D = X - PX; del PX
    rp = float(np.linalg.norm(X - Z)); rd = rho * float(np.linalg.norm(Z - Zo)); del Zo, X
    H += (rho * al) * D; del D
    rec = dict(it=it, rho=rho, rank=r, rp=rp, rd=rd, smax=float(s.max()), dt=round(time.time() - tt, 2), wall=round(time.time() - t00, 1))
    hist.append(rec); print('it', json.dumps(rec), flush=True)
    if (it + 1) % CHK == 0:
        chks.append(check(it))
        if chks[-1]['LB'] >= STOPLB: out['stopped_early'] = it; break
    # adaptive rho (Boyd residual balancing on RELATIVE residuals; the L-form iterate is rho-invariant)
    if os.environ.get('ADAPT', '1') == '1' and it >= 2 and it % 3 == 0:
        Lf = float(np.linalg.norm(H - ld(f'{OUT}/G.bin'))); rpr = rp / max(1e-30, float(np.linalg.norm(Z))); rdr = rd / max(1e-30, Lf)
        if rpr > 5 * rdr: rho *= 2
        elif rdr > 5 * rpr: rho *= 0.5
chks.append(check(len(hist) - 1))
out.update(iters=len(hist), hist=hist, checks=chks, best=best)
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
os.remove(f'{OUT}/G.bin'); json.dump(out, open(f'{OUT}/res.json', 'w'), indent=1); print('BEST', json.dumps(best), flush=True); res('end')
