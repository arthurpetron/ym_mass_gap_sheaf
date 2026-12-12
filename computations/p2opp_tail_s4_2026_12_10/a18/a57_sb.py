"""A57: proximal SPECTRAL BUNDLE for  p* = max_{L real-sym K-real, P_V L = 0} lambda_min(G' + L)  with a COMPRESSED P_V and a coupled DUAL bound.
Facts used (checked in a57_qptest.py): Pi1 = W W^T (rank 55, orthonormal W); P_V = Pi1^{(x)3} unital, trace preserving, NOT positive; G' = P_V G' (5.6e-18).
Compressed P_V: for complex n-vectors a, b (a = U v, U = Q diag(1, i)), c(a b^*)[a,b,c] = sum W_a(i1,j1) W_b(i2,j2) W_c(i3,j3) a[i] conj(b[j]);  <P_V M, M'> = Re <c(M), c(M')>.
So ||P_perp(V S V^T)||_F^2 = s^T (Dg - Gamma) s is EXACT in the bundle (no full P_V per seed).  One full P_V (from c) + one kreal per step.
Dual: any X >= 0, tr X = 1 gives Xv = (P_V X + d I)/(1 + n d) in V, PSD if d >= -lmin(P_V X); <G', Xv> = (<G', X> + d tr G')/(1 + n d) >= p*.
usage: a57_sb.py PSI BUDGET_S OUTDIR WARM_L.bin    (NUMERIC search; final L re-checked by FULL eigvalsh = rigorous* (float))."""
import numpy as np, scipy.linalg as sl, sys, os, json, time, resource, glob
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from common25 import n, dd, rotor_parts, kreal, res, Gp, Q, npl, Pi1, PV_fro
psi = float(sys.argv[1]); budget = float(sys.argv[2]); OUT = sys.argv[3]; WARM = sys.argv[4]; os.makedirs(OUT, exist_ok=True); t00 = time.time()
KN = int(os.environ.get('KN', '12')); KP = int(os.environ.get('KP', '6')); T0 = float(os.environ.get('T0', '1e-5')); MSER = 0.1
w_, Wv = np.linalg.eigh(Pi1); W = np.ascontiguousarray(Wv[:, w_ > 0.5]); W4 = W.reshape(14, 14, -1); nW = W.shape[1]
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def sv(p, A): np.ascontiguousarray(A, dtype=np.float64).tofile(p)
G = Gp(psi); G = 0.5 * (G + G.T); sv(f'{OUT}/G.bin', G); trG = float(np.trace(G)); del G
def Uv(V): return Q[:, :npl] @ V[:npl] + 1j * (Q[:, npl:] @ V[npl:])
def comp(a, b):
    A = a.reshape(14, 14, 14); B = b.conj().reshape(14, 14, 14)
    X1 = np.tensordot(W4, B, axes=([1], [0]))            # i1,a,j2,j3
    X2 = np.tensordot(A, X1, axes=([0], [0]))            # i2,i3,a,j2,j3
    X3 = np.tensordot(X2, W4, axes=([0, 3], [0, 1]))     # i3,a,j3,b
    return np.tensordot(X3, W4, axes=([0, 2], [0, 1]))   # a,b,c (A57 fix: no transpose)
def expand(c):
    T = np.tensordot(W, c, axes=([1], [0]))              # (i1j1),b,c
    T = np.tensordot(T, W, axes=([1], [1]))              # (i1j1),c,(i2j2)
    T = np.tensordot(T, W, axes=([1], [1]))              # (i1j1),(i2j2),(i3j3)
    return np.ascontiguousarray(T.reshape(14, 14, 14, 14, 14, 14).transpose(0, 2, 4, 1, 3, 5)).reshape(n, n)
def PperpK(V, S):
    """P_perp(V S V^T) in K-real basis, using compressed coefficients."""
    A = Uv(V); c = 0
    for k in range(len(S)):
        for l in range(len(S)):
            if S[k, l] != 0: c = c + S[k, l] * comp(A[:, k], A[:, l])
    M = expand(c); del c; Z, lk = kreal(np.ascontiguousarray(M.real), np.ascontiguousarray(M.imag)); del M
    X = (V @ S) @ V.T; X -= 0.5 * (Z + Z.T); del Z; return 0.5 * (X + X.T)
def eigL(L, k):
    S = ld(f'{OUT}/G.bin'); S += L; ev, V = sl.eigh(S, subset_by_index=[0, k - 1], driver='evr', overwrite_a=True, check_finite=False); return ev, V
def pairs(K): return [(k, l) for k in range(K) for l in range(k, K)]
def gram(V):
    A = Uv(V); K = V.shape[1]; P = pairs(K); E = np.empty((len(P), nW ** 3), dtype=complex)
    for p, (k, l) in enumerate(P):
        e = comp(A[:, k], A[:, l]);
        if k != l: e = e + comp(A[:, l], A[:, k])
        E[p] = e.reshape(-1)
    Gm = (E.conj() @ E.T).real; del E
    Dg = np.array([1.0 if k == l else 2.0 for (k, l) in P]); return Dg, Gm, P
def s2S(s, P, K):
    S = np.zeros((K, K))
    for v, (k, l) in zip(s, P): S[k, l] = S[l, k] = v
    return S
def S2s(S, P): return np.array([S[k, l] for (k, l) in P])
def gradS(g, P, K):
    S = np.zeros((K, K))
    for v, (k, l) in zip(g, P):
        if k == l: S[k, k] = v
        else: S[k, l] = S[l, k] = v / 2
    return S
def proj(al, S):
    w, U = np.linalg.eigh(0.5 * (S + S.T)); y = np.concatenate([w, [al]]); u = np.sort(y)[::-1]; cs = np.cumsum(u) - 1
    rho = np.nonzero(u - cs / np.arange(1, len(u) + 1) > 0)[0][-1]; th = cs[rho] / (rho + 1); y = np.maximum(y - th, 0)
    return y[-1], (U * y[:-1]) @ U.T
def qp(a0, B, Pb, pp, Ht, P, K, t, it=1500):
    """min_{al>=0,S>=0,al+trS=1} al a0 + <B,S> + t/2 (al^2 pp + 2 al <Pb,S> + s^T Ht s)  (FISTA)."""
    Lip = t * (np.linalg.eigvalsh(Ht)[-1] * 2 + pp * 2 + 2 * np.linalg.norm(Pb)) + 1e-30
    al, S = 0.0, np.eye(K) / K; ya, yS = al, S; tk = 1
    for _ in range(it):
        s = S2s(yS, P); ga = a0 + t * (ya * pp + np.sum(Pb * yS)); gS = B + t * (ya * Pb + gradS(Ht @ s, P, K))
        an, Sn = proj(ya - ga / Lip, yS - gS / Lip); tn = (1 + np.sqrt(1 + 4 * tk * tk)) / 2
        ya = an + (tk - 1) / tn * (an - al); yS = Sn + (tk - 1) / tn * (Sn - S); al, S, tk = an, Sn, tn
    s = S2s(S, P); q2 = al * al * pp + 2 * al * np.sum(Pb * S) + s @ Ht @ s
    return al, S, float(max(q2, 0))
L = ld(WARM); L = 0.5 * (L + L.T); out = dict(psi=psi, n=n, KN=KN, KP=KP, trG=trG, warm=WARM, rankW=nW)
ev, V = eigL(L, KN); fc = float(ev[0]); out['init_lmin'] = fc; print('init', fc, 'trG', trG, flush=True); sv(f'{OUT}/L.bin', L)
Pbar = None; gbar = 0.0; t = T0; hist = []; best_dual = dict(D=np.inf); Vb = V; nser = 0; tg = []
Lc = L; del L
while time.time() - t00 < budget - 60:
    tt = time.time(); K = Vb.shape[1]; Dg, Gm, P = gram(Vb); Ht = np.diag(Dg) - Gm; tg.append(time.time() - tt)
    GV = ld(f'{OUT}/G.bin') @ Vb; MG = Vb.T @ GV; ML = MG + Vb.T @ (Lc @ Vb); del GV
    if Pbar is None: a0, Pb, pp = 1e9, np.zeros((K, K)), 0.0
    else: a0 = gbar + float(np.sum(Lc * Pbar)); Pb = Vb.T @ (Pbar @ Vb); pp = float(np.sum(Pbar * Pbar))
    al, S, q2 = qp(a0, ML, Pb, pp, Ht, P, K, t)
    # dual estimate over the bundle (al = 0 branch, no aggregate): min <MG,S> + trG*||P_perp X||_F via mu scan
    for mu in [1e-2, 1e-1, 1, 10, 100, 1e3]:
        _, Sd, qd = qp(1e9, MG, np.zeros((K, K)), 0.0, Ht, P, K, mu * abs(trG), it=600)
        dF = np.sqrt(qd); gx = float(np.sum(MG * Sd)); Dv = (gx + dF * trG) / (1 + n * dF)
        if Dv < best_dual['D']: best_dual = dict(D=Dv, gX=gx, dF=dF, mu=mu, it=len(hist))
        if Dv < 0: sv(f'{OUT}/Vd.bin', Vb); np.save(f'{OUT}/Sd.npy', Sd)
    Pnew = PperpK(Vb, S)
    if Pbar is not None: Pnew += al * Pbar
    gnew = al * gbar + float(np.sum(MG * S)) if Pbar is not None else float(np.sum(MG * S))
    model = float(al * a0 + np.sum(ML * S)) + t * q2 if Pbar is not None else float(np.sum(ML * S)) + t * q2
    Lt = Lc + t * Pnew; evt, Vt = eigL(Lt, KN); ft = float(evt[0])
    ser = ft - fc >= MSER * (model - fc) and ft > fc
    rec = dict(it=len(hist), t=t, f_center=fc, f_trial=ft, model=model, serious=bool(ser), K=K, al=float(al), stepF=float(t * np.linalg.norm(Pnew)), wall=round(time.time() - t00, 1), dual_est=best_dual['D'])
    hist.append(rec); print('it', json.dumps(rec), flush=True)
    Pbar, gbar = Pnew, gnew
    if ser:
        Lc, fc = Lt, ft; sv(f'{OUT}/L.bin', Lc); nser += 1
        if ft - fc > 0.5 * (model - fc): t *= 1.5
    else:
        t *= 0.6
    del Lt
    w, U = np.linalg.eigh(S); keep = Vb @ U[:, ::-1][:, :KP]; Vb, _ = np.linalg.qr(np.hstack([Vt, keep])); del Vt
out.update(iters=len(hist), serious=nser, final_center=fc, hist=hist, best_dual_est=best_dual, t_gram_mean=float(np.mean(tg)))
Lk = ld(f'{OUT}/L.bin'); S_ = ld(f'{OUT}/G.bin'); S_ += Lk; e = np.linalg.eigvalsh(S_); del S_
out['recheck'] = dict(lmin_full=float(e[0]), low5=[float(x) for x in e[:5]], L_PV_fro=PV_fro(Lk), L_sym=float(np.abs(Lk - Lk.T).max()), L_fro=float(np.linalg.norm(Lk)))
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
os.remove(f'{OUT}/G.bin'); json.dump(out, open(f'{OUT}/res.json', 'w'), indent=1); print('RECHECK', json.dumps(out['recheck']), flush=True); res('end')
