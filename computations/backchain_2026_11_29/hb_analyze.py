"""Analysis of glauber_hb_open.py series (W1).  All rates are estimated UPPER bounds on the gauge-invariant
spectral gap gamma of the dynamics (reversibility: for any v, <v,P_t v>/<v,P_t0 v> <= exp(-gamma (t-t0))).
Channels: k0 (5 plane-summed fields) and k1 (10 ops: fields x {planes containing, not containing the axis}), k1 pooled over the 4 axes:
 (A) variational bound  g_A(t) = -ln lambda_max[C(0)^{-1/2} C(t) C(0)^{-1/2}] / t   (max over the whole span);
 (B) GEVP-optimised operator v* = top eigenvector of C(t1) v = lambda C(t0) v (t0 = 0.5, t1 = 2), then
     rho*(t) = v*.C(t)v* / v*.C(0)v*, local effective rate E(t) = ln(rho*(t)/rho*(t+1)) (unit spacing),
     and the late-window value: error-weighted mean of E(t) over t in [4,8] (only t with rho*(t+1) > 3 sigma).
 (C) two-exponential fit of rho*(t), t in [0.5, t_max(3 sigma)]: rho = A e^{-E1 t} + (1-A) e^{-E2 t}, E1 < E2
     (grid search E1 in [0.01,1.5] step 0.01, E2 in [0.2,6] step 0.1; jackknife error on E1).
Errors: delete-one jackknife over NB = 20 contiguous blocks (whole pipeline repeated per sample).
Usage: python3 -P hb_analyze.py FILE.npz [...]"""
import sys, math
import numpy as np
NB = 20
TL = [0, 0.5] + [float(t) for t in range(1, 13)]
def corr_blocks(x, lags):
    """x: T x n (centred). returns S[b, k, i, j] = sum over s in block b of x_s,i x_{s+lag_k},j (symmetrised), counts."""
    T, n = x.shape; bl = T // NB
    S = np.zeros((NB, len(lags), n, n)); N = np.zeros((NB, len(lags)))
    for k, lg in enumerate(lags):
        for b in range(NB):
            s0, s1 = b*bl, min((b+1)*bl, T - lg)
            if s1 <= s0: continue
            a = x[s0:s1]; c = x[s0+lg:s1+lg]
            m = a.T @ c; S[b, k] = 0.5*(m + m.T); N[b, k] = s1 - s0
    return S, N
def whiten(C0, tol=1e-2):
    d, V = np.linalg.eigh(C0); keep = d > tol*d.max()
    return V[:, keep]/np.sqrt(d[keep])
def pipeline(C):
    """C: lags x n x n. returns gA(t), rho*(t)."""
    Wm = whiten(C[0])
    lam = np.array([np.linalg.eigvalsh(Wm.T @ C[k] @ Wm).max() for k in range(len(TL))])
    k05, k2 = TL.index(0.5), TL.index(2.0)
    W5 = whiten(C[k05]); d, V = np.linalg.eigh(W5.T @ C[k2] @ W5); v = W5 @ V[:, -1]
    rho = np.array([v @ C[k] @ v for k in range(len(TL))])/(v @ C[0] @ v)
    return lam, rho
PLANES = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
def proj_k0():
    M = np.zeros((30, 5))
    for p in range(6):
        for f in range(5): M[p*5+f, f] = 1
    return M
def proj_k1(a):
    M = np.zeros((30, 10))
    for p, pl in enumerate(PLANES):
        for f in range(5): M[p*5+f, f + (0 if a in pl else 5)] = 1
    return M
def analyse(fn):
    """Symmetry-reduced bases: k0 -> plane-summed (A1) combination of each of the 5 fields (5 ops);
    k1 -> for each field, planes containing / not containing the momentum axis (10 ops), correlation
    matrices POOLED over the 4 equivalent axes (4x statistics)."""
    z = np.load(fn); obs = z['obs'].astype(np.float64); dt = float(z['dt'])
    lags = [int(round(t/dt)) for t in TL]
    out = []
    for name, groups in [('k0', [(0, proj_k0())]), ('k1(pooled 4 axes)', [(1+a, proj_k1(a)) for a in range(4)])]:
        S = N = 0
        for ch, M in groups:
            x = obs[:, ch, :] @ M; x = x - x.mean(0)
            s_, n_ = corr_blocks(x, lags); S = S + s_; N = N + n_
        def norm(C):
            d = np.sqrt(np.diag(C[0])); return C/np.outer(d, d)[None]
        full = norm(S.sum(0)/N.sum(0)[:, None, None])
        jk = [norm((S.sum(0) - S[b])/(N.sum(0) - N[b])[:, None, None]) for b in range(NB)]
        lam, rho = pipeline(full)
        J = [pipeline(c) for c in jk]
        lamJ = np.array([j[0] for j in J]); rhoJ = np.array([j[1] for j in J])
        jerr = lambda a: np.sqrt((NB-1)*((a - a.mean(0))**2).mean(0))
        out.append((name, lam, jerr(lamJ), rho, jerr(rhoJ), rhoJ))
    return z, out
def fit2(t, r, e):
    best = None
    for E1 in np.linspace(0.01, 1.5, 150):
        for E2 in np.linspace(0.2, 6.0, 59):
            if E2 <= E1: continue
            a1, a2 = np.exp(-E1*t), np.exp(-E2*t)
            # rho = A a1 + (1-A) a2 -> (rho - a2) = A (a1 - a2); weighted LS in A
            wgt = 1/e**2; d = a1 - a2
            A = np.sum(wgt*d*(r - a2))/np.sum(wgt*d*d); A = min(max(A, 0), 1)
            chi = np.sum(wgt*(r - a2 - A*d)**2)
            if best is None or chi < best[0]: best = (chi, E1, E2, A)
    return best
for fn in sys.argv[1:]:
    z, out = analyse(fn)
    print(f"=== {fn}  G={z['G']} coupling={float(z['cpl']):.4f} L={int(z['L'])} samples={z['obs'].shape[0]} dt={float(z['dt'])}")
    for ch, lam, elam, rho, erho, rhoJ in out:
        ti = np.array(TL)
        gA = []
        for k in range(1, len(TL)):
            if lam[k] > 3*elam[k]:
                gA.append(f"t={TL[k]:g}:{-math.log(lam[k])/TL[k]:.3f}±{elam[k]/(lam[k]*TL[k]):.3f}")
        # effective rates of rho* at unit spacing
        idx = [TL.index(float(t)) for t in range(1, 13)]
        E, eE, tt = [], [], []
        for a, b in zip(idx[:-1], idx[1:]):
            if rho[b] > 3*erho[b] and rho[a] > 0:
                Ej = np.log(rhoJ[:, a]/np.clip(rhoJ[:, b], 1e-12, None))
                E.append(math.log(rho[a]/rho[b])); eE.append(math.sqrt((NB-1)*((Ej - Ej.mean())**2).mean())); tt.append(TL[a])
        late = [(e, s_) for t, e, s_ in zip(tt, E, eE) if 4 <= t <= 8]
        if late:
            w_ = np.array([x[1] for x in late])**-2.0; m_ = float(np.sum(w_*np.array([x[0] for x in late]))/w_.sum())
            plat = f"{m_:.3f}±{w_.sum()**-0.5:.3f} ({len(late)} pts, t in [4,8])"
        else: plat = "n/a"
        tmax = max([TL[k] for k in range(1, len(TL)) if rho[k] > 3*erho[k]] + [0.5])
        sel = [k for k in range(1, len(TL)) if TL[k] <= tmax]
        f2 = fit2(ti[sel], rho[sel], np.maximum(erho[sel], 1e-4))
        E1J = np.array([fit2(ti[sel], rhoJ[b][sel], np.maximum(erho[sel], 1e-4))[1] for b in range(NB)])
        eE1 = math.sqrt((NB-1)*((E1J - E1J.mean())**2).mean())
        print(f"  {ch:9s} (A) {' '.join(gA[-3:]) if gA else 'unres.'}")
        print(f"  {'':9s} (B) rho*: " + ' '.join(f"{TL[k]:g}:{rho[k]:.4f}±{erho[k]:.4f}" for k in range(2, len(TL)) if TL[k] in (1, 2, 4, 6, 8, 10, 12)))
        print(f"  {'':9s}     E(t): " + ' '.join(f"{t:g}:{e:.3f}±{s:.3f}" for t, e, s in zip(tt, E, eE)) + f"  late-window E={plat}")
        ub = [f"t={TL[k]:g}:{-math.log(rho[k])/TL[k]:.3f}±{erho[k]/(rho[k]*TL[k]):.3f}" for k in range(2, len(TL)) if rho[k] > 3*erho[k]]
        print(f"  {'':9s}     bound -ln rho*(t)/t at largest resolved t: {ub[-1] if ub else 'unres.'}")
        print(f"  {'':9s} (C) 2-exp fit t<= {tmax:g}: E1={f2[1]:.3f}±{eE1:.3f} E2={f2[2]:.2f} A={f2[3]:.3f} chi2={f2[0]:.1f}/{len(sel)-3}")
