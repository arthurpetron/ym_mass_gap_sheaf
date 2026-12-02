"""Static-twist point certificate (model: P2opp, PW s<=2, w=0.779, symmetrised M; 8-step block B = K (M K)^7).
For each centre th = (pi/2+a, pi/2+b):
 (C) per charge block: float T-hat, eigh -> (L, V); a-priori float bounds alpha, f, r -> beta >= ||T - V L V^*||;
     eta = 7 beta (l0+beta)^6 + 7 f l0^7 (1+f)^3 + cut s0 (1+f)  >=  || T^7 - V_kept L_kept^7 V_kept^* ||  (dropped modes in eta).
 Lemma (CS):  with Q = Kh (V_{>=1,kept} |L|^7 V^* + eta I) Kh  we have  -Q <= B - s0 u0 u0^* <= Q,  hence
     |B(x,y)/(s0 u0(x) u0(y)) - 1| <= sqrt(h(x) h(y)),  h = Phi^* Q Phi / (s0 |u0|^2),  and  Delta(B) <= 4 artanh(sup h).
 (B-slice) sup over the off-diagonal slice of h <= c, certified by  c D - N >= 0  (trig polynomial, grid + 2nd-order remainder,
     adaptive refinement of failing cells).
Conclusion at the centre:  Delta(B_th) <= 4 artanh(c)  CONDITIONAL on the slice conjecture (sup over SU(2)^4 = sup over slice).
STATUS: rigorous under the standard floating-point error model for the spectral step; trig-poly positivity rigorous up to a
generous float-rounding allowance; truncation s<=2 is a model assumption."""
import numpy as np, sys, json, time
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01')
from blocks import *
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_cert_2026_12_01'); import fastphi as FP
u_ = 2.0 ** -53
def gam(k): return k * u_ / (1 - k * u_)
NORM2 = float(sum((s_ + 1) ** 2 * P.net.w ** P.net.c[P.net.idx.index((s_, 0, 0))] for s_ in range(3)) ** 4)
L8 = 8; _ph = np.arange(L8) * 2 * np.pi / L8; _q = np.zeros((L8, 4)); _q[:, 2] = np.cos(_ph); _q[:, 3] = np.sin(_ph)
_F = np.fft.fft(FP.phis(_q), axis=0) / L8; assert np.abs(_F[[3, 4, 5]]).max() < 1e-13
MS = [-2, -1, 0, 1, 2]; Fm = np.array([_F[m % L8] for m in MS]); F1 = Fm.sum(0)
def spectral(th, cut):
    A4 = pair_mats(th); order = [(0, 0)] + [k for k in BLK if k != (0, 0)]; modes = []; l0 = None; worst = dict(alpha=0, f=0, r=0, beta=0)
    ev = []
    for key in order:
        I = BLK[key]; nb = len(I); Bs = [restrict(A4[k], AX[k], I) for k in range(4)]
        That = kh[I][:, None] * (0.5 * (Bs[3] @ Bs[2] @ Bs[1] @ Bs[0] + Bs[0] @ Bs[1] @ Bs[2] @ Bs[3])) * kh[I][None, :]
        Ab = [np.abs(x) for x in Bs]; absprod = np.linalg.norm(Ab[3] @ Ab[2] @ Ab[1] @ Ab[0]); del Ab, Bs
        alpha = (4e-14 + gam(4 * nb + 8)) * absprod * kh[I].max() ** 2 * 1.01
        lam, V = np.linalg.eigh(That)
        f = np.linalg.norm(V.conj().T @ V - np.eye(nb)) + gam(nb) * np.linalg.norm(V) ** 2
        r = np.linalg.norm(That @ V - V * lam) + gam(nb) * np.linalg.norm(That) * np.linalg.norm(V)
        lmax = np.abs(lam).max(); beta = alpha + (r + np.sqrt(1 + f) * lmax * f) / np.sqrt(1 - f)
        for k_, v_ in dict(alpha=alpha, f=f, r=r, beta=beta).items(): worst[k_] = max(worst[k_], v_)
        if l0 is None: l0 = lmax
        o = np.argsort(-np.abs(lam)); lam = lam[o]; V = V[:, o]
        s = lam ** 7; keep = np.abs(s) >= cut * l0 ** 7; ev.append(lam)
        if keep.any(): modes.append((key, I, (kh[I][:, None] * V[:, keep]).copy(), s[keep]))
        del That, V
    allev = np.sort(np.abs(np.concatenate(ev)))[::-1]; assert allev[0] == l0, 'Perron not in (0,0)'
    s0 = l0 ** 7; b, f = worst['beta'], worst['f']
    eta = 7 * b * (l0 + b) ** 6 + 7 * f * l0 ** 7 * (1 + f) ** 3 + cut * s0 * (1 + f)
    return modes, s0, l0, eta, worst, allev
def slice_poly(modes, s0, eta, G):
    def coeffs(key, I, col):
        X = np.zeros(n, complex); X[I] = col; X = X.reshape((d,) * 4)
        return np.einsum('abcd,a,mb,nc,pd->mnp', X, F1, Fm, Fm, Fm, optimize=True)
    def on_grid(C5):
        A = np.zeros((G, G, G), complex)
        for i, m in enumerate(MS):
            for j, n_ in enumerate(MS):
                for k, p in enumerate(MS): A[m % G, n_ % G, p % G] = C5[i, j, k]
        return np.fft.ifftn(A) * G ** 3
    Nv = 0; Dv = None
    for key, I, U, s in modes:
        for col in range(U.shape[1]):
            w = np.abs(on_grid(coeffs(key, I, U[:, col]))) ** 2
            if key == (0, 0) and col == 0: Dv = s0 * w
            else: Nv = Nv + abs(s[col]) * w
    return Dv, Nv + eta * NORM2
def cert_poly(Dv, Nv, c, G):
    P = c * Dv - Nv; Pc = np.fft.fftn(P) / G ** 3; mm = np.fft.fftfreq(G, 1 / G)
    big = (np.abs(mm)[:, None, None] > 4) | (np.abs(mm)[None, :, None] > 4) | (np.abs(mm)[None, None, :] > 4)
    assert np.abs(Pc[big]).max() < 1e-9 * np.abs(Pc).max(); Pc[big] = 0
    MM = np.abs(mm)[:, None, None] + np.abs(mm)[None, :, None] + np.abs(mm)[None, None, :]
    S0 = np.abs(Pc).sum(); M2 = (np.abs(Pc) * MM ** 2).sum(); r = np.pi / G
    gx = [np.fft.ifftn(Pc * 1j * mm.reshape(sh)) * G ** 3 for sh in [(G, 1, 1), (1, G, 1), (1, 1, G)]]
    lower = P.real - sum(np.abs(g.real) for g in gx) * r - 0.5 * M2 * r ** 2 - 4e-12 * S0
    bad = np.argwhere(lower <= 0)
    # adaptive refinement of failing cells: direct evaluation from the 9^3 coefficients on a 2*R+1 sub-grid
    idx = np.r_[0:5, G - 4:G]; Csm = Pc[np.ix_(idx, idx, idx)]; fr = mm[idx]
    refined_ok = True; nref = 0
    for cell in bad[:2000]:
        x0 = cell * 2 * np.pi / G; R = 8; h_ = r / R
        off = (np.arange(-R, R + 1)) * h_ * 2 / 2
        pts = np.array(np.meshgrid(x0[0] + off, x0[1] + off, x0[2] + off, indexing='ij')).reshape(3, -1).T
        E = np.exp(1j * (pts[:, 0, None, None, None] * fr[None, :, None, None] + pts[:, 1, None, None, None] * fr[None, None, :, None] + pts[:, 2, None, None, None] * fr[None, None, None, :]))
        val = np.real((E * Csm).sum((1, 2, 3)))
        gr = [np.real((E * Csm * 1j * fr.reshape(sh)).sum((1, 2, 3))) for sh in [(1, 9, 1, 1), (1, 1, 9, 1), (1, 1, 1, 9)]]
        lo = val - sum(np.abs(g) for g in gr) * h_ - 0.5 * M2 * h_ ** 2 - 4e-12 * S0; nref += 1
        if lo.min() <= 0: refined_ok = False; break
    if len(bad) > 2000: refined_ok = False
    return dict(ok=bool(refined_ok), n_bad_cells=int(len(bad)), n_refined=nref, min_lower=float(lower.min()), min_P=float(P.real.min()), M2=float(M2), S0=float(S0)), Csm
def certify(a, b, c=0.69, cut=1e-7, G=128):
    t0 = time.time(); th = (np.pi / 2 + a, np.pi / 2 + b)
    modes, s0, l0, eta, worst, allev = spectral(th, cut); t1 = time.time()
    Dv, Nv = slice_poly(modes, s0, eta, G); hmax = float(((Nv - eta * NORM2) / Dv).max())
    cp, Csm = cert_poly(Dv, Nv, c, G)
    out = dict(a=a, b=b, th=th, c=c, cut=cut, G=G, eta_rel=float(eta / s0), nmodes=int(sum(len(m[3]) for m in modes)), l0=float(l0),
               gap_ratio=float(allev[1] / l0), beta=float(worst['beta']), f=float(worst['f']), alpha=float(worst['alpha']),
               h_slice_grid_max=hmax, D_min_over_s0=float(Dv.min() / s0), Delta_centre_bound=float(4 * np.arctanh(c)) if cp['ok'] else None,
               t_spec=t1 - t0, t_total=time.time() - t0, **cp)
    return out, Csm
if __name__ == '__main__':
    pts = json.loads(sys.argv[1]); tag = sys.argv[2]; c = float(sys.argv[3]) if len(sys.argv) > 3 else 0.69; outs = []; coef = {}
    for a, b in pts:
        o, Csm = certify(a, b, c); outs.append(o); coef[f'{a:+.3f},{b:+.3f}'] = Csm
        print(json.dumps({k: v for k, v in o.items() if k not in ('th',)}), flush=True)
        json.dump(outs, open(f'results/cert_{tag}.json', 'w'), indent=1); np.savez_compressed(f'results/cert_{tag}_Pcoeffs.npz', **coef)
    res('end')
