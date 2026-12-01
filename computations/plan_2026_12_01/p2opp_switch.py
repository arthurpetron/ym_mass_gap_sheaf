"""N-P1(b,c) + verdict.  Inputs: results/p2opp_grid/S2_row*.npz (Perron vectors, lambdas on the 17x17 twist grid) and the MC
face-jump samples results/face_jump/L{4,6}.txt (SU(2) heat kernel w=0.779, periodic L^4; consecutive-slice holonomies of the
two opposite faces F0 (x) and F1 (x+a), next slice parallel-transported by the temporal link at the base vertex).
(b) Perron-angle map phi(th, th') = arccos|<e(th), e(th')>| (no steering) and with collective steering U_g (L side = x=0 face
    = Grow, t0; R side = x=1 face = Gcol, t1; rotation by the measured axis-change angle chi about an axis perpendicular to
    the holonomy axis -- the azimuth drops out because e(th) is invariant under both U(1) stabilisers).
    Re-entry factor for the round L2 cone C(th,kappa) = {t e + w : w perp e, |w| <= kappa t}:
       K(phi; kappa) = tan(phi + arctan kappa)/kappa   (phi + arctan kappa < pi/2; else the cone is lost: K = inf),
    exact for the aperture recursion a -> q' tan(phi + arctan a) at a = kappa (static steps contract a -> q a, q = lam1/lam0).
(c) switch law eps(phi) = empirical law of the per-step Perron angle under the MC jump samples (NOT a bound: NUMERIC).
Verdict (plan 3.3): PASS iff log(1 + sum_phi K(phi) eps(phi)) <= (min_th gap - 0.0107) with margin >= 2x; we evaluate the
annealed loss Lambda(kappa) = log E[K(phi_u; kappa)] (K(0)=1; this is the plan's 1 + sum K eps with the small jumps included)
and also the plan's literal form with K(phi)-1 counted only for phi >= phi_min."""
import numpy as np, sys, os, glob, json, time
L = '/workspace/ladder_wt/scripts/pinned_half_2026_11_30/base'
sys.path[:0] = [os.path.join(L, 'p2opp'), L]
from p2opp_net import *
G = 17; th = np.arange(G) * np.pi / (G - 1)
lam = np.zeros((G, G, 3)); V = None
for i in range(G):
    z = np.load(f'results/p2opp_grid/S2_row{i:02d}.npz'); lam[i] = z['lam']
    if V is None: V = np.zeros((G, G, z['V'].shape[1]), np.complex64)
    V[i] = z['V']
gap = np.log(lam[:, :, 0] / lam[:, :, 1]); q = lam[:, :, 1] / lam[:, :, 0]
i0, j0 = np.unravel_index(np.argmin(gap), gap.shape); gmin = gap.min(); budget = gmin - 0.0107
print(f'(a) gap grid 17x17: min {gmin:.5f} at ({th[i0]/np.pi:.4f}pi, {th[j0]/np.pi:.4f}pi); max {gap.max():.5f}; '
      f'symmetry |gap - gap^T| max {np.abs(gap - gap.T).max():.2e}; |gap(t0,t1)-gap(pi-t0,pi-t1)| max {np.abs(gap - gap[::-1, ::-1]).max():.2e}', flush=True)
Vf = V.reshape(G * G, -1); nrm = np.linalg.norm(Vf, axis=1); Vf = Vf / nrm[:, None]
Gram = np.abs(Vf.conj() @ Vf.T); Phi = np.arccos(np.clip(Gram, 0, 1))
print(f'(b) Perron angles, no steering: max over grid pairs {np.degrees(Phi.max()):.2f} deg; (0,0)-(0,pi) {np.degrees(Phi[0, G-1]):.2f}; '
      f'(0,0)-(pi/2,pi/2) {np.degrees(Phi[0, 8*G+8]):.2f}; nearest-neighbour max {max(np.degrees(Phi[k, k+1]) for k in range(G*G-1) if (k+1) % G):.2f} deg', flush=True)
P = P2(2); d = P.d
def rotv(e, chiL, chiR):
    x = e.reshape((d,) * 4)
    if chiL: x = P.rot(x, [chiL, 0, 0], 'L')
    if chiR: x = P.rot(x, [chiR, 0, 0], 'R')
    return x.ravel()
def interp(t0, t1):
    a = t0 / (np.pi / 16); b = t1 / (np.pi / 16); ia = min(int(a), G - 2); ib = min(int(b), G - 2); fa = a - ia; fb = b - ib
    v = ((1 - fa) * (1 - fb) * V[ia, ib] + fa * (1 - fb) * V[ia + 1, ib] + (1 - fa) * fb * V[ia, ib + 1] + fa * fb * V[ia + 1, ib + 1]).astype(complex)
    return v / np.linalg.norm(v), (1 - fa) * (1 - fb) * q[ia, ib] + fa * (1 - fb) * q[ia + 1, ib] + (1 - fa) * fb * q[ia, ib + 1] + fa * fb * q[ia + 1, ib + 1]
# steering-only angles on a coarse grid
st = {}
for (a, b) in [(0, 0), (4, 4), (8, 8), (0, 16), (4, 12), (12, 12)]:
    e = Vf[a * G + b].astype(complex); row = []
    for chi in (np.pi / 8, np.pi / 4, np.pi / 2, np.pi):
        row.append([float(np.degrees(np.arccos(min(1, abs(np.vdot(e, rotv(e, chi, 0))))))), float(np.degrees(np.arccos(min(1, abs(np.vdot(e, rotv(e, 0, chi)))))))])
    st[f'({th[a]/np.pi:.2f}pi,{th[b]/np.pi:.2f}pi)'] = row
    print(f'    steering-only angle at ({th[a]/np.pi:.2f}pi,{th[b]/np.pi:.2f}pi): chi=pi/8,pi/4,pi/2,pi -> (L,R) deg {np.round(row, 2).tolist()}', flush=True)
def K(phi, kap):
    s = phi + np.arctan(kap); return np.where(s < np.pi / 2 - 1e-12, np.tan(np.minimum(s, np.pi / 2 - 1e-12)) / kap, np.inf)
out = dict(label='NUMERIC', tag='U(1)-true', gap_min=float(gmin), gap_argmin=[float(th[i0]), float(th[j0])], gap_max=float(gap.max()),
           budget=float(budget), gap_grid=gap.tolist(), steering_only_deg=st, mc={})
rng = np.random.default_rng(3)
for fn, nsamp in [('L6', 3000), ('L4', 1500)]:
    D = np.loadtxt(f'results/face_jump/{fn}.txt'); D = D[rng.choice(len(D), nsamp, replace=False)]
    phis = {'full': [], 'nosteer': []}; t = time.time()
    for r in D:
        _, a0, a0p, c0, a1, a1p, c1 = r
        e, _ = interp(a0, a1); ep, _ = interp(a0p, a1p)
        phis['nosteer'].append(np.arccos(min(1, abs(np.vdot(e, ep)))))
        phis['full'].append(np.arccos(min(1, abs(np.vdot(e, rotv(ep, c0, c1))))))
    rec = {}
    for kind, ph in phis.items():
        ph = np.array(ph); best = None
        for kap in np.exp(np.linspace(np.log(0.02), np.log(20), 300)):
            Kv = K(ph, kap); lossv = np.log(np.mean(Kv)) if np.all(np.isfinite(Kv)) else np.inf
            if best is None or lossv < best[1]: best = (kap, lossv, float(np.mean(~np.isfinite(Kv))))
        # bootstrap error of the optimal loss
        bl = []
        for _ in range(200):
            s = ph[rng.integers(0, len(ph), len(ph))]; Kv = K(s, best[0]); bl.append(np.log(np.mean(Kv)) if np.all(np.isfinite(Kv)) else np.inf)
        bl = np.array(bl); bl = bl[np.isfinite(bl)]
        # plan's literal form: bins of phi >= phi_min only (small jumps absorbed), at the optimal kappa
        lit = {}
        for pm in (5, 10, 20):
            sel = ph >= np.radians(pm); Kv = K(ph[sel], best[0])
            lit[pm] = float(np.log(1 + np.sum(Kv) / len(ph))) if np.all(np.isfinite(Kv)) else float('inf')
        rec[kind] = dict(n=len(ph), phi_deg_mean=float(np.degrees(ph.mean())), phi_deg_median=float(np.degrees(np.median(ph))),
                         phi_deg_p90=float(np.degrees(np.quantile(ph, 0.9))), phi_deg_max=float(np.degrees(ph.max())),
                         eps_ge={str(x): float(np.mean(ph >= np.radians(x))) for x in (5, 10, 20, 30, 45)},
                         kappa_opt=float(best[0]), loss_opt=float(best[1]), loss_boot_sd=float(bl.std()) if len(bl) else None,
                         loss_literal_phimin_deg=lit, pass_2x=bool(best[1] <= budget / 2), pass_1x=bool(best[1] <= budget),
                         ratio_loss_over_budget=float(best[1] / budget))
        print(f'(c) MC {fn} {kind:8s}: phi mean {rec[kind]["phi_deg_mean"]:.2f} med {rec[kind]["phi_deg_median"]:.2f} p90 {rec[kind]["phi_deg_p90"]:.2f} max {rec[kind]["phi_deg_max"]:.2f} deg; '
              f'eps(>=10deg) {rec[kind]["eps_ge"]["10"]:.3f}; best kappa {best[0]:.3f}: Lambda = log E K = {best[1]:.4f} +- {rec[kind]["loss_boot_sd"]:.4f} '
              f'vs budget {budget:.4f} (need <= {budget/2:.4f} for 2x) -> {"PASS" if best[1] <= budget/2 else "FAIL"} (loss/budget = {best[1]/budget:.2f}); literal form phi_min 5/10/20 deg: {lit}', flush=True)
    out['mc'][fn] = rec; print(f'   ({time.time()-t:.0f}s)', flush=True)
json.dump(out, open('results/p2opp_switch.json', 'w'), indent=1)
res('end')
