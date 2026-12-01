# R1-w quantitative check (NUMERIC, heuristic inputs): per-step cone-tracking loss for P2opp.
# Round cone of half-angle a around the current Perron vector; contraction q = exp(-g) on the complement.
# A Perron shift phi_P between steps costs factor tan(a+phi_P)/tan(a) (cone escapes if a+phi_P >= 90 deg).
# Annealed per-step loss L(a) = log E[tan(a+phi_P)/tan a]; route survives only if min_a L(a) <= g - m0.
# Perron shift model: phi_P = s * (face-class jump), s in deg/deg; s_lin = 53/180 from <Perron(0,0),Perron(0,pi)> = 0.601.
# Face-class jump law: toy of jumps.py (face plaquette weights + 4 kinetic links at w = 0.779), NEUTRAL bc (no adversary,
# no steering), so this is a LOWER bound on the loss that the specification sup would have to pay.
import numpy as np
w = 0.779; S = 60
def kern(a, ww=w):
    a = np.asarray(a, float); out = np.zeros_like(a); sa = np.sin(a)
    for s in range(S):
        c = (s+1)*ww**(s*(s+2))
        if c < 1e-300: break
        out += c*np.sin((s+1)*a)/sa
    return out
rng = np.random.default_rng(1); N = 400000
def haar(n):
    v = rng.normal(size=(n, 4)); return v/np.linalg.norm(v, axis=1, keepdims=True)
def qmul(p, q):
    a1,b1,c1,d1 = p.T; a2,b2,c2,d2 = q.T
    return np.stack([a1*a2-b1*b2-c1*c2-d1*d2, a1*b2+b1*a2+c1*d2-d1*c2, a1*c2-b1*d2+c1*a2+d1*b2, a1*d2+b1*c2-c1*b2+d1*a2], 1)
h = haar(N); g = haar(N); hp = qmul(h, g)
th = np.arccos(np.clip(h[:, 0], -1, 1)); thp = np.arccos(np.clip(hp[:, 0], -1, 1)); ag = np.arccos(np.clip(g[:, 0], -1, 1))
wt = kern(th)*kern(thp)*kern(ag, w**4); wt /= wt.sum()
dth = np.degrees(np.abs(thp - th))
m0 = 0.010727
for gname, gap in [("P2opp static min (pi/2,pi/2)", 0.165), ("P2opp (0,0)", 0.289)]:
    print(f"{gname}: g={gap}, budget g-m0={gap-m0:.4f}")
    for s in [0.1, 0.2, 53/180, 0.5]:
        best = (np.inf, None)
        for adeg in np.arange(5, 89, 1.0):
            tot = adeg + s*dth
            if (wt[tot >= 89.999]).sum() > 0:
                f = np.inf
            else:
                f = np.log((wt*np.tan(np.radians(tot))).sum()/np.tan(np.radians(adeg)))
            if f < best[0]: best = (f, adeg)
        # also: deterministic median shift
        med = np.interp(0.5, np.cumsum(wt[np.argsort(dth)]), np.sort(dth))
        print(f"   s={s:.3f} deg/deg: min_a annealed loss = {best[0]:.4f} at a={best[1]} deg; "
              f"verdict {'PASS' if best[0] <= gap-m0 else 'FAIL'}; median class jump {med:.1f} deg -> Perron {s*med:.1f} deg")
