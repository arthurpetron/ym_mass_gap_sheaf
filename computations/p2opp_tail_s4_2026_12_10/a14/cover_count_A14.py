"""Addendum 14 copy of a10/cover_count_A10.py (unchanged logic) run with L = directional L_eff (Lemma T-dir, rig_Leffdir.json). Original docstring:
(B) Centre counts to cover the twist box [pi/2 +- 0.255]^2 by L1-balls (diamonds) of radius rho(c, dD) = (6.30 - 4 artanh c - dD)/(28 L),
L = 3.3028 (arb).  Square grid (spacing rho) vs diamond lattice (centres (rho(i+j), rho(i-j)) + offset; diamonds tile the plane), and orbits
under the twist symmetries (a,b)->(b,a) and (a,b)->(-a,-b) (L3), group of order 4.  Exact geometry (a diamond meets the closed box)."""
import numpy as np, json, math, itertools
import sys
L = float(sys.argv[1]); A = 0.255   # Addendum 10: L_eff (Lemma T) in place of L
def rho(c, dD=0.0): return (6.30 - 4 * math.atanh(c) - dD) / (28 * L)
def needed(cs):      # keep centres whose diamond intersects the box (L1 distance from centre to box <= rho), then check coverage on a fine grid
    return cs
def diamond_cover(r, off):
    pts = []
    n = int(2 * A / r) + 4
    for i in range(-n, n + 1):
        for j in range(-n, n + 1):
            a = r * (i + j) + off[0]; b = r * (i - j) + off[1]
            da = max(abs(a) - A, 0); db = max(abs(b) - A, 0)
            if da + db < r - 1e-12: pts.append((a, b))
    return pts
def covered(pts, r, N=401):
    g = np.linspace(-A, A, N); P = np.array(pts)
    for a in g:
        d = np.abs(P[:, 0][:, None] - a) + np.abs(P[:, 1][:, None] - g[None, :])
        if not (d.min(0) <= r + 1e-12).all(): return False
    return True
def orbits(pts, tol=1e-9):
    seen = []; n = 0
    key = lambda p: (round(p[0] / tol), round(p[1] / tol))
    S = set(key(p) for p in pts); done = set()
    for p in pts:
        if key(p) in done: continue
        orb = {key(p), key((p[1], p[0])), key((-p[0], -p[1])), key((-p[1], -p[0]))}
        done |= orb; n += 1
    return n
out = {}
for c, dD, lab in [(c_, 0.072575, 'c=%g S=4 tail' % c_) for c_ in (0.66, 0.68, 0.70, 0.715, 0.75, 0.80, 0.84, 0.87, 0.89, 0.90)]:
    r = rho(c, dD); sq = math.ceil(2 * A / r) ** 2
    best = None
    for ox in np.linspace(0, r, 9):
        for oy in np.linspace(0, r, 9):
            P = diamond_cover(r, (ox, oy))
            if best is None or len(P) < len(best): 
                if covered(P, r): best = P
    # symmetric placement: offset (r/2? ) try symmetric lattices explicitly
    sym = None
    for off in [(0, 0), (r / 2, r / 2), (r, 0), (r / 2, 0), (0, r / 2)]:
        P = diamond_cover(r, off)
        if covered(P, r) and (sym is None or orbits(P) < orbits(sym)): sym = P
    out[lab] = dict(rho_L1=r, square_grid=sq, diamond_min=len(best), diamond_sym=len(sym), diamond_sym_orbits=orbits(sym))
    print(lab, out[lab], flush=True)
json.dump(out, open(sys.argv[2], 'w'), indent=1)
