"""Phase 3: certified tube around the off-diagonal slice (s<=2, all 153 grid centres).
Any x with all |alpha_a| < 1 is x = at(s, v): s on the slice (beta-phases), |v_a| = arcsin|alpha_a|, transverse distance t = |v|_2.
Along the ray g(t) = P_c(at(s, t v/|v|)): g is EVEN (iota: alpha -> -alpha, L3), so g'(0) = 0 and g(t) >= g(0) - sup|g''| t^2/2.
g(0) >= min_lower (slice certificate), sup|g''| <= ||A'|| M2 with ||A'|| <= c s0 and M2 = sum_j C(2,j) m_j m_{2-j} (moments.py, arb).
=> P_c >= 0, i.e. h <= c = 0.69, on the tube of transverse radius r = sqrt(2 min_lower / (c s0 M2)).  RIGOROUS (same status as the
slice certificate: float-defined (Q,u0), a-priori float bounds).  Also: radius needed for a strict-local-max certificate (cubic remainder)."""
import json, glob, numpy as np
mom = json.load(open('results/moments.json')); M2 = mom['M_over_cs0']['2']; M3c = sum(__import__('math').comb(3, j) * mom['m'][j] * mom['m'][3 - j] for j in range(4))
rows = [o for f in sorted(glob.glob('results/cert_grid_*.json')) for o in json.load(open(f))]
rs = []
for o in rows:
    s0 = o['l0'] ** 7; r = np.sqrt(2 * o['min_lower'] / (o['c'] * s0 * M2)); rs.append((r, o['a'], o['b'], o['min_lower'] / s0))
rs.sort(); r_min = rs[0]
# strict local max at the slice maximiser (centre): P_H has a critical zero at x*; basin radius from cubic remainder: r_b = 3 lam / (H s0 M3)
lam_h = 0.033; Dstar = 15.83          # numerical: smallest |transverse Hessian eigenvalue| of h and |u0|^2 at x* (hess.py, opt_h)
r_b = 3 * Dstar * lam_h / (0.677 * M3c)
out = dict(M2=M2, M3=M3c, tube_radius_min=float(r_min[0]), at=r_min[1:3], min_lower_over_s0=float(r_min[3]),
           tube_radius_max=float(rs[-1][0]), strict_local_basin_estimate=float(r_b),
           note='tube: rigorous given slice certs; basin estimate uses numerical Hessian eigenvalue, NOT certified')
print(json.dumps(out, indent=1)); json.dump(out, open('results/tube.json', 'w'), indent=1)
