"""A156 (a157_mix.py): convex mixes L_s = (1 - s) L_old + s L_admm of the a156 and a157-ADMM witnesses at C1+ corners (V_perp is linear, so L_s is admissible;
lambda_min is concave in L, so lambda_min(G + L_s) >= (1 - s) lmin_old + s lmin_admm).  Writes /tmp/ym35/a157/mix/w<c>_s<s>.bin and records the exact lmin (full eigvalsh, rigorous* float64).
Env: CORNERS (comma list), SLIST.  U(1)-false."""
import numpy as np, scipy.linalg as sl, os, json
HERE = os.path.dirname(os.path.abspath(__file__)); n = 2744; S = '/tmp/ym35/a157'; os.makedirs(f'{S}/mix', exist_ok=True)
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
G = {'200': '/tmp/ym35/a111/G_20.bin', '21_0': '/tmp/ym35/a113/G21.bin', '21_1': '/tmp/ym35/a113/Gt21_+0.196350.bin', '21_2': '/tmp/ym35/a115/Gt21_+0.392699.bin'}
out = {}
for c in os.environ['CORNERS'].split(','):
    Gm = ld(G[c]); Lo = ld(f'/tmp/ym35/a156/n{c}/L.bin'); La = ld(f'{S}/a{c}/L.bin'); out[c] = {}
    for s in [float(x) for x in os.environ['SLIST'].split(',')]:
        L = (1 - s) * Lo + s * La; p = f'{S}/mix/w{c}_s{s}.bin'; np.ascontiguousarray(L).tofile(p)
        M = Gm + 0.5 * (L + L.T); out[c][str(s)] = float(sl.eigvalsh(M, overwrite_a=True, check_finite=False)[0]); del L, M; print(c, s, out[c][str(s)], flush=True)
json.dump(out, open(os.path.join(HERE, 'a157_mix.json'), 'w'), indent=1)
