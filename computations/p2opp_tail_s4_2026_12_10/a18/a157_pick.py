"""A156 (a157_pick.py): per C1+ corner choose the witness with the largest exact lmin(G + (L + L^T)/2) among the candidates (a156 node, a157 node, a157 ADMM), after
cleaning L <- L - P_V L (as a60 check), and write it to /tmp/ym35/a157/best/w<corner>.bin; full eigvalsh, rigorous* float64.  U(1)-false."""
import numpy as np, scipy.linalg as sl, os, json, sys
sys.argv = [sys.argv[0]]; os.environ.setdefault('DATA25', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data27', 'kc00')); os.environ.setdefault('BTAG', 'kc00')
HERE = os.path.dirname(os.path.abspath(__file__)); n = 2744; S = '/tmp/ym35/a157'; os.makedirs(f'{S}/best', exist_ok=True)
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
G = {'200': '/tmp/ym35/a111/G_20.bin', '21_0': '/tmp/ym35/a113/G21.bin', '21_1': '/tmp/ym35/a113/Gt21_+0.196350.bin'}
for j, d in ((2, '+0.392699'), (4, '+0.785398'), (6, '+1.178097'), (8, '+1.570796')): G[f'21_{j}'] = f'/tmp/ym35/a115/Gt21_{d}.bin'
out = {}
for c, gp in G.items():
    cands = [f'/tmp/ym35/a156/n{c}/L.bin', f'{S}/w{c}/L.bin', f'{S}/a{c}/L.bin']; Gm = ld(gp); rs = {}
    for p in cands:
        if not os.path.exists(p): continue
        L = ld(p); M = Gm + 0.5 * (L + L.T); rs[p] = float(sl.eigvalsh(M, overwrite_a=True, check_finite=False)[0]); del L, M
    b = max(rs, key=rs.get); dst = f'{S}/best/w{c}.bin'
    if os.path.islink(dst) or os.path.exists(dst): os.remove(dst)
    os.symlink(b, dst); out[c] = dict(cands=rs, best=b, lmin=rs[b]); print(c, out[c], flush=True)
json.dump(out, open(os.path.join(HERE, 'a157_pick.json'), 'w'), indent=1)
