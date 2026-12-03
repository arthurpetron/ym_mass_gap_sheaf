"""Steps 1-2 pilot: sup h with free links F and the rest fixed at slice point x (centre twist). NUMERIC."""
import numpy as np, sys, json, time, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from elimk import *
th = (np.pi / 2, np.pi / 2); K = Kern([th] * 7, cut=1e-7); W, sig = mode_tensor(K, 1.0); tail = K.cut * K.NORM2
xh = np.array(json.load(open('/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01/results/lmax_c.json'))['xhat']).reshape(4, 4)
xh = xh / np.linalg.norm(xh, axis=1)[:, None]; xh[:, :2] = 0; xh /= np.linalg.norm(xh, axis=1)[:, None]
for k in (1, 2):
    t = time.time(); E = ElimK(k); print('k', k, 'm', E.m, 'blocks', [len(I) for I in E.blocks], 'nnzA', E.Apsd.nnz, 'build', time.time() - t, flush=True); res('build%d' % k)
    for free in ([0], [1], [2], [3]) if k == 1 else ([0, 1], [1, 2], [2, 3], [0, 3], [0, 2], [1, 3]):
        GN, GD = Gmats(W, sig, tail, {a: xh[a] for a in range(4) if a not in free}, free)
        offb = max(np.abs(GN[np.ix_(I, J)]).max() for I in E.blocks for J in E.blocks if I is not J) if len(E.blocks) > 1 else 0
        t = time.time(); val, sol = E.solve(E.lin(GN), E.lin(GD), 1.0, minimize=False)
        t2 = time.time(); dmin, sol2 = E.solve(E.lin(GD), E.trace / E.n, 1.0, minimize=True)
        print(dict(free=free, sup_h=val, status=sol['info']['status'], Dmin=dmin, st2=sol2['info']['status'], offblock=float(offb), secs=(t2 - t, time.time() - t2)), flush=True)
res('end')
