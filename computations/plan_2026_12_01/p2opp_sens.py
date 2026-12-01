"""N-P1(b'): Perron-vector sensitivity s = d phi_P / d theta (rad/rad = deg/deg) of P2opp (PW s<=2), full-space Perron vector of
S_th, by finite differences at several base twists and directions; plus steering sensitivity d phi_P / d chi (collective
rotation by chi about x on the L (x=0, t0) or R (x=1, t1) end).  NUMERIC, U(1)-true."""
import numpy as np, sys, os, json
L = '/workspace/ladder_wt/scripts/pinned_half_2026_11_30/base'
sys.path[:0] = [os.path.join(L, 'p2opp'), L]
from p2opp_net import *
from scipy.sparse.linalg import LinearOperator, eigsh
P = P2(2); d = P.d; n = d ** 4
def perron(t0, t1):
    P.setM(t0, t1); P.cache.clear()
    op = LinearOperator((n, n), matvec=lambda v: P.Sop(v.reshape((d,) * 4).astype(complex)).ravel(), dtype=complex)
    v0 = np.full(n, 1e-3, complex); v0[0] = 1
    ev, X = eigsh(op, k=2, which='LA', tol=1e-11, v0=v0); e = X[:, np.argmax(ev)]; return e / np.linalg.norm(e)
ang = lambda a, b: float(np.arccos(min(1.0, abs(np.vdot(a, b)))))
out = {}
H = np.pi / 2
for base in [(H, H), (0.0, 0.0), (np.pi / 4, np.pi / 4), (0.0, np.pi), (H, 0.0)]:
    e0 = perron(*base); rows = {}
    for nm, u in [('t0', (1, 0)), ('t1', (0, 1)), ('diag', (1, 1)), ('anti', (1, -1))]:
        u = np.array(u, float) / np.linalg.norm(u)
        for h in (0.02, 0.05, 0.1, 0.2):
            t = np.clip(np.array(base) + h * u, 0, np.pi); dt = np.linalg.norm(t - np.array(base))
            if dt < 1e-9: t = np.clip(np.array(base) - h * u, 0, np.pi); dt = np.linalg.norm(t - np.array(base))
            rows[f'{nm} h={h}'] = ang(e0, perron(*t)) / dt
    for side in ('L', 'R'):
        for chi in (0.05, 0.2, 0.5, np.pi / 2):
            rows[f'steer {side} chi={chi:.3f}'] = ang(e0, P.rot(e0.reshape((d,) * 4), [chi, 0, 0], side).ravel()) / chi
    out[f'({base[0]/np.pi:.2f}pi,{base[1]/np.pi:.2f}pi)'] = rows
    print(f'base ({base[0]/np.pi:.2f}pi,{base[1]/np.pi:.2f}pi): ' + '; '.join(f'{k}: {v:.4f}' for k, v in rows.items()), flush=True)
    json.dump(dict(label='NUMERIC', tag='U(1)-true', units='rad of Perron angle per rad of class (or steering) change', s=out),
              open('results/p2opp_sens.json', 'w'), indent=1)
res('end')
