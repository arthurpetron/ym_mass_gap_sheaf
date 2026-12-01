"""Route (ii), NUMERIC: Birkhoff diameter of k-step blocks B = K M_1 K M_2 ... M_{k-1} K for P2opp (PW, s <= 2 per link),
pointwise kernel B(x,y) = Phi(x) B Phi(y)^dagger.  Delta is estimated from below by the max log cross-ratio over sampled
points (random + structured: identity, collective translations, link-wise antipodes).  tau = tanh(Delta/4); the per-step
rate this route could certify is at most -log(tau)/k.  Calibrated at k = 2 against the cubature ring contraction."""
import numpy as np, sys, os, time
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, H); sys.path.insert(0, os.path.join(H, '..')); sys.path.insert(0, os.path.join(H, '..', 'traj'))
from p2opp_net import *
from dmat import phi, rand_su2
from two_step_birkhoff import logcr_max
import pattern_rho as PR
P = P2(2); d = P.d; S = 2
def q2m(q): a, b, c, dd = q; return np.array([[a + 1j * b, -c + 1j * dd], [c + 1j * dd, a - 1j * b]])
def Phi4(pt):   # pt: list of 4 quaternions
    v = phi(S, q2m(pt[0]))
    for k in range(1, 4): v = np.kron(v, phi(S, q2m(pt[k])))
    return v
def Kfull(x): return x * P.net.w ** P.net.diagK
def block(traj, Y):        # columns: B conj(Phi(y)) ; traj = list of k-1 ((t0,t1), rot) potentials
    out = []
    for y in Y:
        x = Phi4(y).conj().reshape((d,) * 4)
        x = Kfull(x)
        for (t0, t1), r in reversed(traj):
            if r is not None: x = P.rot(x, [-a for a in r[0]], r[1])
            P.setM(t0, t1); x = Kfull(P.M(x))
        out.append(x.ravel())
    return np.array(out).T
def kernel(traj, X, Y):
    PX = np.array([Phi4(x) for x in X]); return np.real(PX @ block(traj, Y))
rng = np.random.default_rng(4)
def unitq(n): q = rng.normal(size=(n, 4)); return q / np.linalg.norm(q, axis=1)[:, None]
e = np.array([1., 0, 0, 0])
def points(n):
    pts = [np.tile(e, (4, 1))]
    for k in range(n // 3):     # collective translations of the identity configuration
        g = unitq(1)[0]; pts.append(np.array([PR.qmul(e, g)] * 4))
    for k in range(n // 3):     # link-wise antipodes of random configurations
        z = unitq(4); flip = rng.integers(0, 2, 4) * 2 - 1; pts.append(z * flip[:, None])
    while len(pts) < n: pts.append(unitq(4))
    return pts
if __name__ == '__main__':
    t00 = time.time()
    # calibration at k = 2 vs cubature (central twist (0,0))
    X = points(6); C = PR.P2opp(12); C.set_adv(0, 0)
    Gc = np.array([[C.G(np.array(x), np.array(y)) for y in X] for x in X]); Gp = kernel([((0, 0), None)], X, X)
    print('k=2 calibration (0,0): max rel. error PW(s<=2) vs cubature:', np.abs(Gp / Gc - 1).max(), ' min G', Gc.min(), flush=True)
    X = points(60); Y = points(60)
    ROTX = ([np.pi / 2, 0, 0], 'R'); ROTL = ([np.pi / 2, 0, 0], 'L')
    trajs = {
        'static (0,0)': lambda k: [((0, 0), None)] * (k - 1),
        'static (pi/2,pi/2)': lambda k: [((np.pi / 2, np.pi / 2), None)] * (k - 1),
        'steer (pi/2,pi/2) Rx/Lx': lambda k: [((np.pi / 2, np.pi / 2), ROTX if u % 2 else ROTL) for u in range(k - 1)],
        'free diffusion (M = 1)': None}
    for k in (2, 4, 8):
        for name, tf in trajs.items():
            t = time.time()
            if tf is None:
                B = np.real(np.array([Phi4(x) for x in X]) @ np.array([(Phi4(y).conj().reshape((d,) * 4) * P.net.w ** (k * P.net.diagK)).ravel() for y in Y]).T)
            else:
                B = kernel(tf(k), X, Y)
            if B.min() <= 0:
                print(f'k={k} {name}: kernel not positive at truncation (min {B.min():.2e}); skipped', flush=True); continue
            Dl, _ = logcr_max(np.log(B)); tau = np.tanh(Dl / 4)
            print(f'k={k} {name:28s}: sampled Delta >= {Dl:7.3f}, tau >= {tau:.5f}, rate/step <= {-np.log(tau)/k:.4f}  ({time.time()-t:.0f}s)', flush=True)
        res(f'k={k}')
