"""(b) Is the two-step Birkhoff failure of P2opp carried by the collective (Stab) translations x -> h x g?
rho(x,y) = G(x,y)/sqrt(G(x,x)G(y,y)) for G = K D K (cubature ring contraction from traj/pattern_rho.py), compared for
(i) y = h x g (pure collective translation, same Stab-orbit: identical points of the gauge-invariant quotient) and
(ii) y unrelated to x, and (iii) y = h' x g' composed with a small non-collective perturbation."""
import numpy as np, sys, os, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'traj'))
from pattern_rho import P2opp, unit, qmul
rng = np.random.default_rng(3)
def rho(P, x, y): return P.G(x, y) / np.sqrt(P.G(x, x) * P.G(y, y))
for t0, t1 in [(0, 0), (np.pi, np.pi)]:
    P = P2opp(12); P.set_adv(t0, t1)
    out = {'collective': [], 'unrelated': [], 'collective+eps': []}
    for k in range(6):
        x = unit(rng.normal(size=16)); h = unit(rng.normal(size=4))[0]; g = unit(rng.normal(size=4))[0]
        y = qmul(qmul(h[None, :], x), g[None, :])
        out['collective'].append(rho(P, x, y))
        out['unrelated'].append(rho(P, x, unit(rng.normal(size=16))))
        out['collective+eps'].append(rho(P, x, unit(y + 0.15 * rng.normal(size=(4, 4)))))
    print(f'(t0,t1)=({t0:.2f},{t1:.2f}): ' + '; '.join(f'{k}: min {min(v):.2e} median {np.median(v):.2e}' for k, v in out.items()), flush=True)
    # the worst collective translation: antipodal-type g (rotation by pi), h = 1
    x = unit(np.tile([1, 0, 0, 0], 4)); g = np.array([0, 0, 0, 1.])
    print(f'   x = identity, y = x g with g = i sigma3 (pi rotation): rho = {rho(P, x, qmul(x, g[None, :])):.2e}', flush=True)
print('cpu', time.process_time())
