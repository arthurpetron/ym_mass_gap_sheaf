"""(a) k-step L2 contraction of P2opp propagators along adversarial trajectories, incl. steering.
Step u: x -> R_u( K^1/2 M(t0_u,t1_u) K^1/2 x ), R_u a collective rotation at the x=1 end ('R') or x=0 end ('L') = steering
(time-dependent Sigma-vertex gauge rotation, note P3).  Proxy for the trajectory rate: r_k = sigma_2/sigma_1 of the k-step
propagator (static: = (lambda_1/lambda_0)^k exactly); per-step rate estimate -log(r_k)/k.  Also on the Stab-singlet
subspace when the trajectory keeps a common stabilizer (t in {0,pi}, any steering commutes there)."""
import numpy as np, sys, os, time, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from p2opp_net import *
from scipy.sparse.linalg import LinearOperator, svds
P = P2(2); d = P.d; n = d ** 4
H = np.pi / 2; PI = np.pi
ROT = {'-': None, 'Rx': ([H, 0, 0], 'R'), 'Ry': ([0, H, 0], 'R'), 'Lx': ([H, 0, 0], 'L'), 'Rx4': ([H / 2, 0, 0], 'R')}
def step(x, st, adj=False):
    (t0, t1), r = st
    if not adj:
        P.setM(t0, t1); x = P.Sop(x)
        if ROT[r] is not None: x = P.rot(x, *ROT[r])
    else:
        if ROT[r] is not None: x = P.rot(x, [-a for a in ROT[r][0]], ROT[r][1])
        P.setM(t0, t1); x = P.Sop(x)         # adjoint: M is multiplication by a real function, self-adjoint
    return x
def ratio(traj):
    def mv(v):
        x = v.reshape((d,) * 4).astype(complex)
        for st in traj: x = step(x, st)
        return x.ravel()
    def rmv(v):
        x = v.reshape((d,) * 4).astype(complex)
        for st in reversed(traj): x = step(x, st, adj=True)
        return x.ravel()
    op = LinearOperator((n, n), matvec=mv, rmatvec=rmv, dtype=complex)
    s = svds(op, k=2, which='LM', tol=1e-7, return_singular_vectors=False, random_state=0)
    s = np.sort(s)[::-1]; return s[1] / s[0]
def rep(name, traj):
    t = time.time(); r = ratio(traj); k = len(traj)
    print(f'{name:38s} k={k}: sigma2/sigma1 = {r:.5f}, rate/step = {-np.log(r)/k:.4f}  ({time.time()-t:.0f}s)', flush=True)
    return r
if __name__ == '__main__':
    # adjoint sanity
    rng = np.random.default_rng(1); a = rng.normal(size=(d,) * 4) + 1j * rng.normal(size=(d,) * 4); b = rng.normal(size=(d,) * 4) + 0j
    st = ((0.4, 1.1), 'Rx'); print('adjoint check', abs(np.vdot(b, step(a, st)) - np.vdot(step(b, st, True), a)) / abs(np.vdot(b, step(a, st))), flush=True)
    for k in (2, 4, 8):
        rep('static (0,0)', [((0, 0), '-')] * k)
        rep('static (pi/2,pi/2)', [((H, H), '-')] * k)
        rep('static (pi/2,pi/2) + steer Rx(pi/2)', [((H, H), 'Rx')] * k)
        rep('static (pi/2,pi/2) + steer Rx(pi/4)', [((H, H), 'Rx4')] * k)
        rep('alternate (0,0)/(pi,pi) + steer', [(((0, 0) if u % 2 else (PI, PI)), 'Rx') for u in range(k)])
        rep('alternate (pi/2,pi/2) steer Rx/Lx', [((H, H), 'Rx' if u % 2 else 'Lx') for u in range(k)])
        res(f'k={k}')
    # greedy adversary, k = 4, alphabet 12
    alph = [(c, r) for c in [(0, 0), (H, H), (PI, PI), (0, H)] for r in ['-', 'Rx', 'Lx']]
    traj = []
    for u in range(4):
        best = None
        for a in alph:
            r = ratio(traj + [a])
            if best is None or r > best[0]: best = (r, a)
        traj.append(best[1]); print(f'greedy step {u+1}: {best[1]} -> sigma2/sigma1 = {best[0]:.5f}, rate/step = {-np.log(best[0])/(u+1):.4f}', flush=True)
    res('greedy')
    rep('greedy trajectory repeated to k=8', traj + traj)
    res('end')
