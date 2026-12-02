"""Evidence for the slice conjecture: sup_x h(x) over SU(2)^4 is attained on the off-diagonal slice {q0=q1=0 on every link}.
Multistart local maximisation from N uniformly random points (NO slice-biased starts); record each local max and its distance
to the slice.  Also: second-order transverse test at the slice maximiser.  NUMERIC."""
import numpy as np, sys, json, time
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01')
from kern import *
from scipy.optimize import minimize
a, b, N, tag = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
th = (np.pi / 2 + a, np.pi / 2 + b); K = Kern([th] * 7); t0 = time.time()
def hv(Q): hh, tl, u2 = K.h(Q); return hh
def nrm(q): q = q.reshape(4, 4); return q / np.linalg.norm(q, axis=1)[:, None]
S = slice_pts(24).reshape(-1, 16); hS = hv(S); Hs = hS.max(); xs = S[np.argmax(hS)]
r = minimize(lambda q: -hv(q[None])[0], xs, method='L-BFGS-B'); Hs = max(Hs, -r.fun); xs = nrm(r.x)
print('slice max', Hs, flush=True)
rng = np.random.default_rng(int(1000 * (a + 1) + 7 * (b + 1))); vals = []
for i in range(N):
    if time.process_time() > 1000: break
    x0 = rng.normal(size=16); r = minimize(lambda q: -hv(q[None])[0], x0, method='L-BFGS-B', options=dict(maxiter=400))
    q = nrm(r.x); vals.append((float(-r.fun), float(np.abs(q[:, :2]).max())))
vals.sort(reverse=True)
print('random-start local maxima: n', len(vals), 'best', vals[:5], flush=True)
off = [v for v, dd in vals if dd > 1e-3]
print('largest local max OFF slice (dist>1e-3):', max(off) if off else None, ' fraction of starts reaching slice max (within 1e-6):', np.mean([abs(v - Hs) < 1e-6 for v, _ in vals]))
# transverse second-order: random tangent directions moving q0,q1 components, h(exp) along geodesic
qs = xs; tr = []
for k in range(40):
    v = np.zeros((4, 4)); v[:, :2] = rng.normal(size=(4, 2)); v /= np.linalg.norm(v)
    ts = np.array([1e-3, 3e-3, 1e-2, 3e-2, 0.1, 0.3]); hh = hv(np.array([(qs * np.cos(t) + v * np.sin(t)).ravel() for t in ts]))
    tr.append(((hh - Hs) / ts ** 2).tolist())
tr = np.array(tr); print('transverse (h - H)/t^2 at t=1e-3..0.3: max over 40 dirs', tr.max(0))
json.dump(dict(tag=tag, th=th, H_slice=float(Hs), argmax=xs.tolist(), local_max=vals, transverse_curv=tr.tolist()), open(f'results/slice_conj_{tag}.json', 'w'))
res('end')
