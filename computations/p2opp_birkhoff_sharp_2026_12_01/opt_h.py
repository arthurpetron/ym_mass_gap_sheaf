"""Static twist th: maximise h(x) (one-point CS function, all modes >= cut, + tail bound) and minimise Btilde(x,y) (2-point).
Bounds:  Delta <= 2 log((1+H)/(1-H)) [CS both sides],  Delta <= 2 log(max Bt / min Bt) [exact sup/inf of normalised kernel].
NUMERIC (multistart local optimisation = lower estimates of sups)."""
import numpy as np, sys, json, time
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01')
from kern import *
from scipy.optimize import minimize
a, b = float(sys.argv[1]), float(sys.argv[2]); tag = sys.argv[3]
th = (np.pi / 2 + a, np.pi / 2 + b); K = Kern([th] * 7)
print('kern', th, 'secs %.0f' % K.secs, 'modes', K.nmodes, 'NORM2', K.NORM2, flush=True)
sv = sorted([(float(np.abs(s).max() / K.s0), k) for k, s in K.allsv], reverse=True)[:6]; print('block ratios', sv)
Tl = sorted(np.concatenate(list(K.Tspec.values())), key=lambda x: -abs(x)); print('T eig ratios', np.round(np.array(Tl[:12]) / Tl[0], 5))
rng = np.random.default_rng(5)
S = slice_pts(16).reshape(-1, 16); R = rng.normal(size=(3000, 16))
def hv(Q): hh, tl, u2 = K.h(Q); return hh + tl
hS, hR = hv(S), hv(R); print('grid max h: slice', hS.max(), 'random', hR.max(), flush=True)
starts = [S[i] for i in np.argsort(-hS)[:6]] + [R[i] for i in np.argsort(-hR)[:6]]
best = (-1, None)
for x0 in starts:
    r = minimize(lambda q: -hv(q[None])[0], x0, method='L-BFGS-B', options=dict(maxiter=300))
    if -r.fun > best[0]: best = (-r.fun, r.x)
q = best[1].reshape(4, 4); q = q / np.linalg.norm(q, axis=1)[:, None]
hh, tl, u2 = K.h(q.reshape(1, 16)); H = float(hh[0] + tl[0])
print(f'H = sup h ~ {H:.5f} (tail {tl[0]:.2e}, |u0|^2 {u2[0]:.3e});  argmax q (rows=links):\n', np.round(q, 4), flush=True)
print('off-diagonal-slice distance |q0,q1|:', float(np.abs(q[:, :2]).max()), ' CS bound 4artanh(H) =', 4 * np.arctanh(H) if H < 1 else None)
# 2-point min of Btilde
P_ = np.concatenate([S[np.argsort(-hS)[:300]], R[:400]]).reshape(-1, 4, 4)
Bt = K.kernel(P_, P_)[0].real; i, j = np.unravel_index(np.argsort(Bt, axis=None)[:8], Bt.shape)
def bt(z): return K.kernel(z[:16].reshape(1, 4, 4), z[16:].reshape(1, 4, 4))[0].real[0, 0]
bmin = (9, None)
for ii, jj in zip(i, j):
    r = minimize(bt, np.concatenate([P_[ii].ravel(), P_[jj].ravel()]), method='L-BFGS-B', options=dict(maxiter=300))
    if r.fun < bmin[0]: bmin = (r.fun, r.x)
bmax = 1 + float(hh[0])     # static Hermitian: Bt(x,x) = 1 + sum s_k/s0 |a_k|^2 ; check value at argmax
print('Bt(x*,x*) =', bt(np.concatenate([q.ravel(), q.ravel()])), ' sampled Bt max', Bt.max(), ' min Bt (opt)', bmin[0])
D2 = 2 * np.log(max(bmax, Bt.max()) / bmin[0])
L = np.log(Bt); D4, _ = logcr_max(L)
out = dict(tag=tag, th=th, H=H, CS_bound=4 * np.arctanh(H) if H < 1 else None, Bt_min=float(bmin[0]), twopoint_bound_est=float(D2), sampled4pt=float(D4),
           argmax=q.tolist(), argmin=bmin[1].tolist(), T_ratios=[float(x / Tl[0]) for x in Tl[:12]])
print(json.dumps({k: v for k, v in out.items() if k not in ('argmax', 'argmin')}), flush=True)
json.dump(out, open(f'results/opt_h_{tag}.json', 'w'), indent=1); res('end')
