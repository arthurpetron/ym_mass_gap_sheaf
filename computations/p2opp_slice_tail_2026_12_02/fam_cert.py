"""Margin SDP + rigorous* verification for one family (slice links s1 (phi=0 fixed by gauge), s2 (circle); other two free).
usage: fam_cert.py a b cT s1 s2 eps tag"""
import numpy as np, sys, json, time, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from famsdp import *
a, b, cT, s1, s2, eps, tag = float(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), float(sys.argv[6]), sys.argv[7]
th = (np.pi / 2 + a, np.pi / 2 + b); K = Kern([th] * 7, cut=1e-7); W, sig = mode_tensor(K, 1.0); tail = (K.cut + 1e-8) * K.NORM2
free = [x for x in range(4) if x not in (s1, s2)]; order = sorted(free + [s2]); slots = ['circ' if x == s2 else 'free' for x in order]
GN, GD = family_G(W, sig, tail, {s1: slice_q(0.0)}, [s2], free); del W; n = GN.shape[0]
F = Fam(slots); Gc = cT * GD - GN; del GN, GD
t = time.time()
A = sp.vstack([sp.csr_matrix((F.trace / n)[None, :]), F.Apsd]).tocsc(); bb = np.zeros(A.shape[0]); bb[0] = 1
sol = scs.SCS(dict(A=A, b=bb, c=F.lin(Gc)), dict(z=1, s=F.cones), eps_abs=eps, eps_rel=eps, verbose=False, max_iters=4000, time_limit_secs=780,
              linear_solver=scs.LinearSolver.CPU_INDIRECT, acceleration_lookback=20)
wf = f'results/famcert_{tag}_warm.npz'
if os.path.exists(wf):
    ws = np.load(wf); sol = sol.solve(warm_start=True, x=ws['x'], y=ws['y'], s=ws['s'])
else:
    sol = sol.solve()
np.savez(wf, x=sol['x'], y=sol['y'], s=sol['s'])
ts = time.time() - t; res('sdp')
np.savez(f'results/famcert_{tag}_dual.npz', y=sol['y'], info=str(sol['info']))
print('sdp', sol['info']['status'], sol['info']['pobj'], sol['info']['iter'], flush=True)
del A, K; import gc; gc.collect()
v = verify(F, Gc, sol, n); res('verify')
out = dict(th=th, cT=cT, slice_links=(s1, s2), free=free, slots=slots, n=n, tail=tail, sdp_min_g_normalized=sol['info']['pobj'], status=sol['info']['status'],
           iters=sol['info']['iter'], secs=ts, **v, certified=bool(v['g_lower'] > 0),
           statement=f'h(x) <= {cT} for all x with links {s1},{s2} on the off-diagonal slice (any phases) and links {free} arbitrary in SU(2), static twist {th}, s<=2 float model')
out.pop('lmin_blocks', None); print(json.dumps(out, indent=1)); json.dump(out, open(f'results/famcert_{tag}.json', 'w'), indent=1)
np.savez(f'results/famcert_{tag}_dual.npz', y=sol['y'])
