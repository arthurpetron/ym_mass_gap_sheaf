"""NUMERIC: sampled sup of h (one-point CS function incl. tail, as certified by the march) for the model selected by P2OPP_MODEL.
20000 Haar points + slice grid (ng=12) + Nelder-Mead from the 8 best.  Usage: P2OPP_MODEL=ex hsup.py"""
import numpy as np, sys, os, json, time, resource
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01')
import kern as KN
from scipy.optimize import minimize
K = KN.Kern([(np.pi / 2, np.pi / 2)] * 7, cut=1e-7)
def H(Q): a, t, u2 = K.h(Q); return a + t, u2
rng = np.random.default_rng(4); Q = rng.normal(size=(20000, 16)); S = KN.slice_pts(12).reshape(-1, 16); Qa = np.concatenate([Q, S])
hv, u2 = H(Qa); o = np.argsort(-hv)[:8]; loc = []
for i in o:
    r = minimize(lambda z: -H(z[None])[0][0], Qa[i], method='Nelder-Mead', options=dict(maxfev=4000, xatol=1e-6, fatol=1e-9))
    q = r.x.reshape(4, 4); q0 = q[0] / np.linalg.norm(q[0]); loc.append(dict(h=float(-r.fun), psi_link0=float(np.arcsin(min(1, np.hypot(q0[0], q0[1]))))))
loc.sort(key=lambda t: -t['h'])
out = dict(model=KN.MODEL, s0=float(K.s0), lam0=float(K.s0 ** (1 / 7)), nmodes=int(K.nmodes), h_max_random=float(hv[:20000].max()), h_max_slice_grid=float(hv[20000:].max()),
           u2_min_sample=float(u2.min()), h_sup_est=loc[0]['h'], local=loc, cpu_s=time.process_time(), maxrss_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024)
print(json.dumps(out, indent=1)); json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), f'hsup_{KN.MODEL}.json'), 'w'), indent=1)
