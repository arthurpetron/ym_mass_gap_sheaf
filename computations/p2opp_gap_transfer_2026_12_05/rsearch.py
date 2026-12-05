"""NUMERIC search for sup_x E(x,x)/B_t(x,x) over SU(2)^4 (low-rank factors, modes with |eig| >= CUT*max kept; for search only)
and its location in the reduction parameter psi(x) = arcsin|z1(link 0)|.  Usage: rsearch.py [nrand] [nlocal]"""
import numpy as np, sys, os, json, time, resource
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from tblocks import *
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_cert_2026_12_01'); import fastphi as FP
from scipy.optimize import minimize
NR = int(sys.argv[1]) if len(sys.argv) > 1 else 20000; NL = int(sys.argv[2]) if len(sys.argv) > 2 else 12; CUT = 1e-10
off = np.load(os.path.join(HERE, 'texb_SP4_off.npy')); tot = int(off[-1]); fn = os.path.join(HERE, 'ebt.bin')
def rd(row, b):
    n = SIZES[b]
    with open(fn, 'rb') as f: f.seek((row * tot + int(off[b])) * 16); return np.frombuffer(f.read(n * n * 16), np.complex128).reshape(n, n)
fac = []; mx = [0, 0]; nm = [0, 0]
for b in range(len(KEYS)):
    for row in (0, 1):
        ev = np.linalg.eigvalsh(rd(row, b)); mx[row] = max(mx[row], np.abs(ev).max())
for b, k in enumerate(KEYS):
    I = BL.BLK[k]; F = []
    for row in (0, 1):
        ev, Q = np.linalg.eigh(rd(row, b)); keep = np.abs(ev) >= CUT * mx[row]; nm[row] += keep.sum(); F.append((Q[:, keep] * np.sqrt(np.abs(ev[keep])), np.sign(ev[keep])))
    fac.append((I, F))
print('modes kept', nm, 'cpu', time.process_time(), flush=True)
def vals(Q):
    Q = np.asarray(Q).reshape(-1, 4, 4); Q = Q / np.linalg.norm(Q, axis=2)[:, :, None]; ph = [FP.phis(Q[:, a]) for a in range(4)]
    v = np.zeros((2, len(Q)))
    for I, F in fac:
        Phi = ph[0][:, BL.IDX4[0, I]] * ph[1][:, BL.IDX4[1, I]] * ph[2][:, BL.IDX4[2, I]] * ph[3][:, BL.IDX4[3, I]]
        for row in (0, 1):
            a = Phi @ F[row][0]; v[row] += (np.abs(a) ** 2) @ F[row][1]
    return v[1] / v[0], v[0]
def psi(Q): q = np.asarray(Q).reshape(4, 4)[0]; q = q / np.linalg.norm(q); return float(np.arcsin(min(1, np.hypot(q[0], q[1]))))
rng = np.random.default_rng(11); best = []
for c0 in range(0, NR, 2000):
    Q = rng.normal(size=(2000, 4, 4)); r, bt = vals(Q); o = np.argsort(-r)[:NL]; best += [(r[i], Q[i]) for i in o]
best = sorted(best, key=lambda t: -t[0])[:NL]; print('random top', [round(b[0], 5) for b in best], flush=True)
loc = []
for r0, q0 in best:
    res = minimize(lambda z: -vals(z)[0][0], q0.ravel(), method='Nelder-Mead', options=dict(maxfev=1500, xatol=1e-5, fatol=1e-8))
    loc.append(dict(r0=float(r0), r=float(-res.fun), psi=psi(res.x), Bt=float(vals(res.x)[1][0]), x=(res.x.reshape(4, 4) / np.linalg.norm(res.x.reshape(4, 4), axis=1)[:, None]).tolist()))
    print(loc[-1]['r0'], loc[-1]['r'], loc[-1]['psi'], flush=True)
loc.sort(key=lambda t: -t['r'])
out = dict(nrand=NR, cut=CUT, modes=[int(m) for m in nm], r_sup_est=loc[0]['r'], local=loc, cpu_s=time.process_time(), maxrss_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024)
json.dump(out, open(os.path.join(HERE, 'rsearch.json'), 'w'), indent=1); print('sup est', out['r_sup_est'], 'cpu', out['cpu_s'], 'rss', out['maxrss_MiB'])
