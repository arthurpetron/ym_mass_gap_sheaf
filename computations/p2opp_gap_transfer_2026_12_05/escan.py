"""Sampled diagnostics for the gap-transfer lemma (NUMERIC; the certificate is separate).
D^_g = B^_ex - g B^_t, E_g = |D^_g| (blockwise matrix absolute value, so E_g >= +-D^_g exactly per block).
At Haar-random x (and pairs): r_g = max E_g(x,x)/B_t(x,x); eps_g = max |B_ex/(g B_t) - 1| over pairs; bound r_g e^{Delta_t/2}/g.
Usage: escan.py g1,g2,...  [npts] [npair]"""
import numpy as np, sys, os, json, time, resource
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from tblocks import *
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_cert_2026_12_01'); import fastphi as FP
gs = [float(v) for v in sys.argv[1].split(',')]; NP = int(sys.argv[2]) if len(sys.argv) > 2 else 3000; NQ = int(sys.argv[3]) if len(sys.argv) > 3 else 300
get = load(4); rng = np.random.default_rng(5); Q = rng.normal(size=(NP, 4, 4)); Q /= np.linalg.norm(Q, axis=2)[:, :, None]
ph = [FP.phis(Q[:, a]) for a in range(4)]
bt = np.zeros(NP); bex = np.zeros(NP); eg = np.zeros((len(gs), NP)); Pt = np.zeros((NQ, NQ), complex); Pe = np.zeros((NQ, NQ), complex)
t0 = time.process_time(); Tspec_min = 9
for b, k in enumerate(KEYS):
    I = BL.BLK[k]; kh = BL.kh[I]
    F = ph[0][:, BL.IDX4[0, I]] * ph[1][:, BL.IDX4[1, I]] * ph[2][:, BL.IDX4[2, I]] * ph[3][:, BL.IDX4[3, I]]
    Bt, lt = Bhat(get(0, b), kh); Be, le = Bhat(get(1, b), kh); Tspec_min = min(Tspec_min, lt.min(), le.min())
    q = lambda A: np.real(np.einsum('ni,ni->n', F @ A, F.conj()))
    bt += q(Bt); bex += q(Be)
    Pt += F[:NQ] @ Bt @ F[:NQ].conj().T; Pe += F[:NQ] @ Be @ F[:NQ].conj().T
    for j, g in enumerate(gs): eg[j] += q(habs(Be - g * Bt))
print('blocks done cpu', time.process_time() - t0, flush=True)
Pt = Pt.real; Pe = Pe.real; Rr = Pe / Pt
def logcr(L):
    best = 0
    for i in range(L.shape[0]):
        dd = L[i][None, :] - L; best = max(best, (dd.max(1) + (-dd).max(1)).max())
    return float(best)
out = dict(npts=NP, npair=NQ, Bt_min=float(bt.min()), ratio_diag_ex_t=[float((bex / bt).min()), float((bex / bt).max())],
           ratio_pairs=[float(Rr.min()), float(Rr.max())], delta_sample_t=logcr(np.log(Pt)), delta_sample_ex=logcr(np.log(Pe)), Tspec_min=float(Tspec_min), per_g={})
for j, g in enumerate(gs):
    r = float((eg[j] / bt).max()); eps = float(np.abs(Rr / g - 1).max())
    out['per_g'][g] = dict(r_sample=r, r_mean=float((eg[j] / bt).mean()), eps_pairs_sample=eps, bound_eps_from_r=r * np.exp(3.317 / 2) / g)
out['cpu_s'] = time.process_time(); out['maxrss_MiB'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024
print(json.dumps(out, indent=1)); json.dump(out, open('escan.json', 'w'), indent=1)
