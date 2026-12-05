"""Build and check C(psi) = r B_t,psi - E_psi (units of s0) for the transfer certificate; saves grt_C_{psi}_{r}.npy (NOT committed).
Check: Phi_F^T C conj Phi_F vs direct full-space evaluation r B_t(x,x) - E(x,x) at random x with link 0 = q(psi).  Usage: grt_C.py psi r"""
import numpy as np, sys, os, json, time, resource
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from grt_common import *
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_cert_2026_12_01'); import fastphi as FP
ps, r = float(sys.argv[1]), float(sys.argv[2])
(B,), (E,) = build_pair([ps]); C = r * B - E
rng = np.random.default_rng(3); QF = rng.normal(size=(40, 3, 4)); QF /= np.linalg.norm(QF, axis=2)[:, :, None]
Q4 = np.concatenate([np.broadcast_to(q_of(ps), (40, 1, 4)), QF], 1); ph = [FP.phis(Q4[:, a]) for a in range(4)]
dB = np.zeros(40); dE = np.zeros(40)
for b, k in enumerate(KEYS):
    I = BL.BLK[k]; Phi = ph[0][:, BL.IDX4[0, I]] * ph[1][:, BL.IDX4[1, I]] * ph[2][:, BL.IDX4[2, I]] * ph[3][:, BL.IDX4[3, I]]
    dB += np.real(np.einsum('ni,ni->n', Phi @ rd(0, b), Phi.conj())) / S0; dE += np.real(np.einsum('ni,ni->n', Phi @ rd(1, b), Phi.conj())) / S0
gB, gE = evalq(B, QF), evalq(E, QF)
fn = os.path.join(HERE, f'grt_C_{ps}_{r}.npy'); np.save(fn, C)
out = dict(psi=ps, r=r, check_B=float(np.abs(gB - dB).max() / np.abs(dB).max()), check_E=float(np.abs(gE - dE).max() / np.abs(dE).max()),
           sample_ratio_max=float((dE / dB).max()), sample_Bt_min=float(dB.min()), normC=float(np.linalg.norm(C)), cpu_s=time.process_time(),
           maxrss_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024)
print(json.dumps(out, indent=1))
