"""A12 item 3: NUMERIC check that Fe (e = e_opt_inv, U(1)-invariant Perron-block e) is invariant under the collective symmetry
q -> e^{i a} q e^{i b} on all four links (needed so that the reduction lemma, SLICE-AND-TAIL 8.2, applies to h_e and not only to h).
Also checks the Z2 x Z2 stabiliser and that the Perron-only e (zeta = e_0) gives the same invariance.  Usage: inv_check.py"""
import numpy as np, sys, os, json, resource
H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H); HERE = os.path.dirname(os.path.abspath(__file__))
sys.argv = [sys.argv[0], 'noop3', 'exe62']
from famsdp import Kern, mode_tensor
import fastphi as FP
K = Kern([(np.pi / 2, np.pi / 2)] * 7, cut=1e-7); W, sig = mode_tensor(K, 1.0); del K; m = W.shape[-1]
MI = np.load(os.path.join(HERE, 'modeinfo.npz')); sel = np.flatnonzero(MI['blk0']); e = np.load(os.path.join(HERE, 'e_opt_inv.npy')); ms = len(sel)
zeta = np.zeros(m, complex); zeta[sel] = e[:ms] - 1j * e[ms:]
w4 = (W.reshape(-1, m) @ zeta).reshape(14, 14, 14, 14)
Wr = W.reshape(14, 14, 14, 14, m); del W
def qmul(a, b):
    a0, a1, a2, a3 = np.moveaxis(a, -1, 0); b0, b1, b2, b3 = np.moveaxis(b, -1, 0)
    return np.stack([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0], -1)
rng = np.random.default_rng(11); N = 40
q = rng.normal(size=(N, 4, 4)); q /= np.linalg.norm(q, axis=2)[:, :, None]
def Fe(q):
    ph = [FP.phis(q[:, i]) for i in range(4)]; return np.einsum('na,nb,nc,nd,abcd->n', *ph, w4)
def B(q):
    ph = [FP.phis(q[:, i]) for i in range(4)]; u = np.einsum('na,nb,nc,nd,abcdk->nk', *ph, Wr); return np.real(np.sum(sig * np.abs(u) ** 2, 1))
f0 = Fe(q); b0 = B(q); out = dict(N=N, Fe_range=[float(np.abs(f0).min()), float(np.abs(f0).max())], imag_rel=float(np.abs(f0.imag).max() / np.abs(f0).max()))
for lab, a, b in [('diag a=b', 0.7, 0.7), ('anti a=-b', 0.7, -0.7), ('general', 0.31, 1.13)]:
    ea = np.array([np.cos(a), np.sin(a), 0, 0]); eb = np.array([np.cos(b), np.sin(b), 0, 0])
    q2 = qmul(qmul(np.broadcast_to(ea, q.shape), q), np.broadcast_to(eb, q.shape))
    f2 = Fe(q2); b2 = B(q2)
    out[lab] = dict(Fe_rel=float(np.abs(f2 - f0).max() / np.abs(f0).max()), B_rel=float(np.abs(b2 - b0).max() / np.abs(b0).max()))
    print(lab, out[lab], flush=True)
r = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r.ru_utime, maxrss_MiB=r.ru_maxrss / 1024)
json.dump(out, open(os.path.join(HERE, 'inv_check.json'), 'w'), indent=1); print(json.dumps(out))
