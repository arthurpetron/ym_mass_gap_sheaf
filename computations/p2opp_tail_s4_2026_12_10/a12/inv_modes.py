"""A12 item 3/4: NUMERIC.  Charges of the kept modes under the anti-diagonal collective U(1) q -> e^{ia} q e^{-ia} (all links) and
under the diagonal U(1) q -> e^{ia} q e^{ia}.  Fit u(g q) = u(q) R_g on random 4-link points; report whether R_g is diagonal and the charges.
Writes modeinfo_G.npz with mask inv0 = (Perron block) & (anti-diagonal charge 0)."""
import numpy as np, sys, os, json, resource
H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H); HERE = os.path.dirname(os.path.abspath(__file__))
sys.argv = [sys.argv[0], 'noop3', 'exe62']
from famsdp import Kern, mode_tensor
import fastphi as FP
K = Kern([(np.pi / 2, np.pi / 2)] * 7, cut=1e-7); W, sig = mode_tensor(K, 1.0); del K; m = W.shape[-1]; Wr = W.reshape(-1, m); del W
MI = np.load(os.path.join(HERE, 'modeinfo.npz')); blk0 = MI['blk0']
def qmul(a, b):
    a0, a1, a2, a3 = np.moveaxis(a, -1, 0); b0, b1, b2, b3 = np.moveaxis(b, -1, 0)
    return np.stack([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0], -1)
rng = np.random.default_rng(5); N = 400
q = rng.normal(size=(N, 4, 4)); q /= np.linalg.norm(q, axis=2)[:, :, None]
def u(q):
    ph = [FP.phis(q[:, i]) for i in range(4)]; T = np.einsum('na,nb->nab', ph[0], ph[1]).reshape(len(q), -1); T2 = np.einsum('na,nb->nab', ph[2], ph[3]).reshape(len(q), -1)
    return np.einsum('ni,nj,ijk->nk', T, T2, Wr.reshape(196, 196, m), optimize=True)
u0 = u(q); out = dict(m=m)
def act(a, b):
    ea = np.array([np.cos(a), np.sin(a), 0, 0]); eb = np.array([np.cos(b), np.sin(b), 0, 0])
    return qmul(qmul(np.broadcast_to(ea, q.shape), q), np.broadcast_to(eb, q.shape))
for lab, a, b in [('anti', 0.1, -0.1), ('diag', 0.1, 0.1)]:
    u1 = u(act(a, b)); R = np.linalg.lstsq(u0, u1, rcond=None)[0]
    fit = float(np.abs(u0 @ R - u1).max() / np.abs(u1).max()); off = R - np.diag(np.diag(R)); offr = float(np.abs(off).max())
    ch = np.angle(np.diag(R)) / (2 * a); out[lab] = dict(fit=fit, offdiag_max=offr, diag_abs_dev=float(np.abs(np.abs(np.diag(R)) - 1).max()),
        charges_perron_block=sorted(set(np.round(ch[blk0], 3).tolist())), charges_all=sorted(set(np.round(ch, 3).tolist())))
    print(lab, out[lab], flush=True)
    if lab == 'anti': cha = ch
inv0 = blk0 & (np.abs(cha) < 1e-6); out['n_perron_block'] = int(blk0.sum()); out['n_inv0'] = int(inv0.sum()); out['perron_col0_in_inv0'] = bool(inv0[0])
np.savez(os.path.join(HERE, 'modeinfo_G.npz'), inv0=inv0, charge_anti=cha)
r = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r.ru_utime, maxrss_MiB=r.ru_maxrss / 1024)
json.dump(out, open(os.path.join(HERE, 'inv_modes.json'), 'w'), indent=1); print(json.dumps(out))
