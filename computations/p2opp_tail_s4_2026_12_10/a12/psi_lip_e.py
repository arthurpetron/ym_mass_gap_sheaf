"""A12 item 1b: rigorous* psi-Lipschitz constant Lambda_F of the S-fixed certificate F(psi) = S + P_V(G_e(psi) - S) for the FREE-VECTOR form
G_e(psi) = (1+c) w(psi) w(psi)^H - sum_k x_k(psi) x_k(psi)^H - tail/n I, e fixed (U(1)-invariant e_opt), w(psi) = real form of X(psi) zeta.
Same method as psi_lip.py (trig degree <= 4 in psi; Lambda_F = 2 sum_m m ||P_V G_m||_op).  Usage: psi_lip_e.py tag"""
import numpy as np, sys, os, json
H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H); HERE = os.path.dirname(os.path.abspath(__file__))
tag = sys.argv[1]; sys.argv = [sys.argv[0], 'noop3', tag]
import k3admm as A
from famsdp import Kern, mode_tensor, phis_q
from elimk import single_Y
import fastphi as FP
st = A.structure(); n = st['n']; d = A.D(tag); c = float(np.load(os.path.join(d, 'lin.npz'))['c']); S0 = int(np.load(os.path.join(d, 'X.npz'))['S0'])
Ys = single_Y()[0]; Bm = np.array([Y.toarray().ravel() for Y in Ys]).astype(complex); Bm /= np.linalg.norm(Bm, axis=1)[:, None]; Pi1 = Bm.T @ Bm.conj()
def to_T(Am): return np.ascontiguousarray(Am.reshape(14, 14, 14, 14, 14, 14).transpose(0, 3, 1, 4, 2, 5)).reshape(196, -1)
def from_T(T): return np.ascontiguousarray(T.reshape(14, 14, 14, 14, 14, 14).transpose(0, 2, 4, 1, 3, 5)).reshape(n, n)
def PVt(T):
    T = Pi1 @ T; T = np.ascontiguousarray(T.reshape(196, 196, 196).transpose(1, 0, 2)).reshape(196, -1); T = Pi1 @ T
    T = np.ascontiguousarray(T.reshape(196, 196, 196).transpose(2, 1, 0)).reshape(196, -1); T = Pi1 @ T
    return np.ascontiguousarray(T.reshape(196, 196, 196).transpose(1, 2, 0)).reshape(196, -1)
K = Kern([(np.pi / 2, np.pi / 2)] * 7, cut=1e-7); W, sig = mode_tensor(K, 1.0); del K; m = W.shape[-1]
MI = np.load(os.path.join(HERE, 'modeinfo.npz')); sel = np.flatnonzero(MI['blk0']); e = np.load(os.path.join(HERE, 'e_opt_inv.npy')); ms = len(sel)
zeta = np.zeros(m, complex); zeta[sel] = e[:ms] - 1j * e[ms:]
rng = np.random.default_rng(7); q = rng.normal(size=(60, 4)); q /= np.linalg.norm(q, axis=1)[:, None]; Pm = FP.phis(q); P = np.linalg.lstsq(Pm, Pm.conj(), rcond=None)[0].T
w4 = (W.reshape(-1, m) @ zeta).reshape(14, 14, 14, 14)
w4c = np.einsum('ai,bj,ck,dl,abcd->ijkl', P, P, P, P, w4.conj()); w4r = 0.5 * (w4 + w4c)
# check: phi^T w4r real on random 4-link points
qq = rng.normal(size=(50, 4, 4)); qq /= np.linalg.norm(qq, axis=2)[:, :, None]; ph = [FP.phis(qq[:, i]) for i in range(4)]
v = np.einsum('na,nb,nc,nd,abcd->n', *ph, w4r); vv = np.einsum('na,nb,nc,nd,abcd->n', *ph, w4); realchk = float(np.abs(v.imag).max()); fechk = float(np.abs(v.real - vv.real).max())
print('real check', realchk, fechk, flush=True)
J = 17; ps = 2 * np.pi * np.arange(J) / J; sc = np.sqrt(1 + c)
def Xpsi(p):
    f0 = phis_q(np.array([np.sin(p), 0, np.cos(p), 0]))[0]
    X = np.tensordot(W, f0, axes=([S0], [0])).reshape(n, -1); w = np.tensordot(w4r, f0, axes=([S0], [0])).reshape(n)
    return np.concatenate([sc * w[:, None], X], 1)
wts = np.concatenate([[1.0], -np.ones(m)])
Xs = [Xpsi(p) for p in ps]; del W; A.res('X')
out = dict(tag=tag, c=c, real_check=realchk, Fe_check=fechk, coef={})
for mm in range(0, 9):
    Gm = np.zeros((n, n), complex)
    for j in range(J): Gm += ((Xs[j] * wts) @ Xs[j].conj().T) * (np.exp(-1j * mm * ps[j]) / J)
    fro = float(np.linalg.norm(Gm))
    if mm <= 4: Pp = from_T(PVt(to_T(Gm))); del Gm; op = float(np.linalg.norm(Pp, 2)); del Pp
    else: del Gm; op = None
    out['coef'][mm] = dict(fro_Gm=fro, op_PV_Gm=op); print(mm, out['coef'][mm], flush=True)
out['Lambda_F'] = 2 * sum(mm * out['coef'][mm]['op_PV_Gm'] for mm in range(1, 5)); out['max_fro_high'] = max(out['coef'][mm]['fro_Gm'] for mm in range(5, 9))
out['res'] = A.res('done') if False else None
import resource; out['cpu_s'] = resource.getrusage(resource.RUSAGE_SELF).ru_utime; out['maxrss_MiB'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024
print(json.dumps(out), flush=True); json.dump(out, open(os.path.join(d, 'psi_lip_e.json'), 'w'), indent=1); json.dump(out, open(os.path.join(HERE, 'psi_lip_e_%s.json' % tag), 'w'), indent=1)
