"""Rigorous* ψ-Lipschitz constant for the S-fixed certificate F(ψ) = S + P_V(G_c(ψ) - S):  G_c(ψ) = Σ_{|m|<=4} G_m e^{imψ} (link-0 features are
trig polynomials of degree <= 2 in ψ along q(ψ)), so ||F(ψ) - F(ψ')|| <= Σ_m ||P_V G_m||_op |e^{imψ} - e^{imψ'}| <= |ψ-ψ'| Λ_F, Λ_F = Σ_m |m| ||P_V G_m||_op.
Checks degree (coefficients |m| = 5..8 must vanish) using 17 samples.  Usage: psi_lip.py tag"""
import numpy as np, sys, os, json, time
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
tag = sys.argv[1]; sys.argv = [sys.argv[0], 'noop3', tag]
import k3admm as A
from famsdp import Kern, mode_tensor, phis_q
from elimk import single_Y
st = A.structure(); n = st['n']; d = A.D(tag); c = float(np.load(os.path.join(d, 'lin.npz'))['c'])
Ys = single_Y()[0]; Bm = np.array([Y.toarray().ravel() for Y in Ys]).astype(complex); Bm /= np.linalg.norm(Bm, axis=1)[:, None]; Pi1 = Bm.T @ Bm.conj()
def to_T(Am): return np.ascontiguousarray(Am.reshape(14, 14, 14, 14, 14, 14).transpose(0, 3, 1, 4, 2, 5)).reshape(196, -1)
def from_T(T): return np.ascontiguousarray(T.reshape(14, 14, 14, 14, 14, 14).transpose(0, 2, 4, 1, 3, 5)).reshape(n, n)
def PVt(T):
    T = Pi1 @ T; T = np.ascontiguousarray(T.reshape(196, 196, 196).transpose(1, 0, 2)).reshape(196, -1); T = Pi1 @ T
    T = np.ascontiguousarray(T.reshape(196, 196, 196).transpose(2, 1, 0)).reshape(196, -1); T = Pi1 @ T
    return np.ascontiguousarray(T.reshape(196, 196, 196).transpose(1, 2, 0)).reshape(196, -1)
S0 = int(np.load(os.path.join(d, 'X.npz'))['S0']); print('S0', S0, flush=True)
K = Kern([(np.pi / 2, np.pi / 2)] * 7, cut=1e-7); W, sig = mode_tensor(K, 1.0); del K; sigc = np.where(sig > 0, c, sig)
J = 17; ps = 2 * np.pi * np.arange(J) / J
Xs = [np.tensordot(W, phis_q(np.array([np.sin(p), 0, np.cos(p), 0]))[0], axes=([S0], [0])).reshape(n, -1) for p in ps]; del W; A.res('X')
out = dict(tag=tag, c=c, coef={})
for m in range(0, 9):
    Gm = np.zeros((n, n), complex)
    for j in range(J): Gm += ((Xs[j] * sigc) @ Xs[j].conj().T) * (np.exp(-1j * m * ps[j]) / J)
    if m == 0: Gm[np.diag_indices(n)] -= 0.0          # constant tail term drops out of differences
    fro = float(np.linalg.norm(Gm))
    if m <= 4:
        P = from_T(PVt(to_T(Gm))); del Gm; op = float(np.linalg.norm(P, 2)); del P
    else: del Gm; op = None
    out['coef'][m] = dict(fro_Gm=fro, op_PV_Gm=op); print(m, out['coef'][m], flush=True); A.res(f'm{m}')
LF = 2 * sum(m * out['coef'][m]['op_PV_Gm'] for m in range(1, 5))   # G_{-m} = G_m^* (Hermitian G), same norm
out['Lambda_F'] = LF; out['max_fro_high'] = max(out['coef'][m]['fro_Gm'] for m in range(5, 9)); print('Lambda_F', LF, flush=True)
json.dump(out, open(os.path.join(d, 'psi_lip.json'), 'w'), indent=1)
