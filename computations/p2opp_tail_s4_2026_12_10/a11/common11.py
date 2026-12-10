"""Addendum 11 helpers: S=2 ex-model (P2OPP_MODEL=ex) h_e landscape on a slice. NUMERIC unless stated.
u_k(x) = sum_abc phi(x1)_a phi(x2)_b phi(x3)_c X[abc,k] (link 0 contracted with phi(q(psi))), col 0 = Perron coefficient,
cols k>=1 scaled by sqrt(|s_k|/s0).  B(x,x)/s0 <= |u_0|^2 + sum_{k>=1}|u_k|^2 + tail (L1 majorant used by every certificate)."""
import numpy as np, sys, os, time, resource, json
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_cert_2026_12_01')
import fastphi as FP
K3 = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02/results/k3'
def res(tag=''):
    r = resource.getrusage(resource.RUSAGE_SELF)
    return dict(tag=tag, cpu_s=round(r.ru_utime + r.ru_stime, 1), maxrss_MiB=round(r.ru_maxrss / 1024, 1))
def load(tag='ex9149'):
    Z = np.load(os.path.join(K3, tag, 'X.npz')); X = Z['X']; return X.reshape(14, 14, 14, -1), float(Z['tail'])
def qmul(a, b):
    a0, a1, a2, a3 = np.moveaxis(a, -1, 0); b0, b1, b2, b3 = np.moveaxis(b, -1, 0)
    return np.stack([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0], -1)
def qexp(t):
    n = np.linalg.norm(t, axis=-1, keepdims=True); s = np.where(n > 0, np.sin(n) / np.where(n > 0, n, 1), 1.0)
    return np.concatenate([np.cos(n), s * t], -1)
def haar(rng, N, k=3):
    q = rng.normal(size=(N, k, 4)); return q / np.linalg.norm(q, axis=-1, keepdims=True)
def U(Xt, q):
    """q (N,3,4) -> u (N,m)"""
    p = [FP.phis(q[:, i]) for i in range(3)]
    x = np.einsum('abck,na->nbck', Xt, p[0], optimize=True); x = np.einsum('nbck,nb->nck', x, p[1]); return np.einsum('nck,nc->nk', x, p[2])
def hval(Xt, tail, q, B=250):
    u = np.concatenate([U(Xt, q[i:i + B]) for i in range(0, len(q), B)]) if len(q) > B else U(Xt, q); u0 = u[:, 0]; a = np.sum(np.abs(u[:, 1:]) ** 2, 1); return (a + tail) / np.abs(u0) ** 2, u
