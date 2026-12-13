"""A114 shared helpers (a114_lib.py): link-map operators in the K-real basis and G'(psi), Gt(d) assembly from build25 caches (C0..C8 = exact degree-4 trig
coefficients in psi).  Link map f: SU(2) -> SU(2) acts on the 14 per-link features (spin 0, 1/2, 1 matrix coefficients) by u (least-squares fit on 400 Haar points; fit error
recorded), on the three free links by u (x) u (x) u, and in the K-real basis by M = Q^T (u^{(x)3}) Q with the Z2 (K) off-blocks recorded and then zeroed (as a113_prep.Up).  U(1)-false."""
import numpy as np, os, sys, math, gc
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'); sys.path.insert(0, HERE)
os.environ.setdefault('BTAG', 'a112_01'); os.environ.setdefault('DATA25', '/tmp/ym35/a112/k01')
from common25 import Q, npl, n
argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']; from common import phis_q; sys.argv = argv
PI = math.pi; d = 14
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def sv(p, A): np.ascontiguousarray(A, dtype=np.float64).tofile(p)
def qmul(a, b):
    a0, a1, a2, a3 = np.moveaxis(a, -1, 0); b0, b1, b2, b3 = np.moveaxis(b, -1, 0)
    return np.stack([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0], -1)
rng = np.random.default_rng(3); qs = rng.normal(size=(400, 4)); qs /= np.linalg.norm(qs, axis=1)[:, None]; Pq = phis_q(qs)
QI = np.array([0, 1., 0, 0]); QIinv = np.array([0, -1., 0, 0])
def u_fit(f):
    Mt, *_ = np.linalg.lstsq(Pq, phis_q(f(qs)), rcond=None); fe = float(np.abs(Pq @ Mt - phis_q(f(qs))).max()); u = Mt.T
    return np.real(u).copy(), dict(fit_err=fe, u_imag=float(np.abs(np.imag(u)).max()))
def u_left(dl):   # f -> f(e^{j dl} g)  (Theorem-J gauge, A112 U'(dl))
    h = np.broadcast_to(np.array([math.cos(dl), 0, math.sin(dl), 0]), qs.shape); return u_fit(lambda q: qmul(h, q))
def u_adi():      # f -> f(Ad_i g) = f(i g i^{-1})   (map '-iqi' of a113_sym)
    A = np.broadcast_to(QI, qs.shape); B = np.broadcast_to(QIinv, qs.shape); return u_fit(lambda q: qmul(qmul(A, q), B))
def kop(u):
    T = Q.reshape(d, d, d, n); T = np.einsum('ia,ajk...->ijk...', u, T); T = np.einsum('jb,ibk...->ijk...', u, T); T = np.einsum('kc,ijc...->ijk...', u, T)
    M = Q.T @ T.reshape(d ** 3, n); del T; gc.collect()
    kb = float(max(np.abs(M[:npl, npl:]).max(), np.abs(M[npl:, :npl]).max())); M[:npl, npl:] = 0; M[npl:, :npl] = 0; return M, kb
def coefs(p): return [1.0] + [math.cos(m * p) for m in range(1, 5)] + [math.sin(m * p) for m in range(1, 5)]
def Gp(D, p):
    w = coefs(p); F = np.zeros((n, n))
    for k in range(9): F += w[k] * np.fromfile(os.path.join(D, f'C{k}.bin'), dtype=np.float64).reshape(n, n)
    return 0.5 * (F + F.T)
def Gt(D, dl, M=None):
    if M is None: M, _ = kop(u_left(dl)[0])
    G = M @ Gp(D, PI / 2 + dl) @ M.T; return 0.5 * (G + G.T)
