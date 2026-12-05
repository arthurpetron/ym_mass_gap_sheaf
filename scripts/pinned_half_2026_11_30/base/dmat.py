"""Evaluate the orthonormal Peter-Weyl basis phi_{s,a,b}(U) = sqrt(s+1) D^{s/2}_{ab}(U) at points of SU(2),
in the convention of rotor.py (validated pointwise against Xmat / Ymat in test_dmat)."""
import numpy as np, sys
sys.path.insert(0, __file__.rsplit('/', 2)[0])
from rotor import *
from scipy.linalg import expm

def su2_from(alpha, n):
    s = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.array([[1, 0], [0, -1]])]
    return expm(-1j * alpha / 2 * sum(n[k] * s[k] for k in range(3)))

def rand_su2(rng, k):
    q = rng.standard_normal((k, 4)); q /= np.linalg.norm(q, axis=1)[:, None]
    return [np.array([[a + 1j * b, -c + 1j * d], [c + 1j * d, a - 1j * b]]) for a, b, c, d in q]

def axis_angle(U):
    # U = cos(alpha/2) - i sin(alpha/2) n.sigma
    c = np.clip(np.real(np.trace(U)) / 2, -1, 1); alpha = 2 * np.arccos(c)
    sh = np.sin(alpha / 2)
    if abs(sh) < 1e-14: return alpha, np.array([0, 0, 1.0])
    n = np.array([-np.imag(U[0, 1] + U[1, 0]) / 2, np.real(U[1, 0] - U[0, 1]) / 2, -np.imag(U[0, 0] - U[1, 1]) / 2]) / sh
    return alpha, n / np.linalg.norm(n)

def Dj(s, U, conv):
    alpha, n = axis_angle(U)
    J = spin_gens(s)
    M = expm(-1j * alpha * sum(n[k] * J[k] for k in range(3)))
    return {'id': M, 'T': M.T, 'C': M.conj(), 'CT': M.conj().T}[conv]

def phi(S, U, conv='id'):
    idx, _ = basis(S)
    out = np.zeros(len(idx), complex); cache = {}
    for i, (s, a, b) in enumerate(idx):
        if s not in cache: cache[s] = Dj(s, U, conv)
        out[i] = np.sqrt(s + 1) * cache[s][a, b]
    return out
