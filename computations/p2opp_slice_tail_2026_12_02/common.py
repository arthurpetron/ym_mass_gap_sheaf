"""Shared helpers for p2opp_slice_tail_2026_12_02. NUMERIC unless stated."""
import numpy as np, sys, os, time, resource
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01')
from kern import Kern, IDX4, res
import fastphi as FP
sys.path.append('/workspace/p2opp_pylib')
d = 14
def mode_tensor(K, c):
    """columns: col0 = Perron coefficient vector a0 (weight +c), cols k>=1 = sqrt(sigma_k) a_k (weight -1).
    Returns W (14,14,14,14,m) complex and signs vector (c, -1, -1, ...)."""
    cols = []; sig = []
    for key, I, U, s, Wm in K.modes:
        for j in range(len(s)):
            v = np.zeros(d ** 4, complex); v[I] = U[:, j]
            if s[j] == K.s0 and j == 0 and key == K.k0[0]:
                cols.insert(0, v); sig.insert(0, c)
            else:
                cols.append(v * np.sqrt(abs(s[j]) / K.s0)); sig.append(-1.0)
    W = np.array(cols).T.reshape((d,) * 4 + (len(cols),))
    return W, np.array(sig)
def phis_q(q):
    q = np.asarray(q, float).reshape(-1, 4); q = q / np.linalg.norm(q, axis=1)[:, None]; return FP.phis(q)
def moment_basis(nlink=1, nsamp=600, seed=0):
    """real-orthonormal basis of span{phi(q) phi(q)^*} (Hermitian 14x14) as list of matrices (rank 55)."""
    rng = np.random.default_rng(seed); q = rng.normal(size=(nsamp, 4)); P = phis_q(q)
    M = np.einsum('ni,nj->nij', P, P.conj()).reshape(nsamp, -1)
    R = np.concatenate([M.real, M.imag], 1)
    u, s, vt = np.linalg.svd(R, full_matrices=False); r = int((s > 1e-9 * s[0]).sum())
    B = vt[:r]; B = B[:, :196] + 1j * B[:, 196:]
    B = B.reshape(r, 14, 14); B = 0.5 * (B + np.conj(np.transpose(B, (0, 2, 1))))
    return B, r
def sparse_moment_basis():
    """Sparse real-parametrised basis of span{phi phi^*} built from compressions of multiplication by D^{t/2}_{ab}, t<=4
    (Ymat, rotor conventions).  Returns list of Hermitian 14x14 matrices (sparse-ish), verified to span phi phi^* (residual)."""
    sys.path.insert(0, '/workspace/ladder_wt/scripts/pinned_half_2026_11_30'); import rotor
    cand = []
    for t in range(5):
        for a in range(t + 1):
            for b in range(t + 1):
                Y = rotor.Ymat(2, t, a, b).toarray()
                cand += [Y + Y.T, 1j * (Y - Y.T)]
    # select independent subset greedily (keep sparsity)
    basis = []; Mrows = []
    for C in cand:
        if np.abs(C).max() < 1e-14: continue
        v = np.concatenate([C.real.ravel(), C.imag.ravel()])
        if Mrows:
            A = np.array(Mrows); r0 = np.linalg.matrix_rank(A, 1e-10)
            if np.linalg.matrix_rank(np.vstack([A, v]), 1e-10) == r0: continue
        Mrows.append(v); basis.append(C)
    rng = np.random.default_rng(7); P = phis_q(rng.normal(size=(50, 4)))
    A = np.array(Mrows).T; resid = 0
    for p in P:
        Z = np.outer(p, p.conj()); v = np.concatenate([Z.real.ravel(), Z.imag.ravel()])
        y = np.linalg.lstsq(A, v, rcond=None)[0]; resid = max(resid, np.abs(A @ y - v).max())
    return basis, resid
