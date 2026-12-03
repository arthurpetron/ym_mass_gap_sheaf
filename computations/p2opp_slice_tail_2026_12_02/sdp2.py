"""Pair (two-link) moment relaxation: min tr(G Z) over Z in span{B_a (x) B_b}, Z >= 0 (196x196 Hermitian), tr Z/196 = 1.
Lower-bounds min_{q_i,q_j} phi_ij^* G phi_ij (since |phi_i (x) phi_j|^2 = 196).  NUMERIC (SCS)."""
import numpy as np, scipy.sparse as sp, scs
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import sparse_moment_basis
class PairRelax:
    def __init__(self):
        B1, r = sparse_moment_basis(); self.B1 = [sp.csr_matrix(b) for b in B1]
        n = 196; self.n = n; N = 2 * n; self.N = N
        # svec index map for real embedding [[X,-Y],[Y,X]] (column-major lower triangle, offdiag * sqrt2)
        rows = []; cols = []; vals = []; self.Bk = []
        trace = []
        k = 0
        for a in self.B1:
            for b in self.B1:
                Z = sp.kron(a, b, format='coo'); self.Bk.append(Z.tocsr())
                X = Z.real if np.iscomplexobj(Z.data) else Z
                ii, jj, zz = Z.row, Z.col, Z.data
                # real embedding entries
                R = np.concatenate([ii, ii + n, ii, ii + n]); C = np.concatenate([jj, jj + n, jj + n, jj])
                V = np.concatenate([zz.real, zz.real, -zz.imag, zz.imag])
                m = R >= C; R, C, V = R[m], C[m], V[m]
                V = np.where(R == C, V, V * np.sqrt(2))
                idx = C * N - C * (C - 1) // 2 + (R - C)     # column-major lower-triangle index
                rows.append(idx); cols.append(np.full(len(idx), k)); vals.append(-V)
                trace.append(Z.diagonal().sum().real / n); k += 1
        self.m = k; L = N * (N + 1) // 2
        Apsd = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(L, k))
        Apsd.sum_duplicates()
        self.A = sp.vstack([sp.csr_matrix(np.array(trace)[None, :]), Apsd]).tocsc(); self.b = np.zeros(L + 1); self.b[0] = 1
    def solve(self, G, eps=1e-8, iters=100000):
        c = np.array([(Bk.multiply(G.T)).sum().real for Bk in self.Bk])
        sol = scs.SCS(dict(A=self.A, b=self.b, c=c), dict(z=1, s=[self.N]), eps_abs=eps, eps_rel=eps, verbose=False, max_iters=iters).solve()
        return sol['info']['pobj'], sol['info']['dobj'], sol['info']['status'], sol
