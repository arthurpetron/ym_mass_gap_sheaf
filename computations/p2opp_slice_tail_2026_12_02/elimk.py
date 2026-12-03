"""Block-reduced moment relaxation for k free links (others fixed).  Exactness-tested NUMERIC tool; rigorous verification in verify step.
Features phi_F = kron_{a in F} phi(q_a) (14^k).  G_N = sum_{k>=1} sigma_k c_k c_k^* + tail I/14^k,  G_D = c_0 c_0^*.
SUP problem:  max <G_N, Z> s.t. <G_D, Z> = 1, Z in span{X_M} (moment span), Z >= 0   (= sup h over free links if exact).
DMIN problem: min <G_D, Z> s.t. tr Z / 14^k = 1, ...                                 (= min |u0|^2 over free links if exact).
If the fixed links lie on the off-diagonal slice, the diagonal U(1) (z -> e^{i a s3} z e^{i a s3}) fixes them, so G commutes with
the free-link charge Q = sum (qL + qR) and Z can be taken block diagonal."""
import numpy as np, scipy.sparse as sp, sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
sys.path.insert(0, '/workspace/ladder_wt/scripts/pinned_half_2026_11_30'); import rotor
import scs
idx1 = rotor.basis(2)[0]; Q1 = np.array([2 * a + 2 * b - 2 * s for s, a, b in idx1])
def single_Y():
    Ys = []; dl = []
    for t in range(5):
        for a in range(t + 1):
            for b in range(t + 1):
                Ys.append(sp.csr_matrix(rotor.Ymat(2, t, a, b))); dl.append(2 * a + 2 * b - 2 * t)
    n = len(Ys); conj = [None] * n
    for i in range(n):
        Ti = Ys[i].T.toarray()
        for j in range(n):
            Yj = Ys[j].toarray()
            for s_ in (1, -1):
                if np.abs(Ti - s_ * Yj).max() < 1e-12: conj[i] = (j, s_); break
            if conj[i]: break
        assert conj[i] is not None, i
    return Ys, np.array(dl), conj
class ElimK:
    def __init__(self, k, sym=True):
        self.k = k; self.n = 14 ** k
        Ys, dl, conj = single_Y(); self.Ys = Ys
        Qf = np.zeros(1, int)
        for _ in range(k): Qf = (Qf[:, None] + Q1[None, :]).ravel()
        self.Qf = Qf
        self.blocks = [np.flatnonzero(Qf == q) for q in sorted(set(Qf))] if sym else [np.arange(self.n)]
        pos = np.empty(self.n, int); bid = np.empty(self.n, int)
        for b, I in enumerate(self.blocks): pos[I] = np.arange(len(I)); bid[I] = b
        # multi-indices with total shift 0 (if sym), canonical under conjugation
        M = np.array(np.meshgrid(*[np.arange(len(Ys))] * k, indexing='ij')).reshape(k, -1).T
        if sym: M = M[dl[M].sum(1) == 0]
        cj = np.array([c[0] for c in conj]); sg = np.array([c[1] for c in conj])
        Mc = cj[M]; keyM = np.ravel_multi_index(M.T, (len(Ys),) * k); keyC = np.ravel_multi_index(Mc.T, (len(Ys),) * k)
        keep = keyM <= keyC; M = M[keep]; selfc = (keyM == keyC)[keep]; sgn = np.prod(sg[M], 1)
        self.cols = []        # list of (Hermitian sparse matrix in coo on full n)
        for Mi, sc, s_ in zip(M, selfc, sgn):
            X = Ys[Mi[0]]
            for j in Mi[1:]: X = sp.kron(X, Ys[j], format='csr')
            X = X.tocoo()
            if sc:
                if s_ == 1: self.cols.append(X)
                else: self.cols.append(sp.coo_matrix(1j * X))
            else:
                Xt = X.T
                self.cols.append(sp.coo_matrix(X + Xt)); self.cols.append(sp.coo_matrix(1j * (X - Xt)))
        self.m = len(self.cols)
        # SCS PSD rows: per block, real embedding [[R,-I],[I,R]] of size 2 nb, column-major lower triangle, offdiag*sqrt2
        offs = np.cumsum([0] + [(2 * len(I)) * (2 * len(I) + 1) // 2 for I in self.blocks]); self.L = offs[-1]
        R = []; C = []; V = []
        self.trace = np.zeros(self.m)
        for ci, X in enumerate(self.cols):
            X = X.tocoo(); X.sum_duplicates(); i, j, z = X.row, X.col, X.data
            nz = np.abs(z) > 0; i, j, z = i[nz], j[nz], z[nz]
            assert np.all(bid[i] == bid[j]) or not sym, 'moment column not block diagonal'
            self.trace[ci] = np.real(z[i == j].sum())
            b = bid[i]; nb = np.array([len(I) for I in self.blocks])[b]; pi, pj = pos[i], pos[j]
            rr = np.concatenate([pi, pi + nb, pi, pi + nb]); cc = np.concatenate([pj, pj + nb, pj + nb, pj])
            vv = np.concatenate([z.real, z.real, -z.imag, z.imag]); bb = np.concatenate([b, b, b, b]); NB = 2 * np.concatenate([nb, nb, nb, nb])
            mk = (rr >= cc) & (vv != 0); rr, cc, vv, bb, NB = rr[mk], cc[mk], vv[mk], bb[mk], NB[mk]
            vv = np.where(rr == cc, vv, vv * np.sqrt(2))
            li = offs[bb] + cc * NB - cc * (cc - 1) // 2 + (rr - cc)
            R.append(li); C.append(np.full(len(li), ci)); V.append(-vv)
        self.Apsd = sp.csc_matrix((np.concatenate(V), (np.concatenate(R), np.concatenate(C))), shape=(self.L, self.m))
        self.Apsd.sum_duplicates(); self.offs = offs
        self.cones = [2 * len(I) for I in self.blocks]
    def lin(self, G):
        """<G, X_M> = tr(G X_M) for each column (G dense Hermitian n x n)."""
        out = np.empty(self.m)
        for ci, X in enumerate(self.cols):
            out[ci] = np.real(np.sum(G[X.col, X.row] * X.data))
        return out
    def solve(self, obj, eqrow, eqval, minimize=True, eps=1e-8, iters=200000, warm=None):
        A = sp.vstack([sp.csr_matrix(eqrow[None, :]), self.Apsd]).tocsc(); b = np.zeros(A.shape[0]); b[0] = eqval
        c = obj if minimize else -obj
        solver = scs.SCS(dict(A=A, b=b, c=c), dict(z=1, s=self.cones), eps_abs=eps, eps_rel=eps, verbose=False, max_iters=iters)
        sol = solver.solve(warm_start=warm is not None, x=None if warm is None else warm['x'], y=None if warm is None else warm['y'], s=None if warm is None else warm['s'])
        val = sol['info']['pobj'] if minimize else -sol['info']['pobj']
        return val, sol
def Gmats(W, sig, tail, x_fixed, free):
    """free: list of free link indices (sorted); x_fixed: dict link -> quaternion.  Returns (G_N, G_D) on kron features."""
    Wt = W
    for a in sorted(x_fixed, reverse=True):
        p = phis_q(x_fixed[a])[0]; Wt = np.tensordot(Wt, p, axes=([a], [0]))
    X = Wt.reshape(-1, Wt.shape[-1]); n = X.shape[0]
    c0 = X[:, 0]; Xs = X[:, 1:] * np.sqrt(-sig[1:])
    GN = Xs @ Xs.conj().T + tail * np.eye(n) / n; GD = np.outer(c0, c0.conj())
    return GN, GD
