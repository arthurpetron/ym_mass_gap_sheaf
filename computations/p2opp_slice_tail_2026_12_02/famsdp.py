"""Family SDP: links are 'free' (all of SU(2), moment basis = compressions Y_{t,a,b}, t<=4), 'circ' (on the off-diagonal slice
with free phase phi: phi(q(phi)) = A psi(phi), psi = (e^{i j phi})_{j=-2..2}, moment basis = Toeplitz E_d), or fixed (contracted).
One SDP certifies the WHOLE family (no grid in the free/circle variables).  Block structure from the diagonal U(1) that fixes slice
points (needs >=1 slice link: true whenever the family has a fixed or circle link on the slice).  NUMERIC solve; see verify()."""
import numpy as np, scipy.sparse as sp, sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from elimk import single_Y, Q1
import scs
INDIRECT = os.environ.get('SCS_INDIRECT', '1') == '1'
def slice_q(ph): return np.array([0., 0., np.cos(ph), np.sin(ph)])
def circ_A():
    ph = 2 * np.pi * np.arange(16) / 16; P = phis_q(np.array([slice_q(p) for p in ph]))      # (16,14)
    Psi = np.exp(1j * np.outer(ph, np.arange(-2, 3)))                                       # (16,5)
    A = np.linalg.lstsq(Psi, P, rcond=None)[0].T                                            # P^T = A Psi^T
    assert np.abs(Psi @ A.T - P).max() < 1e-13; return A
def circ_basis():
    Es = []; conj = []
    for dd in range(-4, 5):
        E = np.zeros((5, 5)); 
        for j in range(5):
            k = j - dd
            if 0 <= k < 5: E[j, k] = 1
        Es.append(sp.csr_matrix(E))
    for i in range(9): conj.append((8 - i, 1))
    return Es, np.zeros(9, int), conj
class Fam:
    def __init__(self, slots):
        """slots: list over the non-fixed links in order, each 'free' or 'circ'."""
        Yf, dlf, cjf = single_Y(); Ec, dlc, cjc = circ_basis()
        self.slots = slots; per = {'free': (Yf, dlf, cjf, Q1), 'circ': (Ec, dlc, cjc, np.zeros(5, int))}
        dims = [14 if s == 'free' else 5 for s in slots]; self.n = int(np.prod(dims))
        Qf = np.zeros(1, int)
        for s in slots: Qf = (Qf[:, None] + per[s][3][None, :]).ravel()
        self.blocks = [np.flatnonzero(Qf == q) for q in sorted(set(Qf))]
        pos = np.empty(self.n, int); bid = np.empty(self.n, int)
        for b, I in enumerate(self.blocks): pos[I] = np.arange(len(I)); bid[I] = b
        nbs = np.array([len(I) for I in self.blocks])
        sizes = [len(per[s][0]) for s in slots]
        M = np.array(np.meshgrid(*[np.arange(z) for z in sizes], indexing='ij')).reshape(len(slots), -1).T
        shift = sum(per[s][1][M[:, i]] for i, s in enumerate(slots)); M = M[shift == 0]
        cj = [np.array([c[0] for c in per[s][2]]) for s in slots]; sg = [np.array([c[1] for c in per[s][2]]) for s in slots]
        Mc = np.stack([cj[i][M[:, i]] for i in range(len(slots))], 1)
        kM = np.ravel_multi_index(M.T, sizes); kC = np.ravel_multi_index(Mc.T, sizes)
        keep = kM <= kC; M = M[keep]; selfc = (kM == kC)[keep]; sgn = np.prod(np.stack([sg[i][M[:, i]] for i in range(len(slots))], 1), 1)
        offs = np.cumsum([0] + [(2 * b) * (2 * b + 1) // 2 for b in nbs]); self.L = int(offs[-1]); self.offs = offs
        R = []; C = []; V = []; self.colinfo = []; trace = []; ci = 0
        self.colmats = []
        for Mi, sc, s_ in zip(M, selfc, sgn):
            X = per[slots[0]][0][Mi[0]]
            for i in range(1, len(slots)): X = sp.kron(X, per[slots[i]][0][Mi[i]], format='csr')
            X = X.tocoo()
            mats = ([X] if s_ == 1 else [sp.coo_matrix(1j * X)]) if sc else [sp.coo_matrix(X + X.T), sp.coo_matrix(1j * (X - X.T))]
            for Z in mats:
                Z.sum_duplicates(); i, j, z = Z.row, Z.col, Z.data; nz = np.abs(z) > 1e-15; i, j, z = i[nz], j[nz], z[nz]
                if len(z) == 0: continue
                assert np.all(bid[i] == bid[j])
                self.colmats.append((i.astype(np.int32), j.astype(np.int32), z)); trace.append(np.real(z[i == j].sum()))
                b = bid[i]; nb = nbs[b]; pi, pj = pos[i], pos[j]
                rr = np.concatenate([pi, pi + nb, pi, pi + nb]); cc = np.concatenate([pj, pj + nb, pj + nb, pj])
                vv = np.concatenate([z.real, z.real, -z.imag, z.imag]); bb = np.tile(b, 4); NB = 2 * np.tile(nb, 4)
                mk = (rr >= cc) & (vv != 0); rr, cc, vv, bb, NB = rr[mk], cc[mk], vv[mk], bb[mk], NB[mk]
                vv = np.where(rr == cc, vv, vv * np.sqrt(2)); li = offs[bb] + cc * NB - cc * (cc - 1) // 2 + (rr - cc)
                R.append(li); C.append(np.full(len(li), ci, np.int32)); V.append(-vv); ci += 1
        self.m = ci; self.trace = np.array(trace)
        self.Apsd = sp.csc_matrix((np.concatenate(V), (np.concatenate(R), np.concatenate(C))), shape=(self.L, self.m)); self.Apsd.sum_duplicates()
        self.cones = [2 * int(b) for b in nbs]; self.pos = pos; self.bid = bid
    def lin(self, G):
        return np.array([np.real(np.sum(G[j, i] * z)) for i, j, z in self.colmats])
    def solve(self, c, eqrow, eqval, eps=1e-9, iters=100000):
        A = sp.vstack([sp.csr_matrix(eqrow[None, :]), self.Apsd]).tocsc(); b = np.zeros(A.shape[0]); b[0] = eqval
        sol = scs.SCS(dict(A=A, b=b, c=c), dict(z=1, s=self.cones), eps_abs=eps, eps_rel=eps, verbose=False, max_iters=iters, **({'linear_solver': scs.LinearSolver.CPU_INDIRECT} if INDIRECT else {})).solve()
        return sol
    def unsvec_blocks(self, y):
        """SCS dual PSD variable (svec, column-major lower, offdiag*sqrt2) -> list of complex Hermitian blocks."""
        out = []
        for b, I in enumerate(self.blocks):
            nb = len(I); N = 2 * nb; v = y[self.offs[b]:self.offs[b + 1]]
            Mr = np.zeros((N, N)); li = 0
            for c_ in range(N):
                ln = N - c_; Mr[c_:, c_] = v[li:li + ln]; li += ln
            Mr = Mr / np.sqrt(2); Mr[np.diag_indices(N)] *= np.sqrt(2); Mr = Mr + np.tril(Mr, -1).T
            out.append((Mr[:nb, :nb] + Mr[nb:, nb:]) + 1j * (Mr[nb:, :nb] - Mr[:nb, nb:]))   # = 2 S_c, the pairing-consistent complex dual
        return out
def family_G(W, sig, tail, fixed, circ, free):
    """fixed: dict link->quaternion; circ: list of links on slice circle; free: list of free links.  Order of features = increasing link
    index over circ+free.  Returns G_N, G_D (n x n) with n = prod dims."""
    A = circ_A(); Wt = W
    for a in sorted(fixed, reverse=True): Wt = np.tensordot(Wt, phis_q(fixed[a])[0], axes=([a], [0]))
    rest = [a for a in range(4) if a not in fixed]     # remaining axes in order, then mode axis
    for ax, a in enumerate(rest):
        if a in circ: Wt = np.moveaxis(np.tensordot(Wt, A, axes=([ax], [0])), -1, ax)
    X = Wt.reshape(-1, Wt.shape[-1]); n = X.shape[0]
    c0 = X[:, 0]; Xs = X[:, 1:] * np.sqrt(-sig[1:])
    return Xs @ Xs.conj().T + tail * np.eye(n) / n, np.outer(c0, c0.conj())   # NB: |feature|^2 = n only for free links; see norm()
def feat_norm2(slots): return float(np.prod([14 if s == 'free' else 5 for s in slots]))
def span_project(F, R_blocks):
    """orthogonal projection (trace inner product) of block-diag Hermitian R onto span of F.colmats; returns coeffs and residual blocks."""
    m = F.m; Gm = np.zeros((m, m)); rhs = np.zeros(m)
    # dense column vectors in a compact index space (block entries)
    keyf = lambda i, j: i.astype(np.int64) * F.n + j
    allk = np.unique(np.concatenate([keyf(i, j) for i, j, z in F.colmats])); pos = {}
    idx = np.searchsorted
    Vre = sp.lil_matrix((len(allk), m)); cols = []
    rows = []; colsI = []; vals = []
    for c, (i, j, z) in enumerate(F.colmats):
        r = np.searchsorted(allk, keyf(i, j)); rows.append(r); colsI.append(np.full(len(r), c)); vals.append(z)
    Vc = sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(colsI))), shape=(len(allk), m))
    # R entries at allk
    ii = (allk // F.n).astype(int); jj = (allk % F.n).astype(int)
    Rfull_entries = np.array([R_blocks[F.bid[a]][F.pos[a], F.pos[b]] if F.bid[a] == F.bid[b] else 0 for a, b in zip(ii, jj)])
    from scipy.sparse.linalg import spsolve
    Gm = (Vc.conj().T @ Vc).real.tocsc(); rhs = np.real(Vc.conj().T @ Rfull_entries)
    coef = spsolve(Gm, rhs)
    proj_entries = Vc @ coef
    return coef, ii, jj, proj_entries
def verify(F, Gc_full, sol, n):
    """Build L in the relation space from the SCS dual, C = Gc + L, return lambda_min(C) per block and residual bounds."""
    y = sol['y']; y0 = y[0]; S = F.unsvec_blocks(y[1:])
    Gb = [Gc_full[np.ix_(I, I)] for I in F.blocks]
    offb = 0.0
    R = [S[b] - Gb[b] - y0 * np.eye(len(I)) / n for b, I in enumerate(F.blocks)]
    coef, ii, jj, pe = span_project(F, R)
    L = [r.copy() for r in R]
    for a, b_, v in zip(ii, jj, pe): L[F.bid[a]][F.pos[a], F.pos[b_]] -= v
    L = [0.5 * (l + l.conj().T) for l in L]
    coef2, ii2, jj2, pe2 = span_project(F, L)          # residual of L against the span (should be ~0)
    resid_F = float(np.sqrt(np.sum(np.abs(pe2) ** 2)))
    lmins = []; errs = []
    for b in range(len(F.blocks)):
        C = Gb[b] + L[b]; C = 0.5 * (C + C.conj().T); ev = np.linalg.eigvalsh(C)
        lmins.append(float(ev[0])); errs.append(float(10 * len(C) * np.finfo(float).eps * np.abs(ev).max()))
    return dict(lmin=min(lmins), lmin_blocks=lmins, eig_err=max(errs), resid_F=resid_F, mu_dual=float(-y0),
                g_lower=float(n * (min(lmins) - max(errs) - resid_F)))
