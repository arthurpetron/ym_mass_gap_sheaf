"""Single-link SU(2) / U(1) operator algebra in the Peter-Weyl basis, for pinned-half transfer operators.
SU(2) basis: orthonormal e_{s,a,b} = sqrt(s+1) D^{s/2}_{m,m'}(W), s = doubled spin 0..S, a,b = 0..s (m = a - s/2).
Operators (all real matrices):
  X      : multiplication by chi_1(W) = tr W (closed-form j x 1/2 Clebsch-Gordan)
  fmat   : multiplication by f(W) = sum_t (t+1) w^{t(t+2)} chi_t(W) (Chebyshev recursion on a larger truncation,
           exact matrix elements up to the t-cutoff; tail < w^{(T+1)(T+3)} (T+2)^2 per entry)
  cas    : link Casimir s(s+2)  (heat kernel = w^{cas})
  Grow/Gcol : anti-hermitian generators of W -> g W (row index) and W -> W g^{-1} (column index); a Sigma-vertex
           gauge rotation acts by Grow on the outgoing link and Gcol on the incoming link.
U(1): basis e^{i n phi}, |n| <= N; K = q^{n^2}; f_U = Toeplitz q^{(n-n')^2}; vertex charge = n_out - n_in."""
import numpy as np
import scipy.sparse as sp

W779 = 779 / 1000

def basis(S):
    idx = [(s, a, b) for s in range(S + 1) for a in range(s + 1) for b in range(s + 1)]
    pos = {t: i for i, t in enumerate(idx)}
    return idx, pos

def Xmat(S):
    idx, pos = basis(S)
    n = len(idx); R = []; C = []; V = []
    for i, (s, a, b) in enumerate(idx):
        if s + 1 > S: continue
        j = s / 2; m = a - j; mp = b - j
        for eps in (+1, -1):
            # up: (j+1/2, m+eps/2, m'+eps/2), coefficient sqrt((j+eps m+1)(j+eps m'+1)/((2j+1)(2j+2)))
            M = m + eps / 2; Mp = mp + eps / 2
            c = np.sqrt((j + eps * m + 1) * (j + eps * mp + 1) / ((2 * j + 1) * (2 * j + 2)))
            k = pos[(s + 1, int(round(M + (s + 1) / 2)), int(round(Mp + (s + 1) / 2)))]
            R += [k, i]; C += [i, k]; V += [c, c]
    return sp.csr_matrix((V, (R, C)), shape=(n, n))

def chis(S, T):
    """list of matrices chi_t (t=0..T) restricted to s<=S, exact (built at S+T)."""
    SB = S + T
    X = Xmat(SB); n = X.shape[0]
    _, posB = basis(SB); idxS, _ = basis(S)
    sel = np.array([posB[t] for t in idxS])
    out = []; c0 = sp.identity(n, format='csr'); c1 = X.copy()
    out.append(c0[sel][:, sel]); out.append(c1[sel][:, sel])
    for t in range(2, T + 1):
        c0, c1 = c1, (X @ c1 - c0).tocsr()
        out.append(c1[sel][:, sel])
    return out

def fcoef(t, w=W779):
    return (t + 1) * w ** (t * (t + 2))

def fmat(S, w=W779, T=12, shift=None, dense=True):
    """multiplication by f(W) (shift=None) or f(-W) (shift='pi')."""
    ch = chis(S, T)
    F = sum(fcoef(t, w) * ((-1) ** t if shift == 'pi' else 1) * ch[t] for t in range(T + 1))
    return F.toarray() if dense else F.tocsr()

def cas(S):
    idx, _ = basis(S)
    return np.array([s * (s + 2) for (s, a, b) in idx], float)

def spin_gens(s):
    j = s / 2; ms = [a - j for a in range(s + 1)]
    Jp = np.zeros((s + 1, s + 1))
    for a in range(s):
        m = ms[a]; Jp[a + 1, a] = np.sqrt(j * (j + 1) - m * (m + 1))
    Jx = (Jp + Jp.T) / 2; Jy = (Jp - Jp.T) / 2j; Jz = np.diag(ms)
    return [Jx, Jy, Jz]

def gens(S):
    """Grow[a], Gcol[a]: generators (anti-hermitian) on the full single-link space (complex)."""
    idx, pos = basis(S); n = len(idx)
    Gr = [sp.lil_matrix((n, n), dtype=complex) for _ in range(3)]; Gc = [sp.lil_matrix((n, n), dtype=complex) for _ in range(3)]
    for s in range(S + 1):
        J = spin_gens(s)
        for a in range(3):
            A_row = 1j * J[a].T; A_col = -1j * J[a]
            for b in range(s + 1):  # column fixed: act on row index
                for a1 in range(s + 1):
                    for a2 in range(s + 1):
                        Gr[a][pos[(s, a1, b)], pos[(s, a2, b)]] += A_row[a1, a2]
            for a0 in range(s + 1):
                for b1 in range(s + 1):
                    for b2 in range(s + 1):
                        Gc[a][pos[(s, a0, b1)], pos[(s, a0, b2)]] += A_col[b1, b2]
    return [g.tocsr() for g in Gr], [g.tocsr() for g in Gc]

def casimir_of(G):
    C = -sum(g @ g for g in G)
    C = sp.csr_matrix(C)
    assert (abs(C.imag).max() if C.nnz else 0) < 1e-10
    return sp.csr_matrix(C.real)

# ---------- U(1) ----------
def u1_ops(N, q):
    ns = np.arange(-N, N + 1)
    K = q ** (ns ** 2).astype(float)
    F = q ** ((ns[:, None] - ns[None, :]) ** 2).astype(float)
    return ns, K, F

# ---------- multiplication by matrix elements D^{t/2}_{ab}(W) ----------
import functools as _ft
sys_path_hack = None

@_ft.lru_cache(maxsize=None)
def Ymat(S, t, a, b):
    """compression to s<=S of multiplication by D^{t/2}_{ab}(W) (a,b = 0..t, m = a - t/2), sparse real.
    Exact (CG product rule); adjoint = transpose (multiplication by conj D)."""
    import sys as _s, os as _o
    _s.path.insert(0, _o.path.join(_o.path.dirname(__file__), '..', 'w1cert'))
    from su2 import cg
    idx, pos = basis(S); n = len(idx)
    R = []; C = []; V = []
    ma = 2 * a - t; mb = 2 * b - t   # doubled
    for i, (s, x, y) in enumerate(idx):
        m = 2 * x - s; mp = 2 * y - s
        for S2 in range(abs(s - t), min(s + t, S) + 1, 2):
            M = ma + m; Mp = mb + mp
            if abs(M) > S2 or abs(Mp) > S2: continue
            c = cg(t, ma, s, m, S2, M) * cg(t, mb, s, mp, S2, Mp)
            if c == 0: continue
            k = pos[(S2, (M + S2) // 2, (Mp + S2) // 2)]
            R.append(k); C.append(i); V.append(np.sqrt((s + 1) / (S2 + 1)) * c)
    return sp.csr_matrix((V, (R, C)), shape=(n, n))
