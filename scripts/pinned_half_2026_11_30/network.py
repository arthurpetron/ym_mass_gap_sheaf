"""Matrix-free transfer operators for small SU(2) 'W-networks' (gauge-fixed pinned halves / small boxes).
State = tensor over links (each link in the Peter-Weyl basis of rotor.py, s <= S).
S_op = K^{1/2} M K^{1/2};  K = prod_links w^{kin_k cas} * prod_vertices w^{4 Cas_v};  M = product of potentials.
Vertices: list of slots (link, 'row'|'col'); a vertex with 1 slot = w^{cas} on that link.
Potentials: single-link dense matrices, or 'loop' potentials given as a callable acting on the state."""
import numpy as np, scipy.sparse as sp, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from rotor import *

def slot_gen(s, kind):
    J = spin_gens(s)
    return [1j * J[a].T if kind == 'row' else -1j * J[a] for a in range(3)]

def pair_vertex(S, slots, w=W779, power=1.0):
    """sparse (d^2 x d^2) operator w^{power*4 Cas} for a vertex coupling slot1 of link A and slot2 of link B."""
    idx, pos = basis(S); d = len(idx)
    (k1, t1), (k2, t2) = slots
    R = []; C = []; V = []
    for s1 in range(S + 1):
        G1 = slot_gen(s1, t1)
        for s2 in range(S + 1):
            G2 = slot_gen(s2, t2)
            n1, n2 = s1 + 1, s2 + 1
            Gt = [np.kron(G1[a], np.eye(n2)) + np.kron(np.eye(n1), G2[a]) for a in range(3)]
            Cas = -sum(g @ g for g in Gt).real
            ev, U = np.linalg.eigh(Cas)
            B = (U * w ** (power * 4 * np.clip(ev, 0, None))) @ U.T
            B[np.abs(B) < 1e-15] = 0
            nz = np.nonzero(B)
            for o1 in range(n1):      # the other index of link 1
                for o2 in range(n2):
                    def g(s, kind, active, other):
                        return pos[(s, active, other)] if kind == 'row' else pos[(s, other, active)]
                    for (p, q) in zip(*nz):
                        i1, i2 = divmod(p, n2); j1, j2 = divmod(q, n2)
                        R.append(g(s1, t1, i1, o1) * d + g(s2, t2, i2, o2))
                        C.append(g(s1, t1, j1, o1) * d + g(s2, t2, j2, o2))
                        V.append(B[p, q])
    return sp.csr_matrix((V, (R, C)), shape=(d * d, d * d))

def apply1(A, x, k):
    """apply dense/sparse d x d matrix A on axis k of tensor x."""
    y = np.moveaxis(x, k, 0); sh = y.shape
    y = A @ y.reshape(sh[0], -1)
    return np.moveaxis(np.asarray(y).reshape(sh), 0, k)

def apply2(A, x, k1, k2):
    y = np.moveaxis(x, (k1, k2), (0, 1)); sh = y.shape
    y = A @ y.reshape(sh[0] * sh[1], -1)
    return np.moveaxis(np.asarray(y).reshape(sh), (0, 1), (k1, k2))

class Net:
    def __init__(self, S, L, w=W779):
        self.S, self.L, self.w = S, L, w
        self.idx, self.pos = basis(S); self.d = len(self.idx)
        self.c = cas(S)
        self.diagK = np.zeros((self.d,) * L)  # exponent of w
        self.pairs = []  # (sparse op for K^{1/2}, k1, k2)
        self.pots = []   # (dense d x d, k) or callable
        Gr, Gc = gens(S)
        self.Gr, self.Gc = Gr, Gc
    def add_link_kin(self, k, mult=1.0):
        sh = [1] * self.L; sh[k] = self.d
        self.diagK = self.diagK + mult * self.c.reshape(sh)
    def add_vertex(self, slots):
        if len(slots) == 1:
            self.add_link_kin(slots[0][0])
        else:
            (k1, _), (k2, _) = slots
            assert k1 < k2
            self.pairs.append((pair_vertex(self.S, slots, self.w, power=0.5), k1, k2))
    def add_pot(self, F, k=None):
        self.pots.append((F, k))
    def Khalf(self, x):
        x = x * self.w ** (self.diagK / 2)
        for (A, k1, k2) in self.pairs:
            x = apply2(A, x, k1, k2)
        return x
    def M(self, x):
        for (F, k) in self.pots:
            x = apply1(F, x, k) if k is not None else F(x)
        return x
    def Sop(self, v):
        x = v.reshape((self.d,) * self.L)
        return self.Khalf(self.M(self.Khalf(x))).ravel()
    def total_gen(self, x, a):
        y = np.zeros(x.shape, complex)
        for k in range(self.L):
            y = y + apply1(self.Gr[a] + self.Gc[a], x, k)
        return y
    def cas_total(self, v):
        x = v.reshape((self.d,) * self.L).astype(complex); y = 0
        for a in range(3):
            y = y - self.total_gen(self.total_gen(x, a), a)
        return y.real.ravel()

def top_eigs(net, k=10, penalty=0.0, tol=1e-10):
    from scipy.sparse.linalg import LinearOperator, eigsh
    n = net.d ** net.L
    if penalty:
        mv = lambda v: net.Sop(v) - penalty * net.cas_total(v)
    else:
        mv = net.Sop
    op = LinearOperator((n, n), matvec=mv, dtype=float)
    ev, V = eigsh(op, k=k, which='LA', tol=tol)
    o = np.argsort(-ev); ev, V = ev[o], V[:, o]
    Jl = np.array([V[:, i] @ net.cas_total(V[:, i]) for i in range(k)])
    if penalty:
        ev = np.array([V[:, i] @ net.Sop(V[:, i]) for i in range(k)])
    return ev, Jl, V

def loop_pot(S, links, w=W779, T=None, dagger=None, zeta_theta=None):
    """returns callable x -> (compressed multiplication by f(W_{l1} W_{l2} ... W_{lr})) x, exact compression.
    dagger[i] True means the i-th factor is W^{-1}.  zeta_theta (only for r=1): f(zeta W^{-1}) with zeta = exp(i theta sigma3)."""
    r = len(links); dagger = dagger or [False] * r
    T = T if T is not None else min(2 * S, 12)
    Yc = {}
    def Y(t, a, b, dag):
        key = (t, a, b, dag)
        if key not in Yc:
            # W^{-1}: D_ab(W^{-1}) = conj D_ba(W)  -> transpose of Y_ba
            Yc[key] = (Ymat(S, t, b, a).T.tocsr() if dag else Ymat(S, t, a, b))
        return Yc[key]
    def op(x):
        y = np.zeros(x.shape, complex if (zeta_theta is not None or x.dtype == complex) else float)
        for t in range(T + 1):
            ct = fcoef(t, w)
            if ct < 1e-16: break
            if zeta_theta is not None:
                # chi_t(zeta W^{-1}) = sum_a D_aa(zeta) conj D_aa(W)
                for a in range(t + 1):
                    ph = np.exp(1j * zeta_theta * (2 * a - t))
                    y = y + ct * ph * apply1(Y(t, a, a, True), x, links[0])
                continue
            for ids in np.ndindex(*([t + 1] * r)):
                z = x
                for i in range(r):
                    a, b = ids[i], ids[(i + 1) % r]
                    z = apply1(Y(t, a, b, dagger[i]), z, links[i])
                y = y + ct * z
        return y
    return op

def loop4_pot_fast(S, w=W779, T=None):
    """f(W0 W1 W2 W3) on a 4-link state, contracted pairwise: chi_t = sum_{a,c} A01_{ac} (x) A23_{ca},
    A01_{ac} = sum_b Y_ab (x) Y_bc (sparse d^2 x d^2).  Same exact compression as loop_pot(S, [0,1,2,3])."""
    T = T if T is not None else min(2 * S, 12)
    terms = []
    for t in range(T + 1):
        ct = fcoef(t, w)
        if ct < 1e-16: break
        for a in range(t + 1):
            for c in range(t + 1):
                A01 = sum(sp.kron(Ymat(S, t, a, b), Ymat(S, t, b, c), format='csr') for b in range(t + 1))
                A23 = sum(sp.kron(Ymat(S, t, c, b), Ymat(S, t, b, a), format='csr') for b in range(t + 1))
                A01.eliminate_zeros(); A23.eliminate_zeros()
                if A01.nnz and A23.nnz:
                    terms.append((ct, A01, A23))
    d = len(basis(S)[0])
    def op(x):
        X = x.reshape(d * d, d * d)
        y = np.zeros_like(X, dtype=np.result_type(X.dtype, float))
        for ct, A01, A23 in terms:
            y += ct * (A01 @ (A23 @ X.T).T)
        return y.reshape(x.shape)
    return op
