"""U(1) (matched: q = w^3, Villain beta_V = 0.667) and Z2 analogues of strips_2p1.py.
Charge basis n_k in [-N,N] per gauge-fixed link W_k; Sigma-vertex charge = n_out - n_in; vertex kernel q^{Q^2};
link kernel q^{n^2}; plaquette f_U = Toeplitz q^{(n-n')^2}.  (U(1): the residual stabilizer acts trivially, so the
'singlet' sector is everything.)"""
import numpy as np, sys, itertools
from scipy.sparse.linalg import LinearOperator, eigsh
q = (779 / 1000) ** 3

def run(L, N, glued=False):
    ns = np.arange(-N, N + 1); d = len(ns)
    F = q ** ((ns[:, None] - ns[None, :]) ** 2).astype(float)
    grids = np.meshgrid(*([ns] * L), indexing='ij')
    E = sum(g ** 2 for g in grids).astype(float)        # own link kernels
    if not glued:
        E = E + grids[0] ** 2 + grids[-1] ** 2           # end vertices
        for k in range(1, L):
            E = E + (grids[k] - grids[k - 1]) ** 2        # internal Sigma vertices (out - in)
    else:
        assert L == 2
        E = E + 2 * grids[0] ** 2 + 2 * grids[1] ** 2 + (grids[0] + grids[1]) ** 2
    Kh = q ** (E / 2)
    def mv(v):
        x = v.reshape((d,) * L) * Kh
        for k in range(L):
            x = np.moveaxis(np.tensordot(F, x, axes=([1], [k])), 0, k)
        return (x * Kh).ravel()
    op = LinearOperator((d ** L, d ** L), matvec=mv, dtype=float)
    ev = np.sort(eigsh(op, k=4, which='LA', tol=1e-12)[0])[::-1]
    return -np.log(ev[1] / ev[0])

def z2(L, glued=False):
    # Z2: W_k = +-1, chars 0/1; link kernel q^{n}, vertex q^{(n_out+n_in) mod 2}, plaquette 1 + q W (Fourier: [[1,q],[q,1]])
    F = np.array([[1, q], [q, 1.0]])
    states = list(itertools.product([0, 1], repeat=L))
    def Eof(st):
        e = sum(st)
        if not glued:
            e += st[0] + st[-1] + sum((st[k] + st[k - 1]) % 2 for k in range(1, L))
        else:
            e += 2 * st[0] + 2 * st[1] + (st[0] + st[1]) % 2
        return e
    Kh = np.array([q ** (Eof(s) / 2) for s in states])
    FF = F
    for _ in range(L - 1): FF = np.kron(FF, F)
    ev = np.sort(np.linalg.eigvalsh(Kh[:, None] * FF * Kh[None, :]))[::-1]
    return -np.log(ev[1] / ev[0])

if __name__ == '__main__':
    print('U(1) pinned n=1 strips: L, m(N=3), m(N=4)')
    for L in range(1, 7):
        print(' ', L, f'{run(L, 3):.5f}', f'{run(L, 4):.5f}' if L <= 5 else '', flush=True)
    print('U(1) glued 2x1 box m =', f'{run(2, 5, glued=True):.5f}', ' 1x1 box m = (half_square) 3.07087')
    print('Z2 pinned n=1 strips: ', [f'{z2(L):.5f}' for L in range(1, 9)])
    print('Z2 glued 2x1 m =', f'{z2(2, glued=True):.5f}', ' Z2 1x1 box 3.27293')
