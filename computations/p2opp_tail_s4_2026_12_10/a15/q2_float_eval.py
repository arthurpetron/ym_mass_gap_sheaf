"""A15 float pointwise evaluation (NOT rigorous) of the certificate expression E on a dense grid of each cell; reports min E and where."""
import numpy as np, sys
w0 = 0.779
def kser(x, S):
    U0 = np.ones_like(x); U1 = 2 * x; K = U0 + 2 * w0 ** 3 * U1; D0 = np.zeros_like(x); D1 = 2 * np.ones_like(x); Kx = 2 * w0 ** 3 * D1
    for s in range(2, S + 1):
        U2 = 2 * x * U1 - U0; D2 = 2 * U1 + 2 * x * D1 - D0; c = (s + 1) * w0 ** (s * (s + 2)); K = K + c * U2; Kx = Kx + c * D2; U0, U1, D0, D1 = U1, U2, D1, D2
    return K, Kx
KT = 4.99448; G0 = 9.9929
def evalE(x, NA, NE, lam, m=9):
    nn = (NA + 1) * (NE + 1); ha = np.pi / 2 / NA; he = np.pi / NE
    A = x[:nn].reshape(NA + 1, NE + 1); C = x[nn:2 * nn].reshape(NA + 1, NE + 1); B = x[2 * nn:3 * nn].reshape(NA + 1, NE + 1)
    t = (np.arange(m) + 0.5) / m
    U, V = np.meshgrid(t, t, indexing='ij'); res = np.full((NA, NE), np.inf); arg = {}
    for i in range(NA):
        for j in range(NE):
            al = (i + U) * ha; et = (j + V) * he; sa = np.sin(al); ca = np.cos(al)
            def bil(F):
                v = F[i, j] * (1 - U) * (1 - V) + F[i + 1, j] * U * (1 - V) + F[i, j + 1] * (1 - U) * V + F[i + 1, j + 1] * U * V
                du = ((F[i + 1, j] - F[i, j]) * (1 - V) + (F[i + 1, j + 1] - F[i, j + 1]) * V) / ha
                dv = ((F[i, j + 1] - F[i, j]) * (1 - U) + (F[i + 1, j + 1] - F[i + 1, j]) * U) / he
                return v, du, dv
            Av, dA, _ = bil(A); Cv, _, dC = bil(C); bv, bal, bet = bil(B)
            div = ca / sa * Av + dA + dC / sa; va = Av + bal; ve = Cv + bet / sa; vn = np.hypot(va, ve)
            inner = vn <= 2 * bv * G0
            phi = np.where(inner, -vn ** 2 / np.maximum(4 * bv, 1e-300), -G0 * vn + bv * G0 ** 2)
            b0 = sa * np.cos(et); b1 = sa * np.sin(et); K, Kx = kser(b0, 4); f = (Kx / K) ** 2 * b1 * b1; wgt = K * ca
            E = div + phi - 2 * KT * bv + (lam - f) * wgt
            res[i, j] = E.min()
    return res
if __name__ == '__main__':
    z = np.load(sys.argv[1]); lam = float(sys.argv[2]) ** 2
    r = evalE(z['x'], int(z['NA']), int(z['NE']), lam, int(sys.argv[3]) if len(sys.argv) > 3 else 9)
    i, j = np.unravel_index(r.argmin(), r.shape)
    print('min E', r.min(), 'at cell', (i, j), 'n cells with min<0:', int((r < 0).sum()), 'of', r.size)
    np.set_printoptions(precision=2, linewidth=200, suppress=True); print(r)
