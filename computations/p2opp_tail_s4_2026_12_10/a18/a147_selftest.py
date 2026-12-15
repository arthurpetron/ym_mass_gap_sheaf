"""A147 self-test of the verified-float helpers and of the Fourier build on small synthetic data (sub-second).  Scratch /tmp/ym35/a147/selftest."""
import numpy as np, os, sys, math
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a147_vf import *
rng = np.random.default_rng(1)
for n in (5, 40, 90):
    X = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)); H, _ = herm_sym(X); e = np.linalg.eigvalsh(H); op = max(-e[0], e[-1])
    ub, of = herm_op_ub(H); assert op <= ub <= op * (1 + 1e-6), (op, ub)
    g, gf = gram_op_ub(X); s = np.linalg.svd(X, compute_uv=False)[0]; assert s <= g <= s * (1 + 1e-6), (s, g)
    nb, fr, b1 = nb_ub(X); assert s <= nb and abs(fr - np.linalg.norm(X)) < 1e-12 * fr
    P = H @ H + 1e-3 * np.eye(n); P, _ = herm_sym(P); lm = np.linalg.eigvalsh(P)[0]; r = lam_min_lb(P, 1.0); assert lm - 1e-6 <= r['lb'] <= lm, (lm, r)
    v = rng.normal(size=n) + 0j; y, ey = matvec(X, v); assert np.linalg.norm(y - X @ v) <= ey
    print('n', n, 'op', op, 'ub-op', ub - op, 'gram', g - s, 'lmin', lm, 'lb gap', lm - r['lb'])
# synthetic Fourier data: build() vs direct sum
import a147_M_cert as MC
SD = '/tmp/ym35/a147/selftest'; os.makedirs(SD, exist_ok=True); m = 9
ks = [(0, 0)] + [(0, j) for j in range(2, 7, 2)] + [(i, j) for i in range(1, 7) for j in range(-6, 7) if (i + j) % 2 == 0]
ks = ks[:43]; assert len(ks) == 43
T = {}
for k in ks:
    Y = (rng.normal(size=(m, m)) + 1j * rng.normal(size=(m, m))) * 0.3 ** (abs(k[0]) + abs(k[1]))
    if k == (0, 0): Y = 0.5 * (Y + Y.conj().T) + 1e-17 * rng.normal(size=(m, m))
    T[k] = Y; Y.astype(np.complex128).tofile(f'{SD}/T_{k[0]}_{k[1]}.bin')
t = (2.3, 0.07)
X, dl, ah, fro = MC.build(SD, 'T_', t)
for nm in MC.NAMES:
    ref = np.zeros((m, m), complex)
    for k, Y in T.items():
        for kk, Z in [(k, Y)] + ([((-k[0], -k[1]), Y.conj().T)] if k != (0, 0) else []):
            w = {'A': 1, 'D0': 1j * kk[0], 'D1': 1j * kk[1], 'D00': -kk[0] ** 2, 'D01': -kk[0] * kk[1], 'D11': -kk[1] ** 2}[nm]
            ref += w * np.exp(1j * (kk[0] * t[0] + kk[1] * t[1])) * Z
    ref = 0.5 * (ref + ref.conj().T); d_ = np.linalg.norm(X[nm] - ref)
    assert d_ <= dl[nm] * 1.5 + 1e-15, (nm, d_, dl[nm]); print(nm, 'diff', d_, 'delta', dl[nm])
print('ah', ah, 'e3 test', MC.e3_of({k: fro[k] for k in ks}, 0.13)); print('SELFTEST OK')
