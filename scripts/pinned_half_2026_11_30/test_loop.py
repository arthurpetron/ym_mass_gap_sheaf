import numpy as np, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from network import *
S = 4; d = len(basis(S)[0])
# single-link loop_pot must equal fmat
x = np.random.default_rng(1).standard_normal((d,))
print('loop1 vs fmat', np.abs(loop_pot(S, [0])(x) - fmat(S) @ x).max())
print('zeta=0 vs fmat', np.abs(loop_pot(S, [0], zeta_theta=0.0)(x) - fmat(S) @ x).max())
print('zeta=pi/2 (zeta=i sigma3... -1 at theta=pi) vs f(-W)', np.abs(loop_pot(S, [0], zeta_theta=np.pi)(x) - fmat(S, shift='pi') @ x).max())
# two-link loop f(W1 W0^{-1}) acting on product states e0 (x) v: <e0|..|e0> block = <f(W1 W0^-1)> = f_avg = 1
x2 = np.zeros((d, d)); x2[0, 0] = 1
y = loop_pot(S, [1, 0], dagger=[False, True])(x2)
print('<1|f(W1W0^-1)|1> =', y[0, 0], '(should be integral f = 1)')
# Hermiticity of 4-loop at S=2 via random vectors; <0|f(loop)|0> = 1; <0|chi_1-part ...
S = 2; d = len(basis(S)[0]); op = loop_pot(S, [0, 1, 2, 3])
rng = np.random.default_rng(2); u = rng.standard_normal((d,)*4); v = rng.standard_normal((d,)*4)
print('4-loop herm', np.vdot(u, op(v)) - np.conj(np.vdot(v, op(u))), 'pos', np.vdot(u, op(u)).real > 0)
e = np.zeros((d,)*4); e[0,0,0,0] = 1; print('<0|f(loop)|0>', op(e)[0,0,0,0])
# chi_1(loop) on vacuum gives the normalised tensor network: norm^2 = <chi_1(loop)^2> = 1
op1 = loop_pot(S, [0,1,2,3], w=1e-9)  # f ~ 1 + 2 w^3 chi_1 ...; use T=1 piece directly:
