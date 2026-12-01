import numpy as np, sys, time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from network import *
S = 2; d = len(basis(S)[0])
x = np.random.default_rng(3).standard_normal((d,) * 4)
t = time.time(); a = loop_pot(S, [0, 1, 2, 3])(x); t1 = time.time() - t
op = loop4_pot_fast(S); t = time.time(); b = op(x); t2 = time.time() - t
print('S=2 fast vs ref', np.abs(a - b).max(), np.abs(a).max(), 'times', t1, t2)
S = 3; d = len(basis(S)[0]); t = time.time(); op = loop4_pot_fast(S); print('build S=3', time.time() - t)
x = np.random.default_rng(3).standard_normal((d,) * 4); t = time.time(); y = op(x); print('apply S=3', time.time() - t)
