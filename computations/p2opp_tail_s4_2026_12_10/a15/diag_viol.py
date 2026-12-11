
import numpy as np, sys
sys.argv=['x','12','24','0.002','/tmp/none.npz','0']
src=open('q2_dual_lp.py').read().split('t0 = time.time()')[0]
exec(src)
z=np.load('/tmp/a15_t12.npz'); x=z['x']; lam=float(z['lam'])
Av = np.zeros(NSm); Cv = np.zeros(NSm); bv = np.zeros(NSm); dA = np.zeros(NSm); dC = np.zeros(NSm); bal = np.zeros(NSm); bet = np.zeros(NSm)
for (cu, cv) in corn:
    val, du, dv = basis(cu, cv); node = idx(I + cu, J + cv)
    Av += val * x[node]; dA += du * x[node]; Cv += val * x[nn + node]; dC += dv * x[nn + node]
    bv += val * x[2 * nn + node]; bal += du * x[2 * nn + node]; bet += dv * x[2 * nn + node]
div = ca / sa * Av + dA + dC / sa; va = Av + bal; ve = Cv + bet / sa; vn = np.hypot(va, ve)
inner = vn <= 2 * bv * G0
phi = np.where(inner, -vn ** 2 / np.maximum(4 * bv, 1e-300), -G0 * vn + bv * G0 ** 2)
E = div + phi - 2 * KT * bv + (lam - f) * wgt
bad = np.where(E < eps-1e-7)[0]
print(len(bad))
from collections import Counter
print('i',Counter(I[bad]).most_common(13)); print('u',Counter(U[bad])); print('v',Counter(V[bad]))
k=bad[np.argsort(E[bad])[:8]]
for t in k: print(I[t],J[t],U[t],V[t],E[t], 'b',bv[t],'vn',vn[t],'div',div[t],'w',wgt[t],'f',f[t])
