"""Time-dependent pinning for the 2+1D half-square (Sigma = one link, tree): in temporal gauge any interface
trajectory zeta(t) is gauge-equivalent to zeta = 1 plus a deterministic Sigma-vertex rotation R_t per step
(Lemma P3).  Periodic protocol R_t = R_alpha = exp(i alpha sigma3) at vertex x (zeta rotating at constant speed):
one-period operator R_alpha T, rate m(alpha) = -log(|lambda_1| / lambda_0) (Perron root lambda_0 > 0).
nu-cost of the protocol per step: -log(f(alpha)/f(0)) (Sigma-link kinetic weight).
Also: the 'kick' protocol (static zeta, one rotation at each end) shows the static full-space gap is reachable."""
import numpy as np, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from rotor import *
from scipy.linalg import expm, eigvals, sqrtm

S = 10
idx, pos = basis(S)
F = fmat(S); c = cas(S)
evF, UF = np.linalg.eigh(F); Fh = (UF * np.sqrt(evF)) @ UF.T
T = Fh @ np.diag(W779 ** (3 * c)) @ Fh
Gr, Gc = gens(S)
Gz = Gr[2].toarray()
q = W779 ** 3
ns = np.arange(-12, 13)
Fu = q ** ((ns[:, None] - ns[None, :]) ** 2).astype(float)
eu, Uu = np.linalg.eigh(Fu); Fuh = (Uu * np.sqrt(eu)) @ Uu.T
Tu = Fuh @ np.diag(q ** (3 * ns ** 2.0)) @ Fuh

def fval(theta, w=W779, T_=30):
    return sum((t + 1) * w ** (t * (t + 2)) * np.sin((t + 1) * theta) / np.sin(theta) if theta else (t + 1) ** 2 * w ** (t * (t + 2)) for t in range(T_))
def fu(phi): return sum(q ** (n * n) * np.cos(n * phi) for n in range(-30, 31))

print('alpha   SU2: m(alpha)  |lam1|/lam0   U1: m(alpha)   nu-cost/step SU2  U1')
for alpha in np.linspace(0, np.pi, 13):
    R = expm(2 * alpha * Gz)                     # left rotation of W by exp(i alpha sigma3)
    ev = eigvals(R @ T); a = np.sort(np.abs(ev))[::-1]
    Ru = np.diag(np.exp(1j * alpha * ns))
    evu = np.sort(np.abs(eigvals(Ru @ Tu)))[::-1]
    print(f'{alpha:6.3f}  {-np.log(a[1]/a[0]):9.5f}  {a[1]/a[0]:10.6f}   {-np.log(evu[1]/evu[0]):9.5f}     '
          f'{-np.log(fval(alpha)/fval(0)):8.4f}  {-np.log(fu(alpha)/fu(0)):8.4f}', flush=True)
