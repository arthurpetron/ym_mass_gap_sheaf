
import numpy as np
w = 0.779; SM = 30
def kfun(th, lo=0):
    s = np.arange(lo, SM+1)[:,None]; c = (s+1)*w**(s*(s+2))
    return np.sum(c*np.sin((s+1)*th)/np.sin(th), 0)
kap = 5.0062; N = 200000
th = np.linspace(1e-7, np.pi-1e-7, N+1); h = th[1]-th[0]
k = kfun(th); kg = kfun(th, 5); s2 = np.sin(th)**2
R = kg**2/k
def a0(gam):
    M = (gam*k - R)*s2; a = 0.0
    for i in range(N, 0, -1):
        a = a - h*(-(M[i] + min(-kap*th[i]*a, kap*(np.pi-th[i])*a)))
    return a
lo_, hi_ = 0, 0.5
for _ in range(40):
    g = (lo_+hi_)/2
    if a0(g) >= 0: hi_ = g
    else: lo_ = g
print('CS gamma2 bound (C\'\' class, float):', hi_)
G = np.exp(-kap*(np.pi-th)**2/2)
print('E_{G_pi}[rho^2] =', np.sum(R*G*s2)/np.sum(k*G*s2), ' coincident-like E_{k(pi-.)^3}:', np.sum(R*kfun(np.pi-th)**3*s2)/np.sum(k*kfun(np.pi-th)**3*s2))
