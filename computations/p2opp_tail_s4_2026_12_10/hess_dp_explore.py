
"""Exploration (float): (1) Hessian of log k on unit S^3 -> kappa1; (2) relaxed 1-D bound via slope-envelope class + DP/ODE."""
import numpy as np
w = 0.779; tau = -np.log(w); SM = 30
def kfun(th, lo=0):
    th = np.asarray(th, float); s = np.arange(lo, SM+1)[:,None]
    c = (s+1)*w**(s*(s+2))
    U = np.sin((s+1)*th)/np.sin(th)
    return np.sum(c*U, 0)
th = np.linspace(1e-6, np.pi-1e-6, 200001)
k = kfun(th); lk = np.log(k)
d1 = np.gradient(lk, th); d2 = np.gradient(d1, th)
lam_rad = d2; lam_tan = d1/np.tan(th)
m = np.minimum(lam_rad, lam_tan)
print('tau', tau, '1/(2tau)', 1/(2*tau))
print('min Hess eigen of log k:', m[100:-100].min(), 'at theta', th[100:-100][np.argmin(m[100:-100])])
print('max |dlogk|', np.abs(d1).max())
kappa1 = -m[100:-100].min()
for kap in [3*kappa1, 3/(2*tau)]:
    kg = kfun(th, 5); s2 = np.sin(th)**2
    G = np.exp(-kap*(np.pi-th)**2/2)
    def v0(gam, sgn):
        M = (gam*k + sgn*kg)*s2*G
        v = 0.0; h = th[1]-th[0]
        for i in range(len(th)-1, 0, -1):
            # backward: dv/dtheta = kap*pi*v_+ - M  => v(theta-h) = v - h*(kap*pi*max(v,0) - M)
            v = v - h*(kap*np.pi*max(v,0.0) - M[i])
        return v
    lo, hi = 0.0, 1.0
    for sgn in (+1,-1):
        a, b = 0.0, 1.0
        for _ in range(40):
            g = (a+b)/2
            if v0(g, sgn) >= 0: b = g
            else: a = g
        print('kappa', kap, 'sign', sgn, 'gamma* (slope-envelope class) =', b)
    # gaussian family check
    best = 0
    for t0 in np.linspace(0, np.pi, 315):
        Phi = np.exp(-kap*(th-t0)**2/2)
        best = max(best, abs(np.trapezoid(kg*Phi*s2, th)/np.trapezoid(k*Phi*s2, th)))
    print('  Gaussian-in-theta family sup', best)
