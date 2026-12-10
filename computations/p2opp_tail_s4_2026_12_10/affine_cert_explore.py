
"""Exploration: affine-in-p sub-solution w(theta,p) = a(theta) + b(theta) p, b>=0 piecewise linear, for the class C'
(g''>=-kappa, p=g' in [-kappa*theta, kappa*(pi-theta)]).  Condition per theta:  a' >= -min_{p in [lo,hi]} q(p),
q(p) = b p^2 + (a+b') p + M - kappa b;  a(pi)=0 integrate backward; certificate iff a(0) >= 0.  M = (gam k + sgn k_>) sin^2."""
import numpy as np, sys
from scipy.optimize import minimize
w = 0.779; SM = 30
def kfun(th, lo=0):
    s = np.arange(lo, SM+1)[:,None]; c = (s+1)*w**(s*(s+2))
    return np.sum(c*np.sin((s+1)*th)/np.sin(th), 0)
kap = 5.0062; N = 3000
th = np.linspace(1e-7, np.pi-1e-7, N+1); h = th[1]-th[0]
k = kfun(th); kg = kfun(th, 5); s2 = np.sin(th)**2
lo = -kap*th; hi = kap*(np.pi-th)
knots = np.linspace(0, np.pi, 17)
def a0(gam, sgn, bk):
    bk = np.abs(bk)
    b = np.interp(th, knots, bk); bp = np.gradient(b, th)
    M = (gam*k + sgn*kg)*s2
    a = 0.0
    for i in range(N, 0, -1):
        B = b[i]; L = a + bp[i]; C = M[i] - kap*B
        cand = [lo[i], hi[i]]
        if B > 0:
            ps = -L/(2*B)
            if lo[i] < ps < hi[i]: cand.append(ps)
        qmin = min(B*p*p + L*p + C for p in cand)
        a = a - h*(-qmin)      # a(theta-h) = a(theta) - h a',  a' = -qmin
    return a
sgn = int(sys.argv[1]); gam = float(sys.argv[2])
best = None
for trial in range(4):
    x0 = np.full(17, [0.0, 1e-4, 1e-3, 1e-2][trial])
    r = minimize(lambda x: -a0(gam, sgn, x), x0, method='Powell', options=dict(maxiter=4000, xtol=1e-9, ftol=1e-14))
    if best is None or -r.fun > best[0]: best = (-r.fun, np.abs(r.x))
    print('trial', trial, 'a(0)=', -r.fun, flush=True)
print('sgn', sgn, 'gam', gam, 'best a(0)', best[0], 'b knots', np.round(best[1], 6).tolist())
np.save('/tmp/bk_%d_%g.npy' % (sgn, gam), best[1])
