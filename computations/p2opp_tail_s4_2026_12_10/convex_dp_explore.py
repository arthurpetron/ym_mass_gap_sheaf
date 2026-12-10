
"""Exploration (float): sup over C' = {Phi=e^g on [0,pi]: g''>=-kappa (upward slope jumps allowed), g'(0+)>=0, g'(pi-)<=0} of +-J/I
via backward DP in state (theta, p=g'). v(theta,p) = inf int_theta^pi M Phi / Phi(theta).  Condition: inf_{p>=0} v(0,p) >= 0."""
import numpy as np, sys
w = 0.779; SM = 30
def kfun(th, lo=0):
    s = np.arange(lo, SM+1)[:,None]; c = (s+1)*w**(s*(s+2))
    return np.sum(c*np.sin((s+1)*th)/np.sin(th), 0)
kap = float(sys.argv[1]); Nt = int(sys.argv[2]); 
th = np.linspace(1e-7, np.pi-1e-7, Nt+1); h = th[1]-th[0]
k = kfun(th); kg = kfun(th, 5); s2 = np.sin(th)**2
# p grid aligned with characteristic shift kap*h per step
dp = kap*h; P = np.arange(-int(np.ceil(kap*np.pi/dp))-2, int(np.ceil(kap*np.pi/dp))+3)*dp
def v0(gam, sgn):
    M = (gam*k + sgn*kg)*s2
    v = np.where(P <= 1e-12, 0.0, np.inf)        # terminal at pi
    for i in range(Nt, 0, -1):
        # v(th-h, p) = M h + (1 + p h) v(th, p - kap h)   [p decreases by kap*h going forward]
        vs = np.empty_like(v); vs[1:] = v[:-1]; vs[0] = np.inf
        with np.errstate(invalid='ignore'):
            vn = M[i]*h + np.where(np.isinf(vs), np.inf, (1 + P*h)*vs)
        # upward jumps allowed: v(p) = min_{p'>=p} v(p')
        v = np.minimum.accumulate(vn[::-1])[::-1]
    return np.min(v[P >= -1e-12])
for sgn in (+1, -1):
    a, b = 0.0, 0.05
    for _ in range(30):
        g = (a+b)/2
        if v0(g, sgn) >= 0: b = g
        else: a = g
    print('kappa', kap, 'Nt', Nt, 'sign', sgn, "gamma*(C') ~", b, flush=True)
