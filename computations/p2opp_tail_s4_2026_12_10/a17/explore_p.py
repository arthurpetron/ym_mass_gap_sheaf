"""A17 float exploration: replace the spin cut k_3 by a general class function p of spin <= 3 (cubic in x = cos theta)
at the end steps. g = k - p. Constants (float, b = 0 dual certificate as in rig_gamma4.py / rig_block.py, bisection in gamma):
  eps(p)      = sup |g|/k
  cls(kap,s)  = sup over C'(kap) of s*int g Phi sin^2 / int k Phi sin^2   (s = +-1)
  L1(kap)     = sup over C'(kap) of int |g| Phi sin^2 / int k Phi sin^2
  g2(kap)     = sup over C'(kap) of int (g^2/k) Phi sin^2 / int k Phi sin^2
Gaussian-centre lower bounds (numeric) are printed alongside."""
import numpy as np, json, sys, math
w = 0.779; SM = 40
kap1 = 1.66872
def U(x, smax):
    out = [np.ones_like(x), 2*x]
    for s in range(2, smax+1): out.append(2*x*out[-1] - out[-2])
    return np.array(out)
coef = np.array([(s+1)*w**(s*(s+2)) for s in range(SM+1)])
N = int(sys.argv[1]) if len(sys.argv) > 1 else 8192
th_e = np.linspace(0, math.pi, N+1); thm = (th_e[1:]+th_e[:-1])/2; h = math.pi/N
x = np.cos(thm); Ux = U(x, SM); K = coef @ Ux; s2 = np.sin(thm)**2
def gfun(c):  # c: coefficients of U_0..U_3
    c = np.asarray(c); return K - c @ Ux[:len(c)]
def cert_a0(M, kap):
    """vectorised over rows of M (shape G x N): backward recursion from a(pi)=0; returns a(0)."""
    a = np.zeros(M.shape[0])
    for i in range(N, 0, -1):
        P1 = -kap*th_e[i]; P2 = kap*(math.pi - th_e[i-1])
        s = np.maximum(-a*P1, -a*P2) - M[:, i-1]
        a = a - h*s
    return a
def class_sup(f, kap, lo=0.0, hi=None, it=3):
    """smallest gamma with gamma*K - f >= 0 in the b=0 certificate sense (f is the numerator density without sin^2)."""
    if hi is None: hi = float(np.max(np.abs(f)/K))*1.01 + 1e-12
    for _ in range(it):
        gs = np.linspace(lo, hi, 33)
        M = (gs[:, None]*K[None, :] - f[None, :])*s2[None, :]
        a0 = cert_a0(M, kap); ok = a0 >= 0
        if not ok.any(): return float('inf')
        j = int(np.argmax(ok)); hi = gs[j]; lo = gs[j-1] if j > 0 else lo
    return hi
def gauss_lb(f, kap):
    best = -1e9
    for t0 in np.linspace(0, math.pi, 181):
        Phi = np.exp(-kap*(thm - t0)**2/2)
        best = max(best, float(np.sum(f*Phi*s2)/np.sum(K*Phi*s2)))
    return best
def consts(c, kaps=(2.25, 3.0), lb=False):
    g = gfun(c); out = {'eps': float(np.max(np.abs(g)/K))}
    for km in kaps:
        kap = km*kap1
        out['cls+%.2f' % km] = class_sup(g, kap); out['cls-%.2f' % km] = class_sup(-g, kap)
        if km == 3.0:
            out['L1'] = class_sup(np.abs(g), kap); out['g2'] = class_sup(g*g/K, kap)
        if lb:
            out['lb+%.2f' % km] = gauss_lb(g, kap); out['lb-%.2f' % km] = gauss_lb(-g, kap)
    return out
if __name__ == '__main__':
    c3 = coef[:4].copy()
    print('spin cut k_3:', json.dumps(consts(c3, lb=True)))
