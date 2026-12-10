
"""Single-link vertex cancellation constants (NUMERIC, float quadrature on S^3).
gamma_S  = sup |int k_>(<c0,u>) k(<c1,u>) k(<c2,u>) k(<c3,u>) du| / int prod k   (one truncated temporal step at the vertex)
gamma2_S = sup |int k_>(c0) k_>(c1) k(c2) k(c3)| / int prod k                   (both temporal steps truncated)
k(c^-1 u) depends only on <c,u> in R^4.  Haar on S^3."""
import numpy as np, sys, json, time
w = 0.779; SM = 16
def kser(x, lo, hi):
    Us = [np.ones_like(x), 2*x]
    for s in range(2, hi+1): Us.append(2*x*Us[-1] - Us[-2])
    out = np.zeros_like(x)
    for s in range(lo, hi+1): out += (s+1) * w**(s*(s+2)) * Us[s]
    return out
def quad(na, nt, nphi):
    xa, wa = np.polynomial.legendre.leggauss(na); a = (xa+1)*np.pi/2; wa = wa*np.pi/2 * np.sin(a)**2 * 2/np.pi
    xt, wt = np.polynomial.legendre.leggauss(nt); wt = wt/2
    ph = np.arange(nphi)*2*np.pi/nphi; wp = np.ones(nphi)/nphi
    A, T, P = np.meshgrid(a, xt, ph, indexing='ij'); Wt = (wa[:,None,None]*wt[None,:,None]*wp[None,None,:]).ravel()
    st = np.sqrt(1-T**2)
    U = np.stack([np.cos(A), np.sin(A)*T, np.sin(A)*st*np.cos(P), np.sin(A)*st*np.sin(P)], -1).reshape(-1,4)
    return U, Wt
