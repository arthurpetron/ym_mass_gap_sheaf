
"""Float exploration (numeric): per-great-circle gamma2 bound via constant-beta Riccati / Hill-equation criterion.
Circle through c0: u = cos t c0 + sin t omega; c1 enters via x1 = r cos(t - phi), (r,phi) in [0,1]x[0,pi].
Certificate (beta>0):  4 beta y'' = (M - kappa beta) y with y>0 and y'/y(pi) >= y'/y(-pi), M = (gam k0 k1 - |k>0 k>1|) sin^2 t.
Equivalently a = -4 beta y'/y solves a' = kappa beta + a^2/(4 beta) - M with a(pi) <= a(-pi)."""
import numpy as np, sys, time
w = 0.779; SM = 30
def kx(x, lo=0):
    x = np.clip(x, -1, 1); tot = np.zeros_like(x); a = np.ones_like(x); b = 2*x
    for s in range(SM+1):
        if s == 0: U = a
        elif s == 1: U = b
        else: a, b = b, 2*x*b - a; U = b
        if s >= lo: tot += (s+1)*w**(s*(s+2))*U
    return tot
kap = 2*1.66872
N = int(sys.argv[1]); nr, nphi = int(sys.argv[2]), int(sys.argv[3])
t = -np.pi + (np.arange(N)+0.5)*2*np.pi/N; h = 2*np.pi/N
x0 = np.cos(t); k0 = kx(x0); g0 = kx(x0, 5); s2 = np.sin(t)**2
rr = np.linspace(float(sys.argv[4]) if len(sys.argv) > 4 else 0, 1, nr); pp = np.linspace(float(sys.argv[5]) if len(sys.argv) > 5 else 0, float(sys.argv[6]) if len(sys.argv) > 6 else np.pi, nphi)
R, PH = np.meshgrid(rr, pp, indexing='ij'); R = R.ravel(); PH = PH.ravel()
x1 = R[:,None]*np.cos(t[None,:] - PH[:,None]); k1 = kx(x1); g1 = kx(x1, 5)
B = k0*k1*s2; A = np.abs(g0*g1)*s2
def step_mats(q):
    sq = np.sqrt(np.abs(q)); x = sq*h
    pos = q > 0
    c = np.where(pos, np.cosh(x), np.cos(x))
    sn = np.where(pos, np.sinh(x), np.sin(x))
    m11 = c; m12 = np.where(sq > 0, sn/np.maximum(sq, 1e-300), h); m21 = np.where(pos, sq*sn, -sq*sn); m22 = c
    return m11, m12, m21, m22
def ok_cells(gam, beta):
    """Riccati z' = q - z^2 (z = y'/y = -a/(4 beta)) with exact Mobius steps for piecewise-constant q.
    Iterate laps from z = +big down to the upper (forward-attracting) periodic orbit z*, then test z0 = z* - dz:
    certified iff no blow-up (y stays > 0) and z(pi) >= z0."""
    q = (gam[:,None]*B - A - kap*beta)/(4*beta)
    m11, m12, m21, m22 = step_mats(q)
    def lap(z):
        alive = np.ones(len(z), bool)
        for i in range(N):
            den = m11[:,i] + m12[:,i]*z
            alive &= den > 0
            z = np.where(alive, (m21[:,i] + m22[:,i]*z)/np.where(alive, den, 1), 0.0)
        return z, alive
    z = np.sqrt(np.maximum(q.max(1), 0)) + 10.0
    alive = np.ones(len(R), bool)
    for k in range(8):
        z, al = lap(z); alive &= al
    dz = 1e-6*(1 + np.abs(z))
    z0 = z - dz
    z1, al = lap(z0)
    return alive & al & (z1 >= z0)
betas = np.geomspace(1e-7, 1e-1, 19)
t0 = time.time()
lo = np.zeros(len(R)); hi = np.full(len(R), 4e-3)
for it in range(16):
    mid = (lo+hi)/2; ok = np.zeros(len(R), bool)
    for beta in betas: ok |= ok_cells(mid, beta)
    hi = np.where(ok, mid, hi); lo = np.where(ok, lo, mid)
order = np.argsort(-hi)[:8]
print('N', N, 'grid', nr, nphi, 't=%.0fs' % (time.time()-t0))
for j in order: print('  %.4e r=%.3f phi=%.3f' % (hi[j], R[j], PH[j]))
