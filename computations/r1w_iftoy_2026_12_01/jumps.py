# R1-w quantitative sanity: per-step jump statistics of SU(2) heat-kernel links at w=0.779 (NUMERIC).
# Conventions (LADDER-INPUTS §0): f(U)=sum_s (s+1) w^{s(s+2)} chi_s(U), chi_s(a)=sin((s+1)a)/sin a,
# class angle a in [0,pi] = geodesic distance to 1 on unit S^3, Haar class density (2/pi) sin^2 a.
import numpy as np
from scipy.integrate import quad
w = 0.779; S = 60
def kern(a, ww=w):
    a = np.asarray(a, float); out = np.zeros_like(a)
    sa = np.sin(a); small = np.abs(sa) < 1e-12
    for s in range(S):
        c = (s+1)*ww**(s*(s+2))
        if c < 1e-300: break
        chi = np.where(small, (s+1)*np.where(np.cos(a) > 0, 1.0, (-1.0)**s), np.sin((s+1)*a)/np.where(small, 1, sa))
        out += c*chi
    return out
print("f(0)/f(pi) at w:", float(kern(0.0)/kern(np.pi)))
dens = lambda a, ww=w: (2/np.pi)*np.sin(a)**2*float(kern(a, ww))
print("normalisation", quad(dens, 0, np.pi)[0])
rms = np.sqrt(quad(lambda a: a*a*dens(a), 0, np.pi)[0]); mean = quad(lambda a: a*dens(a), 0, np.pi)[0]
print(f"single link, one kinetic step: mean jump {mean:.3f} rad, rms {rms:.3f} rad")
for deg in [5, 10, 15, 20, 30, 45, 60, 90, 120]:
    phi = np.radians(deg)
    print(f"  P(jump >= {deg:3d} deg) = {quad(dens, phi, np.pi, limit=200)[0]:.4f}")
# kinetic bridge: x ~ k(d(1,x)) k(d(x,Y)), Y at angle b; P(d(1,x) >= phi), sup over b
A = np.linspace(1e-4, np.pi-1e-4, 721); G = np.linspace(1e-4, np.pi-1e-4, 361)
AA, GG = np.meshgrid(A, G, indexing='ij')
k1 = kern(AA)
print("kinetic bridge (single link between two pinned neighbours in time), P(jump from X_{u-1} >= phi):")
for bdeg in [0, 45, 90, 135, 180]:
    b = np.radians(bdeg)
    cd = np.clip(np.cos(AA)*np.cos(b) + np.sin(AA)*np.sin(b)*np.cos(GG), -1, 1)
    wgt = np.sin(AA)**2*np.sin(GG)*k1*kern(np.arccos(cd))
    Z = wgt.sum()
    row = [f"{deg}deg:{wgt[A >= np.radians(deg)].sum()/Z:.3f}" for deg in [10, 20, 30, 45, 90]]
    print(f"  d(X_(u-1),X_(u+1)) = {bdeg:3d} deg: ", " ".join(row))
# cone tracking: best angular gain per step of a round cone under contraction q
for m in [0.136, 0.165, 0.289, 0.8]:
    q = np.exp(-m); g = np.arctan(1/np.sqrt(q)) - np.arctan(np.sqrt(q))
    print(f"cone: rate {m}: q={q:.3f}, max angular gain/step = {np.degrees(g):.2f} deg")
# face class jump toy: two face holonomies h,h' with weight f(h) k_{w^4}(h^-1 h') f(h')
rng = np.random.default_rng(1); N = 400000
def haar(n):
    v = rng.normal(size=(n, 4)); return v/np.linalg.norm(v, axis=1, keepdims=True)
def qmul(p, q):
    a1,b1,c1,d1 = p.T; a2,b2,c2,d2 = q.T
    return np.stack([a1*a2-b1*b2-c1*c2-d1*d2, a1*b2+b1*a2+c1*d2-d1*c2, a1*c2-b1*d2+c1*a2+d1*b2, a1*d2+b1*c2-c1*b2+d1*a2], 1)
h = haar(N); g = haar(N); hp = qmul(h, g)
ang = lambda q: np.arccos(np.clip(np.abs(q[:, 0])*0+q[:, 0], -1, 1))
th, thp, ag = ang(h), ang(hp), ang(g)
wt = kern(th)*kern(thp)*kern(ag, w**4)
wt /= wt.sum()
dth = np.abs(thp - th)
print("face-class toy (face plaquette weights + 4 kinetic links), P(|class jump| >= phi):")
print("  ", " ".join(f"{d}deg:{wt[dth >= np.radians(d)].sum():.3f}" for d in [5, 10, 20, 30, 45, 90]))
print("  P(link-config jump (increment angle) >= phi):", " ".join(f"{d}deg:{wt[ag >= np.radians(d)].sum():.3f}" for d in [10, 20, 30, 45, 90]))
