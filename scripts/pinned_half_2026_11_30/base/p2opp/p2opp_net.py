"""P2opp (faces x=0 and x=1 pinned): 4 dynamic x-links z_1..z_4 around the (y,z) ring, all vertices pinned (no Gauss law).
Gauge: pinned links trivial except one x=1 link b1 = exp(i t1 sigma3) and one x=0 link b0 = exp(i t0 sigma3), both on the
(4,1) plaquette.  K = prod_a w^{cas(z_a)};  M = f(z1 z2^-1) f(z2 z3^-1) f(z3 z4^-1) f(z4 b1 z1^-1 b0).
Collective (stabilizer) symmetries: z_a -> z_a g (x=1 end, all links; symmetry of M iff g commutes with b1) and
z_a -> h z_a (x=0 end; iff h commutes with b0).  These are exactly the Sigma-vertex gauge transformations fixing the pinned
links (Stab(zeta), note §1).  Peter–Weyl basis s <= S per link (rotor.py conventions)."""
import numpy as np, sys, os, time, resource
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
from network import *
from scipy.linalg import expm

def twisted_loop(S, t0, t1):
    """x -> f(z4 b1 z1^-1 b0) x  (links 3 and 0 in 0-based numbering), exact compression."""
    T = min(2 * S, 12)
    terms = []
    for t in range(T + 1):
        ct = fcoef(t)
        for a in range(t + 1):
            for c in range(t + 1):
                ph = np.exp(1j * t1 * (2 * c - t)) * np.exp(1j * t0 * (2 * a - t))
                terms.append((ct * ph, Ymat(S, t, a, c), Ymat(S, t, a, c).T.tocsr()))   # D(z4)_ac * conj D(z1)_ac
    cplx = not all(abs(p.imag) < 1e-14 for p, _, _ in terms)
    def op(x):
        y = np.zeros(x.shape, complex if (cplx or x.dtype == complex) else float)
        for p, A, B in terms:
            y = y + (p if cplx else p.real) * apply1(A, apply1(B, x, 0), 3)
        return y
    return op

class P2:
    def __init__(s, S=2):
        s.S = S; s.net = Net(S, 4); s.d = s.net.d
        for e in range(4): s.net.add_link_kin(e)
        s.base = [loop_pot(S, [a, a + 1], dagger=[False, True]) for a in range(3)]
        Gr, Gc = gens(S); s.Gr = [g.toarray() for g in Gr]; s.Gc = [g.toarray() for g in Gc]
        s.cache = {}
    def setM(s, t0, t1):
        key = (round(t0, 12), round(t1, 12))
        if key not in s.cache: s.cache[key] = twisted_loop(s.S, t0, t1)
        s.tw = s.cache[key]
    def M(s, x):
        # Hermitian symmetrisation of the product of (individually Hermitian) compressed plaquette operators:
        # (P4 P3 P2 P1 + P1 P2 P3 P4)/2; differs from either order only at the truncation edge s = S.
        y = x
        for P in s.base: y = P(y)
        y = s.tw(y)
        z = s.tw(x)
        for P in reversed(s.base): z = P(z)
        return 0.5 * (y + z)
    def Kh(s, x): return x * s.net.w ** (s.net.diagK / 2)
    def Sop(s, x): return s.Kh(s.M(s.Kh(x)))          # K^1/2 M K^1/2  (spectrum = T's)
    def coll(s, x, a, side):
        G = s.Gc[a] if side == 'R' else s.Gr[a]; y = 0
        for k in range(4): y = y + apply1(G, x, k)
        return y
    def cas(s, x, side):
        x = x.astype(complex); return -sum(s.coll(s.coll(x, a, side), a, side) for a in range(3))
    def rot(s, x, axis_angle, side):          # collective rotation exp(sum_a n_a G_a) on all links
        n = np.asarray(axis_angle, float)
        G = sum(n[a] * (s.Gc[a] if side == 'R' else s.Gr[a]) for a in range(3)); U = expm(G)
        x = x.astype(complex)
        for k in range(4): x = apply1(U, x, k)
        return x
    def singlet_proj(s, x, side, jmax=None):
        """projector onto collective-spin-0 for side (Lagrange polynomial in the Casimir; spins <= 4*S/2)."""
        jm = jmax if jmax is not None else 2 * s.S
        vals = [j * (j + 1) for j in np.arange(0.5, jm + 0.25, 0.5)]
        x = x.astype(complex)
        for c in vals: x = (s.cas(x, side) - c * x) / (0 - c)
        return x
def res(tag):
    mem = int([l for l in open('/proc/meminfo') if l.startswith('MemAvailable')][0].split()[1]) / 2 ** 20
    print(f'  [{tag}] cpu {time.process_time():.0f}s rss {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024:.0f}MiB MemAvailable {mem:.1f}GiB load1 {os.getloadavg()[0]:.2f}', flush=True)
