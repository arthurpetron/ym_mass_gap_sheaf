"""PLAN 2026-12-01 job (2): steady-twist (static) pinned spectra for P3U, P3corner, P2adj on the unit cube.  NUMERIC, U(1)-true.
Conventions: ladder_wt rotor/network (PW basis s<=S per link, heat kernel w=0.779, f = sum (t+1) w^{t(t+2)} chi_t, compressed
exact multiplication operators, Hermitian-symmetrised products (differ from either order only at the truncation edge s=S)).
Step operator S = K^1/2 M K^1/2 (static twist); gap m = log(lambda0/lambda1) over the full (physical) space.
Twists enter as translation operators T (unitary on L^2): f(B z A ...) = T f(z ...) T^-1, T = exp(beta n.Grow) exp(alpha Gcol_z),
so a rotation parameter alpha in [0,2pi] <-> SU(2) element of class angle alpha/2 in [0,pi] (alpha=2pi <-> -1).
 P3U   (faces x=0,x=1,y=0 pinned; links z1,z2 = the two x-links at y=1): no interior vertex.
       M = f(z1) f(z2) f(B z1 A z2^-1);  (A,B) mod simultaneous conjugation = (alpha, beta, gamma): A = rot_z(alpha) right,
       B = rot_{n(gamma)}(beta) left, n(gamma) = (sin gamma, 0, cos gamma).
 P3corner (faces x=0,y=0,z=0): 3 links from the interior vertex v=(111); gauge u_x = 1 -> y = u_x^-1 u_y, z = u_x^-1 u_z;
       K = w^{cas y} w^{cas z} w^{4 Cas_left(y,z)};  M = f(y) f(z) f(y A z^-1), A of class alpha/2 (only the class enters).
 P2adj (faces x=0,y=0): links a,b (from v0=(110)), c,e (from v1=(111)), m = v0->v1; variables c'=mc, e'=me;
       K = w^{cas a+cas b+cas c'+cas e'} w^{4 Cas_left(c',e')};  Gauss law at v0: total left (row) action of a,b,c',e' = singlet
       (enforced by a Casimir penalty and checked);  M = f(a b^-1) f(c' e'^-1) f(c' a^-1) f(e' H b^-1), H of class alpha/2."""
import numpy as np, sys, os, time, resource
sys.path.insert(0, '/workspace/ladder_wt/scripts/pinned_half_2026_11_30')
from network import *
from scipy.linalg import expm
from scipy.sparse.linalg import LinearOperator, eigsh
def res(tag):
    mem = int([l for l in open('/proc/meminfo') if l.startswith('MemAvailable')][0].split()[1]) / 2 ** 20
    print(f'  [{tag}] cpu {time.process_time():.0f}s rss {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024:.0f}MiB MemAvailable {mem:.1f}GiB load1 {os.getloadavg()[0]:.2f}', flush=True)
class Model:
    def __init__(s, S, L):
        s.S, s.L = S, L; s.net = Net(S, L); s.d = s.net.d; s.n = s.d ** L
        Gr, Gc = gens(S); s.Gr = [g.toarray() for g in Gr]; s.Gc = [g.toarray() for g in Gc]
        s.F = fmat(S)
    def T(s, alpha, beta=0.0, gamma=0.0):
        U = expm(alpha * s.Gc[2])
        if beta: U = expm(beta * (np.cos(gamma) * s.Gr[2] + np.sin(gamma) * s.Gr[0])) @ U
        return U
    def conj_op(s, H, U, k):           # x -> U_k H U_k^-1 x
        Ui = U.conj().T
        return lambda x: apply1(U, H(apply1(Ui, x, k)), k)
    def Sop(s, v):
        x = v.reshape((s.d,) * s.L).astype(complex)
        x = s.net.Khalf(x); y = x; z = x
        for P in s.factors: y = P(y)
        for P in reversed(s.factors): z = P(z)
        return s.net.Khalf(0.5 * (y + z)).ravel()
    def rowcas(s, v, links):
        x = v.reshape((s.d,) * s.L).astype(complex); out = 0
        for a in range(3):
            g = sum(apply1(s.Gr[a], x, k) for k in links); out = out - sum(apply1(s.Gr[a], g, k) for k in links)
        return out.ravel()
    def spectrum(s, k=4, penalty=0.0, plinks=None, tol=1e-9):
        mv = s.Sop if not penalty else (lambda v: s.Sop(v) - penalty * s.rowcas(v, plinks))
        op = LinearOperator((s.n, s.n), matvec=mv, dtype=complex)
        v0 = np.full(s.n, 1e-3, complex); v0[0] = 1
        ev, V = eigsh(op, k=k, which='LA', tol=tol, v0=v0); o = np.argsort(-ev); V = V[:, o]
        lam = np.array([np.vdot(V[:, i], s.Sop(V[:, i])).real for i in range(k)])
        lab = np.array([np.vdot(V[:, i], s.rowcas(V[:, i], plinks)).real for i in range(k)]) if plinks else None
        return lam, lab, V
class P3U(Model):
    def __init__(s, S):
        super().__init__(S, 2)
        for e in range(2): s.net.add_link_kin(e)
        s.H = loop_pot(S, [0, 1], dagger=[False, True])
    def set(s, alpha, beta, gamma):
        U = s.T(alpha, beta, gamma); F = s.F
        s.factors = [lambda x: apply1(F, x, 0), lambda x: apply1(F, x, 1), s.conj_op(s.H, U, 0)]
class P3corner(Model):
    def __init__(s, S):
        super().__init__(S, 2)
        for e in range(2): s.net.add_link_kin(e)
        s.net.add_vertex([(0, 'row'), (1, 'row')])
        s.H = loop_pot(S, [0, 1], dagger=[False, True])
    def set(s, alpha):
        U = s.T(alpha); F = s.F
        s.factors = [lambda x: apply1(F, x, 0), lambda x: apply1(F, x, 1), s.conj_op(s.H, U, 0)]
class P2adj(Model):
    def __init__(s, S):
        super().__init__(S, 4)
        for e in range(4): s.net.add_link_kin(e)
        s.net.add_vertex([(2, 'row'), (3, 'row')])
        s.H01 = loop_pot(S, [0, 1], dagger=[False, True]); s.H23 = loop_pot(S, [2, 3], dagger=[False, True])
        s.H20 = loop_pot(S, [2, 0], dagger=[False, True]); s.H31 = loop_pot(S, [3, 1], dagger=[False, True])
    def set(s, alpha):
        U = s.T(alpha)
        s.factors = [s.H01, s.H23, s.H20, s.conj_op(s.H31, U, 3)]
