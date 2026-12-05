"""3+1D pinned half-cube: the W=1 cube glued along a face; the half = cube minus its Sigma face (8 dynamic links).
Gauge-fixed (interior gauge): W_e = U_{x_e v_e} V_e U_{x_{e+1} v_{e+1}}^{-1}, e = 0..3 around the Sigma square.
Static zeta: gauge class = Sigma plaquette angle theta (zeta_0..2 = 1, zeta_3 = exp(i theta sigma3)), theta in [0, pi].
K = prod_e w^{cas(W_e)} (far-face links) * prod_vertices w^{4 Cas(W_{e-1} col + W_e row)} (perpendicular links).
M = prod_{e<3} f(W_e) * f(zeta_3 W_3^{-1}) * f(W_0 W_1 W_2 W_3) (side faces, far face).
Sectors: residual stabilizer = SU(2) (theta = 0, pi) or U(1) (else); 'singlet' = invariant under it."""
import numpy as np, sys, time, os, resource
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from network import *
from scipy.sparse.linalg import LinearOperator, eigsh

def log_res(tag):
    la = os.getloadavg()[0]
    mem = [l for l in open('/proc/meminfo') if l.startswith('MemAvailable')][0].split()[1]
    print(f'  [{tag}] cpu {time.process_time():.1f}s rss {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024:.0f}MiB '
          f'load1 {la:.2f} MemAvailable {int(mem)/1024/1024:.2f}GiB', flush=True)

def build(S, theta, far=True, unpinned_check=False):
    net = Net(S, 4)
    for e in range(4):
        net.add_link_kin(e)
    net.add_vertex([(0, 'row'), (3, 'col')])
    for e in range(1, 4):
        net.add_vertex([(e - 1, 'col'), (e, 'row')])
    for e in range(3):
        net.add_pot(fmat(S), e)
    net.add_pot(loop_pot(S, [3], zeta_theta=theta), None)
    if far:
        net.add_pot(loop4_pot_fast(S), None)
    return net

def Jz2(net, v):
    x = v.reshape((net.d,) * 4).astype(complex)
    y = net.total_gen(x, 2)
    return np.vdot(y, y).real / np.vdot(x, x).real    # <(i G_z)^2> = <Jz^2>

def spectrum(S, theta, k=10, far=True, penalty=0.0):
    net = build(S, theta, far)
    n = net.d ** 4
    cplx = not (abs(theta) < 1e-12 or abs(theta - np.pi) < 1e-12)
    dt = complex if cplx else float
    def mv(v):
        x = v.reshape((net.d,) * 4)
        y = net.Khalf(net.M(net.Khalf(x))).ravel()
        if penalty:
            if cplx:
                g = net.total_gen(x.astype(complex), 2); y = y + penalty * net.total_gen(g, 2).ravel()  # -mu Jz^2 = +mu G_z^2
            else:
                y = y - penalty * net.cas_total(v)
        return y.astype(dt) if not cplx else y
    op = LinearOperator((n, n), matvec=mv, dtype=dt)
    v0 = np.zeros(n, dt); v0[0] = 1; v0 += 1e-3 * np.random.default_rng(0).standard_normal(n)
    ev, V = eigsh(op, k=k, which='LA', tol=1e-9, v0=v0)
    o = np.argsort(-ev); ev = ev[o]; V = V[:, o]
    if penalty:
        ev = np.array([np.vdot(V[:, i], (net.Khalf(net.M(net.Khalf(V[:, i].reshape((net.d,)*4))))).ravel()).real for i in range(k)])
    lab = []
    for i in range(k):
        jz2 = Jz2(net, V[:, i])
        lab.append(jz2 if cplx else V[:, i].real @ net.cas_total(V[:, i].real) if not cplx else jz2)
    return ev, np.array(lab), cplx

if __name__ == '__main__':
    S = int(sys.argv[1]); thetas = [float(eval(t)) for t in sys.argv[2:]]
    for th in thetas:
        t = time.time()
        ev, lab, cplx = spectrum(S, th)
        evs, labs, _ = spectrum(S, th, k=3, penalty=20.0)
        print(f'   singlet sector (penalised run): ratios {evs[1]/evs[0]:.5f} {evs[2]/evs[0]:.5f}, labels {labs.round(3)}, '
              f'singlet gap m = {-np.log(evs[1]/evs[0]):.5f}')
        r = ev / ev[0]
        kind = '<Jz^2>' if cplx else 'J(J+1)'
        sing = [i for i in range(1, len(ev)) if lab[i] < 1e-4]
        print(f'S={S} theta={th:.4f}: full gap m = {-np.log(r[1]):.5f}; stabilizer-singlet gap m = '
              f'{(-np.log(r[sing[0]]) if sing else float("nan")):.5f}  ({time.time()-t:.0f}s)')
        print('   top: ' + ', '.join(f'{r[i]:.5f}[{kind}={lab[i]:.2f}]' for i in range(len(ev))), flush=True)
        log_res(f'S{S} th{th:.3f}')
