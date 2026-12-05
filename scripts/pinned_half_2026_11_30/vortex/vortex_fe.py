"""(B) Pinned-box analogue of the vortex (magnetic-flux) free energy: twist cost per unit time
   f_tw(theta) := log( lambda_0(theta=0) / lambda_0(theta) )  for a static Sigma holonomy class theta (theta = pi: centre twist).
   (lambda_0 = top eigenvalue of the pinned transfer operator; Z_T(theta)/Z_T(0) ~ exp(-T f_tw).)
SU(2): half-cube (S = 2, exact compression); U(1): half-cube (N = 3); Z2: pinned halves of growing cross-section.
Kovacs-Tomboulis classification (periodic boxes): Higgs ~ e^{-alpha L}, Coulomb ~ e^{-c L/A}, confinement ~ e^{-c L e^{-rho A}};
here the 'L' direction is Euclidean time, so f_tw is the free energy per unit length of the vortex sheet."""
import numpy as np, sys, time, os, resource
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import half_cube as hc, abelian_halves as ab
from scipy.sparse.linalg import LinearOperator, eigsh

def su2_lam0(S, theta):
    net = hc.build(S, theta)
    n = net.d ** 4
    cplx = not (abs(theta) < 1e-12 or abs(theta - np.pi) < 1e-12)
    dt = complex if cplx else float
    mv = lambda v: (lambda y: y if cplx else y.real)(net.Khalf(net.M(net.Khalf(v.reshape((net.d,) * 4)))).ravel())
    op = LinearOperator((n, n), matvec=mv, dtype=dt)
    v0 = np.zeros(n, dt); v0[0] = 1
    return eigsh(op, k=1, which='LA', tol=1e-11, v0=v0)[0][0]

def u1_lam0(theta, N=3):
    q = ab.q; ns = np.arange(-N, N + 1); d = len(ns)
    # reuse operator from abelian_halves by re-deriving lambda_0 (copy of u1_half_cube internals)
    g = np.meshgrid(*([ns] * 4), indexing='ij')
    E = sum(x ** 2 for x in g) + sum((g[e] - g[e - 1]) ** 2 for e in range(4))
    Kh = q ** (E / 2.0); Fz = q ** ((ns[:, None] - ns[None, :]) ** 2).astype(float); ks = np.arange(-2 * N, 2 * N + 1)
    def M(x):
        for e in range(3): x = np.moveaxis(np.tensordot(Fz, x, axes=([1], [e])), 0, e)
        y = np.zeros(x.shape, complex)
        for k in ks: y += q ** (k * k) * np.exp(1j * k * theta) * np.roll(x, -k, axis=3) * ab._mask(d, -k, 3, 4)
        x = y; y = np.zeros(x.shape, complex)
        for k in ks:
            z = x
            for e in range(4): z = np.roll(z, k, axis=e) * ab._mask(d, k, e, 4)
            y += q ** (k * k) * z
        return y
    op = LinearOperator((d ** 4, d ** 4), matvec=lambda v: (Kh * M(Kh * v.reshape((d,) * 4))).ravel(), dtype=complex)
    return eigsh(op, k=1, which='LA', tol=1e-12)[0][0]

def z2_lam0(dims, flux, qk, qp):
    import itertools
    # top eigenvalue via abelian_halves.z2_half internals: run with k=1 by monkeypatch: simplest -> recompute
    full, sing, N, ns = ab.z2_half(dims, sigma_flux=flux, qk=qk, qp=qp)
    return ab._last_lam0

def log_res(tag):
    mem = [l for l in open('/proc/meminfo') if l.startswith('MemAvailable')][0].split()[1]
    print(f'  [{tag}] cpu {time.process_time():.1f}s rss {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024:.0f}MiB '
          f'load1 {os.getloadavg()[0]:.2f} MemAvailable {int(mem)/2**20:.2f}GiB', flush=True)

if __name__ == '__main__':
    print('U(1) half-cube: f_tw(theta) = log(lam0(0)/lam0(theta))')
    l0 = u1_lam0(0.0)
    for th in np.linspace(0, np.pi, 5):
        print(f'  theta={th:.4f}: f_tw = {np.log(l0 / u1_lam0(th)):.6f}', flush=True)
    print('Z2 pinned halves, twist = one Sigma link zeta = -1 (odd flux through Sigma)')
    for label, qk, qp in (('beta=0.35 confined', np.exp(-0.7), np.tanh(0.35)), ('beta=0.60 deconfined', np.exp(-1.2), np.tanh(0.6)),
                          ('SU(2)-matched weights', ab.q, ab.q)):
        for dims in ((1, 1, 1), (2, 1, 1), (3, 1, 1), (1, 2, 2), (2, 2, 2) if False else (1, 2, 2)):
            a = z2_lam0(dims, None, qk, qp); b = z2_lam0(dims, [0], qk, qp)
            print(f'  {label} half {dims}: Sigma area {dims[1]*dims[2]}, f_tw = {np.log(a/b):.6f}', flush=True)
    print('SU(2) half-cube (S = 2): f_tw(theta)')
    log_res('start su2')
    l0 = su2_lam0(2, 0.0)
    for th in (np.pi / 2, np.pi):
        print(f'  theta={th:.4f}: f_tw = {np.log(l0 / su2_lam0(2, th)):.6f}', flush=True)
    log_res('end')
