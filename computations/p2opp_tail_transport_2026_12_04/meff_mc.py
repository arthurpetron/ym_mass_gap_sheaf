"""(A) NUMERIC (Monte Carlo) diagnostics for the end-tail: m_eff(x) = int |g_x|^2 m / tau_S and the local ratio
R(x) = int |g_x|^2 m / int |K_x|^2 m (a proxy for <g_x,Y g_x>/<K_x,Y K_x>), g_x(y) = prod k(x_a^-1 y_a) - prod k_S(...), centre twist.
x* = all four plaquettes trivial (m = ||m||_inf).  Importance sampling: link a uniform, angle of u_a ~ |k_>|^2 or k^2 (mixture)."""
import numpy as np, json, sys
w = 0.779; SM = 30; rng = np.random.default_rng(1)
cc = lambda s: s * (s + 2)
def chi(s, th): return np.sin((s + 1) * th) / np.sin(th)
def k(th, lo=0, hi=SM): return sum((s + 1) * w ** cc(s) * chi(s, th) for s in range(lo, hi + 1))
I2 = lambda Q: 1.0
sx = np.array([[0, 1], [1, 0]], complex); sy = np.array([[0, -1j], [1j, 0]]); sz = np.array([[1, 0], [0, -1]], complex)
def su2(th, n): return np.cos(th)[:, None, None] * np.eye(2) + 1j * np.sin(th)[:, None, None] * np.einsum('ni,ijk->njk', n, np.array([sx, sy, sz]))
def cls(U): return np.arccos(np.clip(np.real(np.trace(U, axis1=1, axis2=2)) / 2, -1, 1))
b = np.array([[1j, 0], [0, -1j]])                         # exp(i pi/2 sigma3)
def mval(Z):                                               # Z: list of 4 arrays (N,2,2)
    inv = lambda A: np.conj(np.transpose(A, (0, 2, 1)))
    P = [Z[0] @ inv(Z[1]), Z[1] @ inv(Z[2]), Z[2] @ inv(Z[3]), Z[3] @ b @ inv(Z[0]) @ b]
    return np.prod([k(cls(p)) for p in P], 0)
grid = np.linspace(1e-4, np.pi - 1e-4, 20001)
def sampler(dens):
    p = dens(grid) * np.sin(grid) ** 2; p = np.maximum(p, 0); cdf = np.cumsum(p); cdf /= cdf[-1]; Z = np.trapezoid(dens(grid) * np.sin(grid) ** 2, grid) * 2 / np.pi
    return (lambda n: np.interp(rng.random(n), cdf, grid)), Z
def run(x, S, N=40000, R=6):
    acc = []
    for _ in range(R): acc.append(run1(x, S, N))
    a = np.array(acc).mean(0); return dict(tau_mc=float(a[0]), meff=float(a[1] / a[0]), R=float(a[1] / a[2]), chunk_spread_meff=float(np.std([c[1] / c[0] for c in acc]) / np.sqrt(R) / (a[1] / a[0])))
def run1(x, S, N):
    kg = lambda t: k(t, S + 1, SM) ** 2; kk = lambda t: k(t) ** 2
    sg, Zg = sampler(kg); sk, Zk = sampler(kk)
    a = rng.integers(0, 4, N); TH = np.empty((N, 4))
    for l in range(4):
        TH[:, l] = np.where(a == l, sg(N), sk(N))
    # mixture density q(theta) relative to Haar
    dg = kg(TH) / Zg; dk = kk(TH) / Zk
    q = np.mean([dg[:, l] * np.prod(np.delete(dk, l, 1), 1) for l in range(4)], 0)
    n = rng.normal(size=(N, 4, 3)); n /= np.linalg.norm(n, axis=2)[:, :, None]
    U = [su2(TH[:, l], n[:, l]) for l in range(4)]; Y = [x[l][None] @ U[l] for l in range(4)]
    m = mval(Y); A = np.prod(k(TH), 1); B = np.prod(k(TH, 0, S), 1); g2 = (A - B) ** 2
    wgt = 1 / q
    tau = np.mean(g2 * wgt); num = np.mean(g2 * m * wgt); den = np.mean(A ** 2 * m * wgt)
    return tau, num, den
z = 1j * sx                                                    # z b z^-1 = b^-1  ->  x*: all plaquettes trivial
xs = {'x_star(all plaq trivial)': [z] * 4, 'id': [np.eye(2)] * 4}
o = json.load(open('/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01/results/opt_h_c.json'))
q2m = lambda q: np.array([[q[0] + 1j * q[1], -q[2] + 1j * q[3]], [q[2] + 1j * q[3], q[0] - 1j * q[1]]])
xs['h_argmax(slice)'] = [q2m(q) for q in np.array(o['argmax'])]
zz = np.array(o['argmin']); xs['Btilde_argmin_1'] = [q2m(q / np.linalg.norm(q)) for q in zz[:16].reshape(4, 4)]
r = rng.normal(size=(4, 4)); xs['random'] = [q2m(q / np.linalg.norm(q)) for q in r]
out = {}
for name, x in xs.items():
    out[name] = {f'S={S}': run(x, S) for S in (2, 3, 4)}; print(name, out[name], flush=True)
json.dump(out, open('meff_mc.json', 'w'), indent=1)
