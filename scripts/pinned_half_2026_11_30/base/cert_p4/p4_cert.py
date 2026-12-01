"""P4adj OPEN-BASE certificate, float (matrix) stage.  Kernel of one two-step block, for pinned class theta:
    G_theta(x,y) = int f(x z^-1) f(z) f(b_theta z) f(z y^-1) dz,   b_theta = (cos t, 0, 0, sin t)  (unit quaternions, Haar dz),
f = heat kernel at w = 779/1000 (class function of c = Re g).  Bound used (PROVED, note §13.2):
    Delta(G) <= -2 log min_{x,y} rho(x,y),  rho = G(x,y)/sqrt(G(x,x) G(y,y))   (Cauchy-Schwarz: rho <= 1),
so tau(G) <= (1-rho_*)/(1+rho_*) and eta = tau^2.
Reductions: U(1) conjugation commuting with b_theta puts x on the half 2-sphere {x2 = 0, x1 >= 0}; y ranges over S^3.
Numerics: f -> f_8 (spins <= 8), cubature on S^3 exact for polynomials of degree <= 32 (Hopf coordinates: 33 x 33 equispaced
angles x 9-point Gauss-Legendre in u = sin^2 eta), so G_8 is computed exactly up to float rounding (all terms positive).
Lipschitz (PROVED): log G is L_k-Lipschitz in x, in y and in theta; hence log rho is 2 L_k-Lipschitz in each.
Cells: x in gnomonic S^2 cells (radius <= sqrt2 h_x), y in gnomonic S^3 cells (radius <= sqrt3 h_y), theta-cells of radius r.
Output: certificate JSON with one record per leaf (theta-cell, x-cell, y-level) and the min over the y-grid of rho_hat."""
import numpy as np, json, sys, time, resource, os
from fractions import Fraction as Fr
W = 0.779; S0 = 8
KAP = np.array([(s + 1) * W ** (s * (s + 2)) for s in range(S0 + 1)])
def f8(c):
    U0 = np.ones_like(c); U1 = 2 * c; out = KAP[0] + KAP[1] * U1
    for s in range(2, S0 + 1):
        U0, U1 = U1, 2 * c * U1 - U0; out += KAP[s] * U1
    return out
def cubature(M=33, m=9):
    gx, gw = np.polynomial.legendre.leggauss(m); u = (gx + 1) / 2; uw = gw / 2
    a = 2 * np.pi * np.arange(M) / M
    U, A, B = np.meshgrid(u, a, a, indexing='ij')
    ce, se = np.sqrt(1 - U), np.sqrt(U)
    Z = np.stack([ce * np.cos(A), se * np.cos(B), se * np.sin(B), ce * np.sin(A)], -1).reshape(-1, 4)
    wq = np.broadcast_to(uw[:, None, None] / M ** 2, U.shape).reshape(-1)
    return Z, wq.copy()
def xgrid(N):     # gnomonic S^2 in coordinates (x0, x1, x3), faces except -x1; returns 4-vectors and cell keys
    g = -1 + (2 * np.arange(N) + 1) / N
    U1, U2 = np.meshgrid(g, g, indexing='ij'); U1 = U1.ravel(); U2 = U2.ravel()
    P, K = [], []
    for fid, (ax, sg) in enumerate([(0, 1), (0, -1), (1, 1), (2, 1), (2, -1)]):
        v = np.insert(np.stack([U1, U2], 1), ax, sg, axis=1); v /= np.linalg.norm(v, axis=1)[:, None]
        P.append(np.stack([v[:, 0], v[:, 1], np.zeros(len(v)), v[:, 2]], 1))
        K += [(fid, i, j) for i in range(N) for j in range(N)]
    return np.concatenate(P), K
def ygrid(N):
    g = -1 + (2 * np.arange(N) + 1) / N
    U = np.stack(np.meshgrid(g, g, g, indexing='ij'), -1).reshape(-1, 3)
    out = []
    for ax in range(4):
        for sg in (1, -1):
            v = np.insert(U, ax, sg, axis=1); out.append(v / np.linalg.norm(v, axis=1)[:, None])
    return np.concatenate(out)
def xchild(key, N):   # 4 children of x-cell key at resolution N -> keys at 2N
    fid, i, j = key; return [(fid, 2 * i + a, 2 * j + b) for a in (0, 1) for b in (0, 1)]
FACES = [(0, 1), (0, -1), (1, 1), (2, 1), (2, -1)]
def xpoint(key, N):
    fid, i, j = key; ax, sg = FACES[fid]
    u = np.array([-1 + (2 * i + 1) / N, -1 + (2 * j + 1) / N]); v = np.insert(u, ax, sg); v /= np.linalg.norm(v)
    return np.array([v[0], v[1], 0.0, v[2]])
class Engine:
    def __init__(s):
        s.Z, s.wq = cubature()
    def Dw(s, th):
        return s.wq * f8(s.Z[:, 0]) * f8(np.cos(th) * s.Z[:, 0] - np.sin(th) * s.Z[:, 3])
    def rho_min(s, X, thetas, Ny, ych=384):
        """for each theta and each x in X: min over the y-grid(Ny) of rho_hat, plus global min G_xy and min diag."""
        A = f8(X @ s.Z.T)
        Dm = np.stack([s.Dw(t) for t in thetas], 1)              # nZ x nT
        gX = (A * A) @ Dm                                         # nX x nT
        Y = ygrid(Ny); best = np.full((len(thetas), len(X)), np.inf); gmin = np.inf; dmin = gX.min()
        for k in range(0, len(Y), ych):
            B = f8(Y[k:k + ych] @ s.Z.T)
            gY = (B * B) @ Dm; dmin = min(dmin, gY.min())
            for it in range(len(thetas)):
                G = (A * Dm[:, it]) @ B.T
                gmin = min(gmin, G.min())
                r = G / np.sqrt(gX[:, it][:, None] * gY[:, it][None, :])
                best[it] = np.minimum(best[it], r.min(1))
        return best, gmin, dmin
def log_res(tag):
    mem = int([l for l in open('/proc/meminfo') if l.startswith('MemAvailable')][0].split()[1]) / 2 ** 20
    print(f'[{tag}] cpu {time.process_time():.0f}s rss {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024:.0f}MiB '
          f'MemAvailable {mem:.1f}GiB load1 {os.getloadavg()[0]:.2f}', flush=True)
if __name__ == '__main__':
    C = json.load(open('exact_constants.json')); Lk = float(Fr(C['Lk']))
    rho_goal = float(sys.argv[1]) if len(sys.argv) > 1 else 0.02       # leaves must certify rho >= rho_goal
    N0x, N0y, nT0 = 16, 16, 16; maxlev = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    log_res('start'); E = Engine()
    # sanity: exactness of the cubature on characters
    c = E.Z[:, 0]; U = [np.ones_like(c), 2 * c]
    for t in range(2, 17): U.append(2 * c * U[-1] - U[-2])
    orth = max(abs((E.wq * U[a] * U[b]).sum() - (a == b)) for a in range(17) for b in range(17))
    print('cubature orthonormality error (chi_a chi_b, a,b <= 16):', orth, flush=True)
    records = []; todo = []          # todo: (theta index, theta level, x key, x N)
    gmin_all, dmin_all = np.inf, np.inf
    level = 0; work = [((i, 0), None) for i in range(nT0)]
    # level 0: all theta-cells x all x-cells
    Xp, Xk = xgrid(N0x)
    th = [(2 * i + 1) * np.pi / (2 * nT0) for i in range(nT0)]
    if os.path.exists('level0.npz'):
        z = np.load('level0.npz'); best, gmin, dmin = z['best'], float(z['gmin']), float(z['dmin'])
    else:
        best, gmin, dmin = E.rho_min(Xp, th, N0y); np.savez('level0.npz', best=best, gmin=gmin, dmin=dmin)
    gmin_all = min(gmin_all, gmin); dmin_all = min(dmin_all, dmin)
    log_res('level 0 done')
    def loss(Nx, Ny, r): return 2 * Lk * (1.41422 / Nx + 1.73206 / Ny + r)
    fail = []
    for i in range(nT0):
        r = np.pi / (2 * nT0)
        for j, key in enumerate(Xk):
            b = np.log(best[i, j]) - loss(N0x, N0y, r)
            if b >= np.log(rho_goal): records.append({'t': [i, 0], 'x': list(key), 'Nx': N0x, 'Ny': N0y, 'rho': float(best[i, j])})
            else: fail.append(((i, 0), key, N0x))
    print(f'level 0: {len(records)} leaves certified, {len(fail)} (theta,x) cells refined; min rho_hat {best.min():.5f}', flush=True)
    Ny = N0y
    for lev in range(1, maxlev + 1):
        if not fail: break
        Ny *= 2; newfail = []
        # children: theta halves x x-quarters
        groups = {}
        for (ti, tl), key, Nx in fail:
            for tc in (2 * ti, 2 * ti + 1):
                for ck in xchild(key, Nx):
                    groups.setdefault((tc, tl + 1), []).append((ck, 2 * Nx))
        gk = sorted(groups); allx = [(g, k, n) for g in gk for k, n in groups[g]]
        X = np.array([xpoint(k, n) for g, k, n in allx]); A = f8(X @ E.Z.T)
        thl = [(2 * tc + 1) * np.pi / (2 * nT0 * 2 ** tl) for tc, tl in gk]
        Dm = np.stack([E.Dw(t) for t in thl], 1)
        gid = np.array([gk.index(g) for g, k, n in allx])
        gX = np.einsum('ij,ij->i', A * A, Dm[:, gid].T)
        Y = ygrid(Ny); bst = np.full(len(allx), np.inf)
        for k0 in range(0, len(Y), 384):
            B = f8(Y[k0:k0 + 384] @ E.Z.T); gY = (B * B) @ Dm; dmin_all = min(dmin_all, gY.min())
            for q in range(len(gk)):
                sel = np.where(gid == q)[0]
                G = (A[sel] * Dm[:, q]) @ B.T; gmin_all = min(gmin_all, G.min())
                bst[sel] = np.minimum(bst[sel], (G / np.sqrt(gX[sel][:, None] * gY[:, q][None, :])).min(1))
        dmin_all = min(dmin_all, gX.min())
        for (g, k, n), v in zip(allx, bst):
            tc, tl = g; r = np.pi / (2 * nT0 * 2 ** tl)
            if np.log(v) - loss(n, Ny, r) >= np.log(rho_goal):
                records.append({'t': [tc, tl], 'x': list(k), 'Nx': n, 'Ny': Ny, 'rho': float(v)})
            else: newfail.append(((tc, tl), k, n))
        log_res(f'level {lev}: {len(groups)} theta-groups, {len(allx)} x-cells, {len(newfail)} still failing')
        fail = newfail
    cert = {'constants': C, 'rho_goal': rho_goal, 'N0x': N0x, 'N0y': N0y, 'nT0': nT0, 'gmin': gmin_all, 'dmin': dmin_all,
            'failing': [[list(t), list(k), n] for t, k, n in fail], 'records': records,
            'cubature': 'Hopf 33x33x9 (degree 32)', 'S0': S0}
    json.dump(cert, open('p4_certificate.json', 'w'))
    print(f'records {len(records)}, failing {len(fail)}, gmin {gmin_all:.4e}, diag min {dmin_all:.4e}')
    log_res('end')
