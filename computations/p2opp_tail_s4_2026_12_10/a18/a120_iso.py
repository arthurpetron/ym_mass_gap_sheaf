"""A120 (a120_iso.py): RIGOROUS* (float64) complex Perron isolation of T_00 along one complex coordinate (the one the Even-Symmetrized Cauchy
lemma of A117 needs for d_j^2):  z_j in the stadium {x + w : x in C1-range_j, |w| <= R},  other coordinate REAL in its C1-range.
Exact representation T_00(z) = sum_k e^{ik.z} T_k (85 frequencies, a120_tk; no crude tail).  Per sub-cell (disc |z_j - zc| <= r, real |t_o - tc| <= h):
 A = T(zc); right Perron vector v (power iteration), Q = 1 - vv^*;  a00 = v^*Av, f = QAv, g = QA^*v, lq = lam_max(Q Herm(A) Q) (eigvalsh).
 In the basis (v, Q): A = A_tri + f v^*, A_tri block upper triangular; spec(A_QQ) in W(A_QQ) in {Re <= lq}.  For Re zeta = c in (lq, Re a00):
 ||(zeta - A_tri)^-1|| <= 1/al + 1/be + ||g||/(al be), al = Re a00 - c, be = c - lq.  Local drift (Fourier):
 eps = sum_k ||T_k|| e^{-k_j Im zc} (e^{|k_j| r + |k_o| h} - 1).  If ||f|| + eps < 1/bound, no eigenvalue of T(z) on Re zeta = c on the sub-cell.
 With exactly one eigenvalue right of the line at the real centre (Perron, lam0 = 1.756, lam1 = 0.805) and connectedness of the stadium x interval
 (nested half-planes agree on overlaps), the Riesz projector P0(z) and s0 = lam0(z)^7 (Re lam0 > c > 0) are holomorphic on the whole region.
 Conjugate symmetry (other coordinate real): T(conj z) = T(z)^*, so only Im z_j >= 0 is checked.  Adaptive 2x2 refinement of failed cells.  U(1)-false."""
import numpy as np, os, sys, json, math, time, resource, scipy.linalg as sl
HERE = os.path.dirname(os.path.abspath(__file__)); t00 = time.time(); TK = '/tmp/ym35/a120/Tk'
J = int(sys.argv[1]); R = float(eval(sys.argv[2])); NM = sys.argv[3]; WALL = float(sys.argv[4]) if len(sys.argv) > 4 else 1e9
P = json.load(open(os.path.join(HERE, 'a120_tk.json'))); n = P['size']
Ks = [tuple(int(x) for x in k.split(',')) for k in P['normT_k']]; nrm = {tuple(int(x) for x in k.split(',')): v for k, v in P['normT_k'].items()}
MM = {k: os.path.join(TK, f'T_{k[0]}_{k[1]}.bin') for k in Ks}
c = [3 * math.pi / 4 + math.pi / 128, math.pi / 128]; hw = math.pi / 128; O = 1 - J
def Tof(z):
    A = np.zeros((n, n), complex)
    for k in Ks:
        X = np.fromfile(MM[k], dtype=np.complex128).reshape(n, n); ph = np.exp(1j * (k[0] * z[0] + k[1] * z[1])); A += ph * X
        if k != (0, 0): A += np.exp(-1j * (k[0] * z[0] + k[1] * z[1])) * X.conj().T
    return A
def eps(yc, r, h):
    s = 0.0
    for k, v in nrm.items():
        for kk in ((k,) if k == (0, 0) else (k, (-k[0], -k[1]))):
            s += v * math.exp(-kk[J] * yc) * (math.exp(abs(kk[J]) * r + abs(kk[O]) * h) - 1)
    return s
vprev = None
def cert(zj, to, r, h):
    global vprev
    z = [0j, 0j]; z[J] = zj; z[O] = to; A = Tof(z)
    v = vprev if vprev is not None else np.ones(n, complex)
    for it in range(80):
        u = A @ v; lam = np.vdot(v, u); v = u / np.linalg.norm(u)
    vprev = v; Av = A @ v; a00 = np.vdot(v, Av); f = Av - a00 * v; Ahv = A.conj().T @ v; g = Ahv - np.vdot(v, Ahv) * v
    H = 0.5 * (A + A.conj().T); del A; Hv = H @ v; H -= np.outer(Hv, v.conj()); H -= np.outer(v, v.conj() @ H)   # Q H Q (+ v-direction -> 0 + O(1e-16))
    H = 0.5 * (H + H.conj().T); lq = float(sl.eigvalsh(H, subset_by_index=[n - 1, n - 1])[0]); del H
    nf, ng = float(np.linalg.norm(f)), float(np.linalg.norm(g)); e = eps(abs(zj.imag), r, h); best = (-1e9, None)
    for cc in np.linspace(lq, a00.real, 202)[1:-1]:
        al, be = a00.real - cc, cc - lq; m = 1 / (1 / al + 1 / be + ng / (al * be)) - nf - e
        if m > best[0]: best = (m, float(cc))
    return dict(z=[float(zj.real), float(zj.imag)], to=to, r=r, h=h, a00=[float(a00.real), float(a00.imag)], lq=lq, nf=nf, ng=ng, eps=e, margin=float(best[0]), c=best[1], ok=bool(best[0] > 0))
# initial cover: squares of side s in the z_j plane (Im >= 0) meeting the stadium; other coordinate: NT real cells of half-width h
s = float(eval(sys.argv[5])) if len(sys.argv) > 5 else R / 8; NT = int(sys.argv[6]) if len(sys.argv) > 6 else 1; h = hw / NT
def meets(xc, yc, half):   # square [xc+-half] x [yc+-half] meets stadium (distance from segment [c-hw, c+hw] on the real axis <= R)
    dx = max(abs(xc - c[J]) - hw - half, 0); dy = max(abs(yc) - half, 0) if abs(yc) > half else 0; return math.hypot(dx, dy) <= R
cells = []; nx = int(math.ceil((hw + R) / s)); ny = int(math.ceil(R / s))
for ix in range(-nx, nx):
    for iy in range(0, ny):
        xc, yc = c[J] + (ix + 0.5) * s, (iy + 0.5) * s
        if meets(xc, yc, s / 2):
            for it in range(NT): cells.append((xc, yc, s, c[O] - hw + (2 * it + 1) * h, h))
out = []; todo = cells[:]; nfail = 0; done = True
print('cells', len(cells), 'eps0', eps(R, s / math.sqrt(2), h), flush=True)
while todo:
    if time.time() - t00 > WALL: done = False; break
    xc, yc, sz, tc, hh = todo.pop(0); rr = cert(complex(xc, yc), tc, sz / math.sqrt(2), hh); out.append(rr)
    if not rr['ok']:
        nfail += 1
        if sz > s / 4.1:
            for ax in (-1, 1):
                for ay in (-1, 1):
                    x2, y2 = xc + ax * sz / 4, yc + ay * sz / 4
                    if meets(x2, y2, sz / 4) and y2 > -sz / 4: todo.insert(0, (x2, y2, sz / 2, tc, hh))
        else: done = False; print('FAIL at min size', rr, flush=True)
    if len(out) % 10 == 0: print(len(out), len(todo), round(time.time() - t00), 'min margin', min(o['margin'] for o in out if o['ok']) if any(o['ok'] for o in out) else None, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024, flush=True)
oks = [o for o in out if o['ok']]
res = dict(direction=J, R=R, name=NM, init_side=s, n_t_other=NT, h_other=h, n_initial=len(cells), n_evaluated=len(out), n_refined_fail=nfail, remaining=len(todo),
           certified=done and not todo, min_margin=min(o['margin'] for o in oks) if oks else None, min_Re_a00=min(o['a00'][0] for o in oks) if oks else None,
           max_lq=max(o['lq'] for o in oks) if oks else None, min_c=min(o['c'] for o in oks) if oks else None, max_eps=max(o['eps'] for o in oks) if oks else None,
           max_nf=max(o['nf'] for o in oks) if oks else None, max_ng=max(o['ng'] for o in oks) if oks else None, max_abs_lam_ok=max(math.hypot(*o['a00']) for o in oks) if oks else None)
ru = resource.getrusage(resource.RUSAGE_SELF); res.update(maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(dict(summary=res, cells=out), open(os.path.join(HERE, f'a120_iso_{NM}.json'), 'w'), indent=0); print(json.dumps(res), 'DONE', flush=True)
