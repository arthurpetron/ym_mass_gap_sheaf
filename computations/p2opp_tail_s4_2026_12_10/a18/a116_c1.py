"""A116 (a116_c1.py): C1 = [3pi/4, 3pi/4 + pi/64] x [0, pi/64] at psi = pi/2 (full K-real G', n = 2744) re-closed with CHOLESKY-CERTIFIED t0/t1 curvature block norms
sampled at ALL FOUR CORNERS (A110 2D Bilinear Schur-Decoupled Chord Lemma).  Four new builds (t0 = 3pi/4 - pi/64 at t1 = 0, pi/64; t1 = -pi/64 at t0 = 3pi/4, 3pi/4 + pi/64) give
centred second differences (step s = pi/64) of d0^2 G' and d1^2 G' at every corner; each FD matrix is projected into the common P/Q basis and its PP/PQ/QQ operator norms are
certified by the A115 Cholesky SPD lemma (rigorous* (float64) FOR THE FD MATRICES).  The sup over C1 of the TRUE second derivatives is NOT certified by finitely many samples
(no a-priori third/fourth-derivative bound in P/Q blocks; the twist enters through the kernel eigen-cut, so G' is not a finite trig polynomial in (t0, t1)): models
 (a) corner max, (b) corner max + 1/2 max adjacent-corner difference (Lipschitz envelope), both NUMERIC for the sup.  Corners: n00 (A110), N10, n01, n11 (A110).  U(1)-false."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from a116_lib import *
C = {'00': (f'{S0}/G_00.bin', f'{S0}/n00/L.bin', 1.0), '10': (f'{S0}/G_10.bin', N10, 1.0), '01': (f'{S0}/G_01.bin', f'{S0}/n01/L.bin', 1.0), '11': (f'{S0}/G_11.bin', f'{S0}/n11/L.bin', 1.0)}
out = dict(cell=[[3 * PI / 4, 3 * PI / 4 + s0], [0, s0]], psi=PI / 2, corners={k: v[:2] for k, v in C.items()}); lm = {}
for c in C:
    A = Acp(*C[c][:2]); lm[c] = float(sl.eigh(A, subset_by_index=[0, 0], eigvals_only=True, check_finite=False)[0]); del A; gc.collect()
out['corner_lmin'] = lm; mmin = min(lm.values()); print('lmin', lm, flush=True)
E, r = basis(C); out['rank'] = r; FR = [0.9, 0.95]; lam = {}
for c in C:
    At = E.T @ (Acp(*C[c][:2]) @ E); gc.collect()
    for f in FR:
        m = f * mmin; B = At[:r, :r] - m * np.eye(r)
        try: cf = sl.cho_factor(B, lower=True, check_finite=False)
        except np.linalg.LinAlgError: lam[f'{c}|{f}'] = None; continue
        X = sl.cho_solve(cf, At[:r, r:], check_finite=False); Sc = At[r:, r:] - m * np.eye(n - r) - At[:r, r:].T @ X; del X, cf, B
        lam[f'{c}|{f}'] = float(m + np.linalg.eigvalsh(0.5 * (Sc + Sc.T))[0]); del Sc
    del At; gc.collect()
out['Lambda'] = lam; print('Lambda', lam, round(time.time() - t00), mem(), flush=True)
G = dict(m10=f'{S6}/G_m10.bin', m11=f'{S6}/G_m11.bin', z0m1=f'{S6}/G_0m1.bin', o1m1=f'{S6}/G_1m1.bin', g00=f'{S0}/G_00.bin', g10=f'{S0}/G_10.bin', g01=f'{S0}/G_01.bin', g11=f'{S0}/G_11.bin',
         g20=f'{S1}/G_20.bin', g21=f'{S3}/G21.bin', g02=f'{S1}/G_02.bin', g12=f'{S1}/G_12.bin')
SAMP = {'d00': {'00': ('m10', 'g10', 'g00'), '10': ('g00', 'g20', 'g10'), '01': ('m11', 'g11', 'g01'), '11': ('g01', 'g21', 'g11')},
        'd11': {'00': ('z0m1', 'g01', 'g00'), '10': ('o1m1', 'g11', 'g10'), '01': ('g00', 'g02', 'g01'), '11': ('g10', 'g12', 'g11')}}
ADJ = [('00', '10'), ('01', '11'), ('00', '01'), ('10', '11')]; samp = {}; diff = {}
for d_, S in SAMP.items():
    H = {}
    for c, (a, b, cc) in S.items():
        X = proj(fd(G[a], G[b], G[cc]), E); H[c] = X; samp[f'{d_}|{c}'] = blk(X, r); print(d_, c, samp[f'{d_}|{c}'], round(time.time() - t00), mem(), flush=True)
    for a, b in ADJ: diff[f'{d_}|{a}-{b}'] = blk(H[a] - H[b], r)
    del H; gc.collect()
out['fd_samples_cert'] = samp; out['adjacent_differences_cert'] = diff
def sup(d_, b, env): return max(samp[f'{d_}|{c}'][b] for c in ('00', '10', '01', '11')) + (0.5 * max(diff[k][b] for k in diff if k.startswith(d_)) if env else 0.0)
def sur(m, Lam, e): return m - e['PP'] - e['PQ'] ** 2 / (Lam - m - e['QQ']) if Lam - m - e['QQ'] > 0 else -1.0
res = {}
for env in (False, True):
    for f in FR:
        ls = [lam[f'{c}|{f}'] for c in C]
        if any(x is None for x in ls): res[f'{env}|{f}'] = 'P-block not > m'; continue
        m = f * mmin; Lam = m + (1 - 1e-3) * min(x - m for x in ls); e = {b: s0 * s0 / 8 * (sup('d00', b, env) + sup('d11', b, env)) for b in ('PP', 'PQ', 'QQ')}
        res[f'{env}|{f}'] = dict(model='corner max + 1/2 adjacent diff' if env else 'corner max', m=m, Lam=Lam, E=e, surplus=sur(m, Lam, e), headroom=m / (m - sur(m, Lam, e)))
out['res'] = res; print(json.dumps(res), flush=True)
ok = {k: v for k, v in res.items() if isinstance(v, dict) and k.startswith('True')}
if ok:
    best = max(ok, key=lambda k: ok[k]['surplus']); m = ok[best]['m']; Lam = ok[best]['Lam']; Pr = E[:, :r]; ver = {}
    for c in C:
        Mx = Acp(*C[c][:2]); Mx -= Lam * np.eye(n); Mx += (Lam - m) * (Pr @ Pr.T); ver[c] = float(np.linalg.eigvalsh(Mx)[0]); del Mx; gc.collect()
    out['best'] = best; out['lmi_verify_min_eig'] = ver; print('verify', ver, flush=True)
finish(out, 'a116_c1.json')
