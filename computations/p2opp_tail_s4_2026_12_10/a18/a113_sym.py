"""A113 (a113_sym.py): search for an explicit conjugation implementing psi -> -psi or psi -> pi - psi on G'(t0, t1, psi) at the generic off-edge point (3pi/4, pi/64) (A112 build k01).
Pinned link q(psi) = sin psi + j cos psi: q(pi - psi) = q(psi)^{-1} and q(-psi) = -q(psi)^{-1}.  Candidates, in the complex tensor basis (U_K G' U_K^*, as sym28.py):
U = (u1 (x) u2 (x) u3) o Pi_perm (o complex conjugation, i.e. G -> conj(G)), with u_i the 14-dim action of a link map q -> s a q^e b (a, b in {1, i, j, k}, e = +-1, s = +-1; 64 maps).
Stage 1: same map on the three free links, all 6 factor permutations, conj on/off, both sigma (1536 tests).  Stage 2: independent maps per link from a 16-map subset, identity permutation,
conj on/off, sigma = pi - psi only (1 probe).  Test: relative probe defect ||G(sigma psi0) v - U G(psi0) U^* v|| / ||G(sigma psi0) v||, psi0 = pi/3, 2 random complex probes; best re-checked at psi0 = 1.1, 2.3 with 4 probes.
NUMERIC search.  U(1)-false."""
import numpy as np, sys, os, json, resource, itertools, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'); sys.path.insert(0, HERE)
os.environ['DATA25'] = '/tmp/ym35/a112/k01'; os.environ['BTAG'] = 'a112_01'
from common25 import Q, npl, n
argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']; from common import phis_q; sys.argv = argv
d = 14; t00 = time.time(); D = os.environ['DATA25']; PI = np.pi
def qmul(a, b):
    a0, a1, a2, a3 = np.moveaxis(a, -1, 0); b0, b1, b2, b3 = np.moveaxis(b, -1, 0)
    return np.stack([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0], -1)
inv = lambda q: q * np.array([1, -1, -1, -1.])
rng = np.random.default_rng(5); qs = rng.normal(size=(400, 4)); qs /= np.linalg.norm(qs, axis=1)[:, None]; Pq = phis_q(qs)
U4 = {'1': np.array([1., 0, 0, 0]), 'i': np.array([0, 1., 0, 0]), 'j': np.array([0, 0, 1., 0]), 'k': np.array([0, 0, 0, 1.])}
maps = {}; fiterr = 0.0
for sgn in (1, -1):
    for e in (1, -1):
        for a in U4:
            for b in U4:
                A = np.broadcast_to(U4[a], qs.shape); B = np.broadcast_to(U4[b], qs.shape)
                f = lambda q, A=A, B=B, e=e, sgn=sgn: sgn * qmul(qmul(A, q if e == 1 else inv(q)), B)
                Mt, *_ = np.linalg.lstsq(Pq, phis_q(f(qs)), rcond=None); fiterr = max(fiterr, float(np.abs(Pq @ Mt - phis_q(f(qs))).max()))
                maps[f"{'-' if sgn < 0 else '+'}{a}q{'' if e == 1 else '^-1'}{b}"] = Mt.T
def coefs(p): return [1.0] + [np.cos(m * p) for m in range(1, 5)] + [np.sin(m * p) for m in range(1, 5)]
def Gpk(p):
    w = coefs(p); F = np.zeros((n, n))
    for k in range(9): F += w[k] * np.fromfile(os.path.join(D, f'C{k}.bin'), dtype=np.float64).reshape(n, n)
    return 0.5 * (F + F.T)
QT = np.ascontiguousarray(Q.T)
def rmv(M, v): return M @ v.real + 1j * (M @ v.imag)
def mv(Gk, v, conj=False):
    if conj: return np.conj(mv(Gk, np.conj(v)))
    w = rmv(QT, v); w[npl:] *= -1j; w = rmv(Gk, w); w[npl:] *= 1j; return rmv(Q, w)
def apply3(us, v, perm=(0, 1, 2), inverse=False):
    T = v.reshape(d, d, d)
    if not inverse:
        T = np.transpose(T, perm); T = np.einsum('ia,ajk->ijk', us[0], T); T = np.einsum('jb,ibk->ijk', us[1], T); T = np.einsum('kc,ijc->ijk', us[2], T); return T.reshape(-1)
    T = np.einsum('ia,ajk->ijk', us[0].conj().T, T); T = np.einsum('jb,ibk->ijk', us[1].conj().T, T); T = np.einsum('kc,ijc->ijk', us[2].conj().T, T)
    return np.transpose(T, np.argsort(perm)).reshape(-1)
def test(us, perm, conj, Gs, refs, vs):
    e = 0.0
    for v, ref in zip(vs, refs):
        w = apply3(us, mv(Gs, apply3(us, v, perm, inverse=True), conj), perm); e = max(e, float(np.linalg.norm(w - ref) / np.linalg.norm(ref)))
    return e
p0 = PI / 3; SIG = {'-psi': -p0, 'pi-psi': PI - p0}; Gs = Gpk(p0); vs = [rng.normal(size=n) + 1j * rng.normal(size=n) for _ in range(2)]
Gt_ = {nm: Gpk(x) for nm, x in SIG.items()}; refs = {nm: [mv(G, v) for v in vs] for nm, G in Gt_.items()}
out = dict(psi0=p0, n_maps=len(maps), map_fit_err_max=fiterr, unitary_defect_max=float(max(np.abs(u.conj().T @ u - np.eye(d)).max() for u in maps.values())))
res = []
for nm in SIG:
    for mk, u in maps.items():
        for perm in itertools.permutations(range(3)):
            for conj in (False, True): res.append((test([u, u, u], perm, conj, Gs, refs[nm], vs), nm, (mk, mk, mk), perm, conj))
res.sort(key=lambda x: x[0]); out['stage1_tests'] = len(res); out['stage1_best10'] = [[r[0], r[1], '|'.join(r[2]), list(r[3]), r[4]] for r in res[:10]]; print('stage1', out['stage1_best10'][:5], time.time() - t00, flush=True)
sub = [k for k in maps if k[0] == '+' and (k[1:] in ('1q1', '1q^-11') or (k[1] == '1' and k[-1] != '1') or (k[1] != '1' and k[-1] == '1') or (k[1] == k[-1] and k[1] != '1'))][:16]
res2 = []
for nm in ['pi-psi']:   # -psi is equivalent within the class: compose with the central map q -> -q (U'(pi)), which is in the map set
    for combo in itertools.product(sub, repeat=3):
        for conj in (False, True): res2.append((test([maps[c] for c in combo], (0, 1, 2), conj, Gs, refs[nm][:1], vs[:1]), nm, combo, (0, 1, 2), conj))
res2.sort(key=lambda x: x[0]); out['stage2_subset'] = sub; out['stage2_tests'] = len(res2); out['stage2_best10'] = [[r[0], r[1], '|'.join(r[2]), list(r[3]), r[4]] for r in res2[:10]]; print('stage2', out['stage2_best10'][:5], time.time() - t00, flush=True)
best = min(res + res2, key=lambda x: x[0]); chk = []
vs4 = [rng.normal(size=n) + 1j * rng.normal(size=n) for _ in range(4)]
for pp in (1.1, 2.3):
    sg = -pp if best[1] == '-psi' else PI - pp; G1 = Gpk(pp); G2 = Gpk(sg)
    chk.append(dict(psi0=pp, defect=test([maps[c] for c in best[2]], best[3], best[4], G1, [mv(G2, v) for v in vs4], vs4))); del G1, G2
out['best'] = dict(defect=best[0], sigma=best[1], maps=list(best[2]), perm=list(best[3]), conj=best[4], recheck=chk)
out['identity_defect'] = {nm: test([np.eye(d)] * 3, (0, 1, 2), False, Gs, refs[nm], vs) for nm in SIG}
out['found'] = bool(best[0] < 1e-12 and all(c['defect'] < 1e-12 for c in chk)); print('best', out['best'], out['identity_defect'], flush=True)
ru = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=ru.ru_utime, maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'a113_sym.json'), 'w'), indent=1); print('DONE', flush=True)
