"""A72 Goal 2: direct random-Hermitian-Z test of the linear-map identity L_psi[Pi4 Z Pi4^T] = U_X L_psi[Z] U_X^T (numeric (float), U(1)-false).
Pi4 = (x)_{4 links} single-link X: (s,a,b) -> (s,b,a) with sign eps_l(s,a,b) in {1, (-1)^(a+b)}; Z block-diagonal in the collective charges (Q_L,Q_R),
Pi4 maps block (Q_L,Q_R) -> (Q_R,Q_L).  U_X = A70 K-real signed rest-link swap (/tmp/ym35/a70/UX.bin).  Tests all 2^2 sign choices
(rest links signed/unsigned x psi-link S0 signed/unsigned) at psi = 0, 0.4321, pi/2, 2.0 and two random Z."""
import sys, os, math, json, time
os.environ['DATA25'] = '/tmp/ym35/a55/kp1'; os.environ['BTAG'] = 'a55p1'
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a62_common import *
sys.path.insert(0, '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'); from common import phis_q
import common25 as C25
n = C25.n; dq = 14; t00 = time.time(); nb = len(keys)
S0 = int(np.load('/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02/results/k3/ex9149/X.npz')['S0']); kh = BL.kh
idx = [tuple(int(x) for x in t) for t in BL.idx]; pos = {t: i for i, t in enumerate(idx)}; p1 = np.array([pos[(s, b, a)] for s, a, b in idx])
e1 = np.array([(-1.0) ** (a + b) for (s, a, b) in idx])
A4s = []; rowof = []
for b in range(nb):
    I = BL.BLK[keys[b]]; A4 = np.array(np.unravel_index(I, (dq,) * 4)); rest = [a for a in range(4) if a != S0]
    A4s.append((np.ravel_multi_index(A4[rest], (dq,) * 3), A4[S0], kh[I], A4, I))
kix = {tuple(k): b for b, k in enumerate(keys)}
def Lpsi(Zs, psi):
    ph = phis_q(np.array([np.sin(psi), 0, np.cos(psi), 0]))[0]; H = np.zeros((n, n), complex)
    for b in range(nb):
        ro, s0, khb = A4s[b][:3]; va = ph[s0] * khb; Zb = Zs(b)
        np.add.at(H, (ro[:, None], ro[None, :]), va[:, None] * (0.5 * (Zb + Zb.conj().T)) * va.conj()[None, :])
    Hr = np.ascontiguousarray(H.real); Hi = np.ascontiguousarray(H.imag); Hr = 0.5 * (Hr + Hr.T); Hi = 0.5 * (Hi - Hi.T); del H
    Gr = C25.dd.PVfull(Hr); Gi = C25.dd.PVfull(Hi); G, lk = C25.kreal(Gr, Gi); return 0.5 * (G + G.T)
inv = {}
for b in range(nb): inv[kix[(int(keys[b][1]), int(keys[b][0]))]] = b
def Pi4(Zs, sr, s0s):
    def get(b2):
        b = inv[b2]; A4, I = A4s[b][3], A4s[b][4]; A4p = p1[A4]; sg = np.ones(len(I))
        for l in range(4):
            if (l == S0 and s0s) or (l != S0 and sr): sg = sg * e1[A4[l]]
        Ip = np.ravel_multi_index(A4p, (dq,) * 4); k2 = tuple(int(x) for x in (keys[b][1], keys[b][0])); b2 = kix[k2]
        I2 = BL.BLK[keys[b2]]; loc = {int(v): i for i, v in enumerate(I2)}; j = np.array([loc[int(v)] for v in Ip])
        X = np.zeros((len(I2), len(I2)), complex); X[np.ix_(j, j)] = sg[:, None] * Zs(b) * sg[None, :]; return X
    return get
UX = np.fromfile('/tmp/ym35/a70/UX.bin').reshape(n, n); rng = np.random.default_rng(72); res = []
def opn(X): e = np.linalg.eigvalsh(X); return float(max(abs(e[0]), abs(e[-1])))
for trial in range(2):
    def Zs(b, tr=trial):
        g = np.random.default_rng(1000 * tr + b); m = sizes[b]; X = g.standard_normal((m, m)) + 1j * g.standard_normal((m, m)); return 0.5 * (X + X.conj().T)
    for sr, s0s in ((1, 0), (1, 1), (0, 0), (0, 1)):
        ZP = Pi4(Zs, sr, s0s)
        for psi in (0.0, 0.4321, math.pi / 2, 2.0):
            G1 = Lpsi(Zs, psi); G2 = Lpsi(ZP, psi); X = UX @ G1 @ UX.T
            r = dict(trial=trial, rest_signed=sr, S0_signed=s0s, psi=psi, rel_op=opn(X - G2) / opn(G2), scale=opn(G2)); res.append(r); print(json.dumps(r), round(time.time() - t00, 1), flush=True)
            del G1, G2, X
            if sr == 0 and r['rel_op'] > 1e-3: break
best = {}
for r in res:
    k = (r['rest_signed'], r['S0_signed']); best[str(k)] = max(best.get(str(k), 0.0), r['rel_op'])
import resource
json.dump(dict(label='numeric (float)', U1='U(1)-false', S0=S0, results=res, max_rel_by_pattern=best, maxrss_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, wall_s=time.time() - t00), open(os.path.join(HERE, 'a72_symZ.json'), 'w'), indent=1)
print('DONE', json.dumps(best))
