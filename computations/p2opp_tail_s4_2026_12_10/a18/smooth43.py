"""A43 sec. 3: smooth-vs-cut check at the pi/16 midpoints where the kept mode count jumps (j = 1, 3, 9: m_modes 144 -> 145 -> 152).
G'_smooth(t0) = kreal(P_V Phi D M_full(t0) D Phi^*), M_full = c P_0 - R with NO 1e-7 mode cut and NO tau shift (deriv39.py Gfull, A39 sec. 2b; C^infinity in t0
while the Perron gap stays open), from the already-built texb blocks /tmp/ym35/grid16/t<j>; compared with the certified cut family G'_cut = /tmp/ym35/grid16/G<j>.bin.
Reports ||G'_smooth - G'_cut||_op (A39 value at pi/4: 1.15e-8) and lmin(G'_smooth + L_j) with the certified A42 witness (Weyl: |shift| <= the op norm).  NUMERIC (float).
usage: smooth43.py [j ...] -> smooth43.json.  Scratch: none written."""
import numpy as np, sys, os, json, time, resource, gc
HERE = os.path.dirname(os.path.abspath(__file__)); t00 = time.time()
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01'); import blocks as BL
sys.path.insert(0, '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'); from common import phis_q
sys.path.insert(0, HERE); os.environ.setdefault('DATA25', os.path.join(HERE, 'data27', 'kc00')); os.environ.setdefault('BTAG', 'kc00')
from common25 import dd, kreal, n, res
c = 0.715; keys = BL.keys; d = 14; b00 = keys.index((0, 0)); nb = len(keys)
JS = [int(x) for x in sys.argv[1:]] or [1, 3, 9]
def rdr(D, row=1):
    off = np.load(os.path.join(D, 'texb_SP4_off.npy')); tot = int(off[-1]); f = open(os.path.join(D, 'texb_SP4.bin'), 'rb')
    def g(b):
        m = len(BL.BLK[keys[b]]); f.seek((row * tot + int(off[b])) * 16); A = np.frombuffer(f.read(m * m * 16), np.complex128).reshape(m, m).copy(); return 0.5 * (A + A.conj().T)
    return g
S0 = int(np.load('/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02/results/k3/ex9149/X.npz')['S0'])
ph = phis_q(np.array([1.0, 0, 0, 0]))[0]; kh = BL.kh
def Xmap(b):
    I = BL.BLK[keys[b]]; A4 = np.array(np.unravel_index(I, (d,) * 4)); rest = [a for a in range(4) if a != S0]
    return np.ravel_multi_index(A4[rest], (d,) * 3), ph[A4[S0]] * kh[I]
def op(A): e = np.linalg.eigvalsh(A); return float(max(abs(e[0]), abs(e[-1])))
def toG(H):
    Hr = np.ascontiguousarray(H.real); Hi = np.ascontiguousarray(H.imag); Hr = 0.5 * (Hr + Hr.T); Hi = 0.5 * (Hi - Hi.T)
    Gr = dd.PVfull(Hr); del Hr; Gi = dd.PVfull(Hi); del Hi; G, lk = kreal(Gr, Gi); del Gr, Gi; return 0.5 * (G + G.T), lk
def f7(x): return np.abs(x) ** 7
def Gfull(D):
    T = rdr(D); l0 = float(np.linalg.eigvalsh(T(b00))[-1]); H = np.zeros((n, n), complex); l1 = -np.inf
    for b in range(nb):
        lb, Vb = np.linalg.eigh(T(b)); w = -f7(lb) / l0 ** 7
        if b == b00: w[-1] = c; l1 = max(l1, float(lb[-2]))
        else: l1 = max(l1, float(np.abs(lb).max()))
        Mb = (Vb * w) @ Vb.conj().T; del Vb, lb; rows, vals = Xmap(b)
        np.add.at(H, (rows[:, None], rows[None, :]), vals[:, None] * Mb * vals.conj()[None, :]); del Mb
    G, lk = toG(H); del H; gc.collect(); return G, l0, l1, lk
out = dict(c=c, psi=np.pi / 2, A39_pi4_value=1.1508771037409702e-08, points={})
for j in JS:
    t = time.time(); G, l0, l1, lk = Gfull(f'/tmp/ym35/grid16/t{j}'); B = json.load(open(os.path.join(HERE, f'build25_g16j{j}.json')))
    Gc = np.fromfile(f'/tmp/ym35/grid16/G{j}.bin').reshape(n, n); Dg = G - Gc; o = dict(t0=j * np.pi / 16, m_modes_cut=B['m_modes'], tau=B['tau'], lam0=l0, lam0_build=B['lam0'],
        max_nonperron_abs_over_lam0=l1 / l0, K_leak=lk, smooth_minus_cut_op=op(Dg), smooth_minus_cut_fro=float(np.linalg.norm(Dg)), Gcut_op=op(Gc)); del Dg, Gc
    L = np.fromfile(f'/tmp/ym35/node42/j{j}/L.bin').reshape(n, n); G += L; del L; G = 0.5 * (G + G.T); o['lmin_smooth_plus_L'] = float(np.linalg.eigvalsh(G)[0]); del G; gc.collect()
    o['lmin_cut_plus_L'] = json.load(open(os.path.join(HERE, f'node42_j{j}.json')))['recheck']['lmin_full']; o['wall_s'] = time.time() - t
    out['points'][j] = o; print('PT', j, json.dumps(o), flush=True); res(f'j{j}')
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'smooth43.json'), 'w'), indent=1); print('DONE', flush=True); res('end')
