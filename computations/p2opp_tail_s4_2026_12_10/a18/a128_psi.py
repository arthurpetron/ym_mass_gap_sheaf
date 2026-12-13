"""A128 (a128_psi.py): exact psi-structure of G'_poly(t0, t1, psi).  Code path (a125_dft2d.node / build25.Gk): psi enters ONLY through
ph(psi) = phis_q((sin psi, 0, cos psi, 0)) on the S0 leg (y = kh[I] * ph[ix_S0]); T_b(t), P0, s0, F_b are psi-free; P_V, K-real Q, E are psi-free.
Checks: (1) trig degree of ph(psi) (FFT on 64 points), sum |ph|^2; (2) S2(psi) = max_b,row sum |kh ph|^2 sup over psi (N = 4096 grid + Bernstein, degree 4);
(3) psi-Fourier norms of the build25 k01 cache C0..C8 (period pi -> odd modes vanish).  rigorous* (float64).  U(1)-false."""
import numpy as np, sys, os, json, math
H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H); HERE = os.path.dirname(os.path.abspath(__file__))
argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']
from famsdp import phis_q
import kern as KM
sys.argv = argv
d = 14; n = 2744; PI = math.pi; out = {}
def ph(p): return phis_q(np.array([math.sin(p), 0, math.cos(p), 0]))[0]
J = 64; ps = 2 * PI * np.arange(J) / J; Ph = np.array([ph(p) for p in ps]); F = np.fft.fft(Ph, axis=0) / J
fr = np.fft.fftfreq(J, 1 / J).astype(int); amp = np.abs(F).max(axis=1)
out['ph_freq_absmax'] = {int(f): float(a) for f, a in zip(fr, amp) if abs(f) <= 4}; out['ph_freq_max_beyond2'] = float(amp[np.abs(fr) > 2].max())
out['ph_per_entry_degree'] = [int(np.abs(fr[np.abs(F[:, a]) > 1e-12]).max()) for a in range(d)]
sq = (np.abs(Ph) ** 2).sum(1); out['sum_ph2_min_max'] = [float(sq.min()), float(sq.max())]
S0i = int(np.load(os.path.join(H, 'results/k3/ex9149/X.npz'))['S0']); rem = [a for a in range(4) if a != S0i]
Cmat = np.zeros((n, d))
for key in KM.keys:
    I = KM.BLK[key]; ix = np.array(np.unravel_index(I, (d,) * 4)); row = np.ravel_multi_index(ix[rem], (d, d, d))
    np.add.at(Cmat, (row, ix[S0i]), np.abs(KM.kh[I]) ** 2)
NG = 4096; best = 0.0; arg = None
for p in 2 * PI * np.arange(NG) / NG:
    v = float((Cmat @ (np.abs(ph(p)) ** 2)).max())
    if v > best: best, arg = v, p
dg = 4; fac = 1 / (1 - PI * dg / NG)
s2pi2 = float((Cmat @ (np.abs(ph(PI / 2)) ** 2)).max())
out['S2'] = dict(at_pi2=s2pi2, grid_max=best, argmax=arg, sup_ub=best * fac, bernstein_factor=fac, ratio_sup_over_pi2=best * fac / s2pi2)
out['S2_A123_pi2'] = json.load(open(os.path.join(HERE, 'a123_M_rho24.json')))['S2']
MJ = json.load(open(os.path.join(HERE, 'a125_M.json'))); tau = (1e-7 + 1e-8) * 285.7400595219444
def walk(o, path=''):
    if isinstance(o, dict):
        for k, v in o.items(): yield from walk(v, path + '/' + str(k))
    elif isinstance(o, (int, float)) and path.endswith('/M'): yield path, o
Ms = dict(walk(MJ)); out['A125_M'] = Ms
r = out['S2']['ratio_sup_over_pi2']; out['M_uniform_psi'] = {k: (v - tau / math.sqrt(n)) * max(r, 1.0) + tau / math.sqrt(n) for k, v in Ms.items()}
K = '/tmp/ym35/a112/k01'
if os.path.exists(f'{K}/C0.bin'):
    nm = []
    for k in range(9): A = np.fromfile(f'{K}/C{k}.bin').reshape(n, n); nm.append(float(np.linalg.norm(A))); del A
    out['k01_psi_fourier_fro'] = dict(zip(['A0', 'cos1', 'cos2', 'cos3', 'cos4', 'sin1', 'sin2', 'sin3', 'sin4'], nm))
    b = json.load(open(os.path.join(HERE, 'build25_a112_01.json'))); out['k01_alias_m5_8'] = b.get('alias_fro_m5_8_cos_sin'); out['k01_offgrid_recon_rel'] = b.get('offgrid_recon_rel')
json.dump(out, open(os.path.join(HERE, 'a128_psi.json'), 'w'), indent=1); print(json.dumps(out, indent=1))
