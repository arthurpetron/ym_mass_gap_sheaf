"""A119 (a119_perron.py): EXACT Fourier coefficients T_k of the Perron charge block (0,0) of the ex model, T(t) = sum_k e^{i k.t} T_k,
T_k = kh (M_k + M_{-k}^*)/2 kh, M_k = R01 R12 R23 Rtw_k (texb22.Mex_block with Ptw replaced by its charge-difference-k part Ptw_k).
Computed for all k with ||Ptw_k|| >= 1e-3 (41 of 85); the remaining k are bounded crudely by C ||Ptw_k|| (a119_norms.json, C = khmax^2 ||P01|| ||P12|| ||P23||).
Gives rigorous* (float64 2-norms):  sup_{|w_j|<=R} ||T_00(t*+w) - T_00(t*)|| <= sum_k (e^{|k0|R+|k1|R}-1) ||T_k||  (+ crude tail),
the real-cell drift bound sum_k (|k0|+|k1|) (pi/128) ||T_k|| from the centre, and Perron isolation (Bauer-Fike for the Hermitian T(t*)) when the bound < gap/2.
Also checks sum_k e^{ik.t*} T_k == T(t*) (texb22 assembly).  U(1)-false."""
import numpy as np, os, json, math, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); t00 = time.time()
src = open(os.path.join(HERE, 'texb22.py')).read().split("if __name__ == '__main__':")[0]
os.environ['A18DATA'] = '/tmp/ym35/a119'
c0, c1 = 3 * math.pi / 4 + math.pi / 128, math.pi / 128
os.environ['TA'] = repr(c0 - math.pi / 2); os.environ['TB'] = repr(c1 - math.pi / 2)
g = dict(__name__='a119p', __file__=os.path.join(HERE, 'texb22.py')); exec(src, g)
d, D, T, w, Ym, fcoef = g['d'], g['D'], g['T'], g['w'], g['Ym'], g['fcoef']; BL = g['BL']
Pk = {}
for tt in range(T + 1):
    ct = fcoef(tt, w)
    for a in range(tt + 1):
        for b in range(tt + 1):
            A = Ym(tt, a, b); k = (2 * a - tt, 2 * b - tt); Pk[k] = Pk.get(k, 0) + ct * np.kron(A[:D, :d], A.T[:D, :d])
nk = {k: float(np.linalg.norm(M, 2)) for k, M in Pk.items()}; big = sorted([k for k in nk if nk[k] >= 1e-3])
key = (0, 0); ops0 = g['OPS'][0]
I, Mc, _, _ = g['Mex_block'](key); kh = BL.kh[I]; Tc = kh[:, None] * (0.5 * (Mc + Mc.conj().T)) * kh[None, :]; ev = np.linalg.eigvalsh(Tc)
print('centre built', len(I), round(time.time() - t00, 1), 'lam0', ev[-1], 'lam1', ev[-2], 'lammin', ev[0], flush=True)
def Mof(k):
    g['OPS'][0] = (ops0[0], ops0[1], Pk[k], ops0[3]); return g['Mex_block'](key)[1]
Tk = {}; recon = np.zeros_like(Mc)
for k in big:
    if k in Tk: continue
    km = (-k[0], -k[1]); A = Mof(k); B = A if km == k else Mof(km)
    recon += np.exp(1j * (k[0] * c0 + k[1] * c1)) * A
    if km != k: recon += np.exp(1j * (km[0] * c0 + km[1] * c1)) * B
    X = kh[:, None] * (0.5 * (A + B.conj().T)) * kh[None, :]; Tk[k] = float(np.linalg.norm(X, 2)); Tk[km] = Tk[k]; del A, B, X
    print('k', k, Tk[k], round(time.time() - t00, 1), resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024, flush=True)
g['OPS'][0] = ops0
recon_err_vs_centre = float(np.linalg.norm(recon - Mc, 2)); del recon
nC = json.load(open(os.path.join(HERE, 'a119_norms.json')))['C']; small = [k for k in nk if k not in Tk]
def tail(f): return nC * sum(nk[k] * f(k) for k in small)
gap = float(ev[-1] - ev[-2]); res = dict(centre=[c0, c1], block=str(key), size=len(I), lam0=float(ev[-1]), lam1=float(ev[-2]), lam_min=float(ev[0]), gap=gap,
    n_big=len(big), recon_err_big_only_vs_centre=recon_err_vs_centre, crude_C=nC, normT_k={str(k): v for k, v in sorted(Tk.items())})
dr = sum((abs(k[0]) + abs(k[1])) * v for k, v in Tk.items()) * math.pi / 128 + tail(lambda k: (abs(k[0]) + abs(k[1])) * math.pi / 128)
res['real_cell_drift_bound'] = dr; res['real_cell_lammin_lower'] = float(ev[0]) - dr
eps = {}
for nm, R in (('pi/64', math.pi / 64), ('pi/32', math.pi / 32), ('3pi/64', 3 * math.pi / 64), ('pi/16', math.pi / 16), ('3pi/32', 3 * math.pi / 32), ('pi/8', math.pi / 8)):
    f = lambda k: math.exp((abs(k[0]) + abs(k[1])) * R) - 1; e = sum(f(k) * v for k, v in Tk.items()) + tail(f)
    eps[nm] = dict(eps=e, perron_isolated=e < gap / 2)
res['polydisc_eps'] = eps
ru = resource.getrusage(resource.RUSAGE_SELF); res.update(maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(res, open(os.path.join(HERE, 'a119_perron.json'), 'w'), indent=1); print(json.dumps(res), 'DONE', flush=True)
