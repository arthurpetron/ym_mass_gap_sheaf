"""A120 (a120_tk.py): ALL 85 exact Fourier coefficients T_k of the Perron charge block (0,0) of the ex model,
T_00(z) = sum_k e^{i k.z} T_k (k = (2a-tt, 2b-tt), |k_j| <= 6, k0 = k1 mod 2), T_k = kh (M_k + M_{-k}^*)/2 kh, T_{-k} = T_k^*.
Stores the 43 coefficients with k > 0 (lexicographic, incl. k = 0) as raw complex128 in /tmp/ym35/a120/Tk (scratch, NOT committed) and their
2-norms (rigorous* float64) in a120_tk.json; checks sum_k e^{ik.t*} T_k == texb22 T_00(t*) (no crude tail any more).  U(1)-false."""
import numpy as np, os, json, math, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); t00 = time.time()
src = open(os.path.join(HERE, 'texb22.py')).read().split("if __name__ == '__main__':")[0]
OUT = '/tmp/ym35/a120/Tk'; os.makedirs(OUT, exist_ok=True); os.environ['A18DATA'] = '/tmp/ym35/a120'
c0, c1 = 3 * math.pi / 4 + math.pi / 128, math.pi / 128
os.environ['TA'] = repr(c0 - math.pi / 2); os.environ['TB'] = repr(c1 - math.pi / 2)
g = dict(__name__='a120t', __file__=os.path.join(HERE, 'texb22.py')); exec(src, g)
d, D, T, w, Ym, fcoef = g['d'], g['D'], g['T'], g['w'], g['Ym'], g['fcoef']; BL = g['BL']
Pk = {}
for tt in range(T + 1):
    ct = fcoef(tt, w)
    for a in range(tt + 1):
        for b in range(tt + 1):
            A = Ym(tt, a, b); k = (2 * a - tt, 2 * b - tt); Pk[k] = Pk.get(k, 0) + ct * np.kron(A[:D, :d], A.T[:D, :d])
key = (0, 0); ops0 = g['OPS'][0]
I, Mc, _, _ = g['Mex_block'](key); kh = BL.kh[I]; Tc = kh[:, None] * (0.5 * (Mc + Mc.conj().T)) * kh[None, :]; del Mc
ev = np.linalg.eigvalsh(Tc); print('centre', len(I), ev[-1], ev[-2], ev[0], flush=True)
def Mof(k):
    g['OPS'][0] = (ops0[0], ops0[1], Pk[k], ops0[3]); return g['Mex_block'](key)[1]
half = sorted(k for k in Pk if k > (-k[0], -k[1]) or k == (0, 0))
norms = {}; recon = np.zeros_like(Tc)
for k in half:
    km = (-k[0], -k[1]); A = Mof(k); B = A if km == k else Mof(km)
    X = kh[:, None] * (0.5 * (A + B.conj().T)) * kh[None, :]; del A, B
    np.ascontiguousarray(X).tofile(os.path.join(OUT, f'T_{k[0]}_{k[1]}.bin'))
    ph = np.exp(1j * (k[0] * c0 + k[1] * c1)); recon += ph * X
    if km != k: recon += np.conj(ph) * X.conj().T
    norms[k] = float(np.linalg.norm(X, 2)); del X
    print('k', k, norms[k], round(time.time() - t00, 1), resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024, flush=True)
g['OPS'][0] = ops0
err = float(np.linalg.norm(recon - Tc, 2)); np.ascontiguousarray(Tc).tofile(os.path.join(OUT, 'Tc.bin'))
res = dict(centre=[c0, c1], size=len(I), lam0=float(ev[-1]), lam1=float(ev[-2]), lam_min=float(ev[0]), nfreq=len(Pk), stored=len(half), recon_err_2norm=err,
           normT_k={f'{k[0]},{k[1]}': v for k, v in norms.items()},
           sum_norm_all=sum(v * (1 if k == (0, 0) else 2) for k, v in norms.items()),
           sum_absk0=sum(abs(k[0]) * v * 2 for k, v in norms.items()), sum_absk1=sum(abs(k[1]) * v * 2 for k, v in norms.items()))
ru = resource.getrusage(resource.RUSAGE_SELF); res.update(maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(res, open(os.path.join(HERE, 'a120_tk.json'), 'w'), indent=1); print(json.dumps({k: v for k, v in res.items() if k != 'normT_k'}), 'DONE', flush=True)
