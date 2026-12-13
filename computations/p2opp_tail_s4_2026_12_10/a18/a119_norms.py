"""A119 (a119_norms.py): twist structure of the ex-model charge blocks and RIGOROUS* (float64 2-norms) a-priori perturbation bounds.
Structure (from mgap.pair + texb22.Mex_block): the twist enters ONLY through Ptw(t) = sum_{tt,a,b} c_tt e^{i t0 (2a-tt)} e^{i t1 (2b-tt)} kron(Y_ab, Y_ab^T),
so Ptw(t) = sum_k e^{i k.t} Ptw_k, k = (2a-tt, 2b-tt), |k_j| <= 6, and M_b(t) = R01 R12 R23 Rtw(t) (R = sector restrictions of pair-op (x) identity).
Hence for complex w:  ||T_b(t*+w) - T_b(t*)|| <= khmax^2 ||P01|| ||P12|| ||P23|| sum_k ||Ptw_k|| max(|e^{i k.w}-1|, |e^{-i k.conj w}-1|)
(T = kh (M(t) + M(conj t)^*)/2 kh; restriction to a sector and (x) identity do not increase the 2-norm).  U(1)-false."""
import numpy as np, os, json, math, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); t00 = time.time()
src = open(os.path.join(HERE, 'texb22.py')).read().split("if __name__ == '__main__':")[0]
os.environ['A18DATA'] = '/tmp/ym35/a119'; os.makedirs('/tmp/ym35/a119', exist_ok=True)
c0, c1 = 3 * math.pi / 4 + math.pi / 128, math.pi / 128
os.environ['TA'] = repr(c0 - math.pi / 2); os.environ['TB'] = repr(c1 - math.pi / 2)
g = dict(__name__='a119n', __file__=os.path.join(HERE, 'texb22.py')); exec(src, g)
d, D, T, w, Ym, fcoef = g['d'], g['D'], g['T'], g['w'], g['Ym'], g['fcoef']; BL = g['BL']
Pk = {}
for tt in range(T + 1):
    ct = fcoef(tt, w)
    for a in range(tt + 1):
        for b in range(tt + 1):
            A = Ym(tt, a, b); k = (2 * a - tt, 2 * b - tt)
            Pk[k] = Pk.get(k, 0) + ct * np.kron(A[:D, :d], A.T[:D, :d])
t0r, t1r = g['t0'], g['t1']
rec = sum(np.exp(1j * (k[0] * t0r + k[1] * t1r)) * M for k, M in Pk.items()); err = float(np.abs(rec - g['Ptw']).max())
nk = {k: float(np.linalg.norm(M, 2)) for k, M in Pk.items()}
nP = {nm: float(np.linalg.norm(g[nm], 2)) for nm in ('P01', 'P12', 'P23', 'Ptw')}
kh = float(np.max(np.abs(BL.kh))); C = kh ** 2 * nP['P01'] * nP['P12'] * nP['P23']
S1 = sum(abs(k[0]) * v for k, v in nk.items()); S2 = sum(abs(k[1]) * v for k, v in nk.items()); S0 = sum(nk.values())
def eps_c(R0, R1):   # sup over polydisc |w0|<=R0,|w1|<=R1 of the bound; |e^{iz}-1| <= e^{|z|}-1
    return C * sum(v * (math.exp(abs(k[0]) * R0 + abs(k[1]) * R1) - 1) for k, v in nk.items())
out = dict(centre=[c0, c1], recon_err=err, nfreq=len(nk), norm_Ptw_k={str(k): v for k, v in sorted(nk.items())}, pair_norms=nP, khmax=kh, C=C,
           sum_absk0=S1, sum_absk1=S2, sum_norms=S0,
           real_drift_bound_cell=C * (S1 + S2) * math.pi / 128,
           eps_polydisc={f'{nm}': eps_c(R, R) for nm, R in (('pi/128', math.pi / 128), ('pi/64', math.pi / 64), ('pi/32', math.pi / 32), ('pi/16', math.pi / 16))})
ru = resource.getrusage(resource.RUSAGE_SELF); out.update(maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'a119_norms.json'), 'w'), indent=1); print(json.dumps(out), 'DONE', flush=True)
