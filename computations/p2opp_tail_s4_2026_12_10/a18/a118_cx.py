"""A118 (a118_cx.py): first complex-twist probe of the holomorphic extension T_b(t) of the ex-model charge blocks (feasibility of the Cauchy route for G'_poly).
Executes texb22.py's assembly (mgap pair operators: the twist enters only through phases exp(i t0 (2a - t)) exp(i t1 (2b - t)), t <= T = 6, so every
entry of M_ex(t) is a trigonometric polynomial -> entire in (t0, t1)) at complex t0 = c0 + i eta, t1 = c1, c = (3pi/4, 0).  The holomorphic continuation
of the Hermitian symmetrisation is T(t) = Kh^1/2 (M(t) + M(conj t)^*)/2 Kh^1/2 (equals texb22's T_ex at real t).  For the Perron block and the largest
blocks reports ||T(t) - T(c)||_2, Perron isolation (top |eig| of T(t)), and ||T(t)^7 - T(c)^7||_2 / s0(c) (scale of the Cauchy numerator in mode-weight units).
NUMERIC (float64).  U(1)-false."""
import numpy as np, sys, os, json, time, resource, math
HERE = os.path.dirname(os.path.abspath(__file__)); t00 = time.time()
src = open(os.path.join(HERE, 'texb22.py')).read().split("if __name__ == '__main__':")[0]
src = src.replace("TA = float(os.environ['TA']); TB = float(os.environ['TB'])", "TA = complex(os.environ['TA']); TB = complex(os.environ['TB'])")
assert 'complex(os.environ' in src
os.environ['A18DATA'] = '/tmp/ym35/a118'
def build(ta, tb, keys):
    os.environ['TA'] = repr(complex(ta)); os.environ['TB'] = repr(complex(tb)); g = dict(__name__='a118cx', __file__=os.path.join(HERE, 'texb22.py')); exec(src, g)
    out = {}
    for k in keys: I, M, _, _ = g['Mex_block'](k); out[k] = (I, M)
    BLm = g['BL']; g.clear(); import gc; gc.collect()
    return out, BLm
c0, c1 = 3 * math.pi / 4, 0.0; TA0, TB0 = c0 - math.pi / 2, c1 - math.pi / 2
ref, BL = build(TA0, TB0, BL_keys := None) if False else (None, None)
os.environ['TA'] = repr(complex(TA0)); os.environ['TB'] = repr(complex(TB0)); g = dict(__name__='a118cx', __file__=os.path.join(HERE, 'texb22.py')); exec(src, g); BL = g['BL']
keys = sorted(BL.keys, key=lambda k: -len(BL.BLK[k]))[:2]; keys = [(0, 0)]                      # Perron block only (1 GiB cap; the larger blocks are for A119)
def T_of(Mt, Mb, I): kh = BL.kh[I]; return kh[:, None] * (0.5 * (Mt + Mb.conj().T)) * kh[None, :]
R0 = {k: g['Mex_block'](k)[:2] for k in keys}; Tr = {k: T_of(R0[k][1], R0[k][1], R0[k][0]) for k in keys}; del g
ev0 = np.linalg.eigvalsh(Tr[(0, 0)]); lam0 = float(ev0[-1]); s0 = lam0 ** 7
out = dict(centre=[c0, c1], keys=[str(k) for k in keys], block_sizes=[len(R0[k][0]) for k in keys], lam0=lam0, lam1_00=float(ev0[-2]), s0=s0, probes=[])
for eta in (math.pi / 64, math.pi / 32):
    A, _ = build(TA0 + 1j * eta, TB0, keys); B, _ = build(TA0 - 1j * eta, TB0, keys)
    for k in keys:
        I = R0[k][0]; Tc = T_of(A[k][1], B[k][1], I); dT = float(np.linalg.norm(Tc - Tr[k], 2)); nT = float(np.linalg.norm(Tr[k], 2))
        e = np.sort(np.abs(np.linalg.eigvals(Tc)))[::-1][:3]
        T7c = np.linalg.matrix_power(Tc, 7); T7r = np.linalg.matrix_power(Tr[k], 7)
        rec = dict(eta=eta, key=str(k), dT=dT, normT=nT, rel=dT / nT, top_abs_eig=e.tolist(), dT7_over_s0=float(np.linalg.norm(T7c - T7r, 2)) / s0, T7c_over_s0=float(np.linalg.norm(T7c, 2)) / s0,
                   herm_defect=float(np.linalg.norm(Tc - Tc.conj().T, 2)))
        out['probes'].append(rec); print(json.dumps(rec), round(time.time() - t00), flush=True)
    del A, B
ru = resource.getrusage(resource.RUSAGE_SELF); out.update(maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'a118_cx.json'), 'w'), indent=1); print('DONE', flush=True)
