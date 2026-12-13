"""A119 (a119_sub.py): Perron block (0,0) sign condition on ALL of C1 (psi-independent: T_b does not depend on psi).
C1 is split into 3x3 sub-cells of side pi/192; at each sub-cell centre t_ij the Hermitian T_00(t_ij) is assembled exactly (texb22) and lam_min computed (eigvalsh,
rigorous* float64); by Weyl + the a119_perron Fourier bound, lam_min(T_00(t)) >= lam_min(T_00(t_ij)) - sum_k (|k0|+|k1|) (pi/384) ||T_k|| - crude tail on the sub-cell.
Needs > -(cut s0/2)^{1/7} = -0.161 (A118 validity condition).  U(1)-false."""
import numpy as np, os, json, math, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); t00 = time.time()
src = open(os.path.join(HERE, 'texb22.py')).read().split("if __name__ == '__main__':")[0]
os.environ['A18DATA'] = '/tmp/ym35/a119'
P = json.load(open(os.path.join(HERE, 'a119_perron.json'))); N = json.load(open(os.path.join(HERE, 'a119_norms.json')))
Tk = {tuple(int(x) for x in k.strip('()').split(',')): v for k, v in P['normT_k'].items()}
nk = {tuple(int(x) for x in k.strip('()').split(',')): v for k, v in N['norm_Ptw_k'].items()}
h = math.pi / 384
drift = sum((abs(k[0]) + abs(k[1])) * v for k, v in Tk.items()) * h + N['C'] * sum((abs(k[0]) + abs(k[1])) * h * v for k, v in nk.items() if k not in Tk)
c0, c1 = 3 * math.pi / 4 + math.pi / 128, math.pi / 128; pts = []
for i in (-1, 0, 1):
    for j in (-1, 0, 1):
        t0, t1 = c0 + i * math.pi / 192, c1 + j * math.pi / 192
        os.environ['TA'] = repr(t0 - math.pi / 2); os.environ['TB'] = repr(t1 - math.pi / 2)
        g = dict(__name__='a119s', __file__=os.path.join(HERE, 'texb22.py')); exec(src, g)
        I, M, _, _ = g['Mex_block']((0, 0)); kh = g['BL'].kh[I]; T = kh[:, None] * (0.5 * (M + M.conj().T)) * kh[None, :]; ev = np.linalg.eigvalsh(T)
        pts.append(dict(t=[t0, t1], lam_min=float(ev[0]), lam0=float(ev[-1]), lam1=float(ev[-2]), lower=float(ev[0]) - drift)); g.clear(); del M, T
        print(pts[-1], round(time.time() - t00, 1), flush=True)
out = dict(subcell_halfwidth=h, drift_bound=drift, points=pts, min_lower=min(p['lower'] for p in pts), threshold=-0.161, sign_condition_perron_block=min(p['lower'] for p in pts) > -0.161,
           min_lam0=min(p['lam0'] for p in pts), max_lam1=max(p['lam1'] for p in pts))
ru = resource.getrusage(resource.RUSAGE_SELF); out.update(maxrss_MiB=ru.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(os.path.join(HERE, 'a119_sub.json'), 'w'), indent=1); print(json.dumps({k: v for k, v in out.items() if k != 'points'}), 'DONE', flush=True)
