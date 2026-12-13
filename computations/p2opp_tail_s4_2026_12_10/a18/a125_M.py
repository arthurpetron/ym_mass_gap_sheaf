"""A125 (a125_M.py): tighten M(rho) via the exact spectral split of the Perron block (proved) + contour bound on the Q-part (proved lemma, rigorous* (float64) inputs).
F_00 = (c+1) P0 - T^7/s0, and since T P0 = P0 T = lam0 P0, P0^2 = P0, s0 = lam0^7:  T^7 = lam0^7 P0 + (T Q)^7  (Q = 1 - P0)  =>  F_00 = c P0 - (TQ)^7 / lam0^7.
||c P0||_F = c ||P0||_2 (rank one).  ||(TQ)^7||_F <= sqrt(n00 - 1) ||(TQ)^7||_2 (rank <= n00 - 1).
Contour lemma (per A123 cell, real centre t_c, A = T(t_c) Hermitian, spec A = {lam0} u [lmin, lam1], rho_a = max(lam1, -lmin) < lam0):
 ||T(z) - A|| <= eps = r (||D0|| + ||D1||) + s2 + e3 on the cell (A123 Taylor data).  Circle Gamma: centre ctr = (lmin+lam1)/2, radius rad = hw + eta (hw = (lam1-lmin)/2), 0 < eps < eta <= (lam0-lam1)/2, so dist(Gamma, spec A) = eta:
 on Gamma, ||(zeta - T)^-1|| <= 1/(eta - eps) (Neumann; A normal); spec T(z) within eps of spec A (Bauer-Fike, A normal) => exactly one eigenvalue
 (= A123's lam0(z)) outside Gamma, and (TQ)^7 = (1/2 pi i) oint zeta^7 (zeta - T)^-1 dzeta  =>  ||(TQ)^7||_2 <= rad (|ctr| + rad)^7 / (eta - eps).
 lmin, lam1, lam0 at the 16+16 A123 centres: exact eigvalsh of the 85-term Fourier sum (stage lmin; lmin ~ 2.5e-5 > 0 at all centres).
 |lam0(z)| >= Re lam0 >= L (A123).  U(1)-false.  Usage: a125_M.py lmin | a125_M.py M"""
import numpy as np, os, sys, json, math, time, resource, scipy.linalg as sl
HERE = os.path.dirname(os.path.abspath(__file__)); TK = '/tmp/ym35/a120/Tk'; PI = math.pi; t00 = time.time()
P = json.load(open(os.path.join(HERE, 'a120_tk.json'))); n00 = P['size']
half = [tuple(int(x) for x in k.split(',')) for k in P['normT_k']]
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
SC = '/tmp/ym35/a125'; os.makedirs(SC, exist_ok=True)
if sys.argv[1] == 'lmin':
    out = {}
    for NM in ('rho32', 'rho24'):
        cells = json.load(open(os.path.join(HERE, f'a123_iso_{NM}.json')))['cells']; out[NM] = []
        for cc in cells:
            t = cc['t']; A = np.zeros((n00, n00), complex)
            for k in half:
                X = np.fromfile(os.path.join(TK, f'T_{k[0]}_{k[1]}.bin'), dtype=np.complex128).reshape(n00, n00); ph = np.exp(1j * (k[0] * t[0] + k[1] * t[1]))
                A += ph * X
                if k != (0, 0): A += np.conj(ph) * X.conj().T
                del X
            herm = float(np.abs(A - A.conj().T).max()); A = 0.5 * (A + A.conj().T); e = sl.eigvalsh(A); del A
            out[NM].append(dict(t=t, lmin=float(e[0]), lam1=float(e[-2]), lam0=float(e[-1]), herm_err=herm))
            print(NM, out[NM][-1], round(time.time() - t00, 1), 's rss', rss(), 'memavail', mem(), flush=True)
    json.dump(out, open(f'{SC}/lmin.json', 'w'), indent=1); json.dump(out, open(os.path.join(HERE, 'a125_lmin.json'), 'w'), indent=1)
else:
    LM = json.load(open(os.path.join(HERE, 'a125_lmin.json'))); delta = PI / 128; n = 2744; c = 0.715; tau = (1e-7 + 1e-8) * 285.7400595219444
    NB = {tuple(json.loads(l)['key']): json.loads(l) for l in open('/tmp/ym35/a124/norm.jsonl')}
    B = json.load(open(os.path.join(HERE, 'a121_blocks.json')))['blocks']; res = {}
    for NM, rho in (('rho32', PI / 32), ('rho24', PI / 24)):
        IS = json.load(open(os.path.join(HERE, f'a123_iso_{NM}.json'))); ISO = IS['summary']; S2 = json.load(open(os.path.join(HERE, f'a123_M_{NM}.json')))['S2']
        L = ISO['min_Re_lam0_lb']; P0b = ISO['max_P0_norm_ub']; r = ISO['r']; worstQ = 0.0; cellrep = []
        for cc, lm in zip(IS['cells'], LM[NM]):
            assert max(abs(cc['t'][0] - lm['t'][0]), abs(cc['t'][1] - lm['t'][1])) < 1e-15 and abs(cc['lam0'] - lm['lam0']) < 1e-9
            eps = r * (cc['normD']['D0'] + cc['normD']['D1']) + cc['s2'] + cc['e3']; ra = max(lm['lam1'], -lm['lmin']); l0 = lm['lam0']
            ctr = 0.5 * (lm['lam1'] + lm['lmin']); hw = 0.5 * (lm['lam1'] - lm['lmin']); best = None
            for i in range(1, 4000):
                eta = (l0 - lm['lam1']) / 2 * i / 4000; rad = hw + eta
                if eta <= eps: continue
                b = rad * (abs(ctr) + rad) ** 7 / (eta - eps)
                if best is None or b < best[0]: best = (b, rad, eta)
            if best is None: worstQ = float('inf'); cellrep.append(dict(t=cc['t'], eps=eps, rho_a=ra, lam0=l0, ok=False)); continue
            q = best[0] / L ** 7; worstQ = max(worstQ, q); cellrep.append(dict(t=cc['t'], eps=eps, rho_a=ra, lam0=l0, rad=best[1], eta=best[2], TQ7_ub=best[0], ratio_ub=q, ok=True))
        F00_frob = c * P0b + math.sqrt(n00 - 1) * worstQ; F00_frob_A124 = math.sqrt(n00) * ((c + 1) * P0b + (ISO['max_T00_norm_ub'] / L) ** 7)
        F2 = 0.0; per = []; fac = (math.exp(12 * (rho + delta)) - 1) / 12
        for b in B:
            k = tuple(b['key'])
            if k == (0, 0): F2 += min(F00_frob, F00_frob_A124) ** 2; per.append((k, b['m'], 'split', min(F00_frob, F00_frob_A124))); continue
            Tb = max(b['lam_max_centres'], -b['lam_min_centres']) + (b['S0'] + b['S1']) * fac
            if k in NB: Tb = min(Tb, NB[k][f'Tub_{rho:.5f}'])
            Fb = (Tb / L) ** 7; F2 += b['m'] * Fb * Fb; per.append((k, b['m'], 'op', math.sqrt(b['m']) * Fb))
        M = S2 * math.sqrt(F2) + tau / math.sqrt(n)
        def err(N, R):
            q = R / rho; x = delta / rho; ali = (1 - q ** N) ** -2 - 1; tot = 2 * x * x / (1 - x) ** 4 / delta ** 2
            ins = sum(a * (a - 1) * x ** (a + b_) for a in range(2, N) for b_ in range(N)) / delta ** 2
            return M * (ali * ins + (tot - ins))
        design = {}
        for R in (delta, 1.25 * delta, 1.5 * delta, 2 * delta):
            if R >= rho: continue
            for N in range(6, 41, 2):
                e = err(N, R); design[f'R={R:.5f},N={N}'] = dict(R=R, N=N, err=e, nodes=N * N // 2 + 2, est_min=(N * N // 2 + 2) * 23.5 / 60)
        best = {str(tol): min((v for v in design.values() if v['err'] <= tol), key=lambda v: (v['nodes'], -v['R']), default=None) for tol in (1e-4, 1e-5, 1e-6)}
        res[NM] = dict(rho=rho, L=L, r=r, F00_frob_split=F00_frob, F00_frob_A124=F00_frob_A124, worst_TQ7_over_L7=worstQ, sqrt_sum_mF2=math.sqrt(F2), M=M,
                       top=sorted(per, key=lambda p: -p[3])[:6], cells=cellrep, design_best=best, design=design)
        print(NM, json.dumps({k: v for k, v in res[NM].items() if k not in ('design', 'cells')}), flush=True)
    json.dump(res, open(os.path.join(HERE, 'a125_M.json'), 'w'), indent=1)
