"""A124 (a124_M.py): M(rho) >= sup ||G'_poly(z)||_B on the closed polydisc |z_j - t_j*| <= rho with the A124 per-block Taylor norms (a124_norm.py) replacing the
A123 crude Fourier drift for the 20 dominant non-Perron blocks (others keep the A123 bound).  Two proved chains, take the min:
 (F) ||G|| <= ||PV(M)||_F <= ||M||_F <= ||S||^2 sqrt(sum_b m_b ||F_b||^2) + tau/sqrt(n)   (A123 chain)
 (O) ||G|| <= ||PV||_{op->op} ||M||_op <= ||Pi1||_cb^3 (||S||^2 max_b ||F_b|| + tau/n)    (Pi1 NOT CP: Choi split + Haagerup, a124_norm CB line)
DFT design: A123 err formula.  rigorous* (float64).  U(1)-false.  Usage: a124_M.py cb"""
import json, math, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); PI = math.pi; delta = PI / 128; n = 2744; c = 0.715; tau = (1e-7 + 1e-8) * 285.7400595219444
CB = float(sys.argv[1]); NB = {tuple(json.loads(l)['key']): json.loads(l) for l in open('/tmp/ym35/a124/norm.jsonl')}
B = json.load(open(os.path.join(HERE, 'a121_blocks.json')))['blocks']; res = {}
for NM, rho in (('rho32', PI / 32), ('rho24', PI / 24)):
    ISO = json.load(open(os.path.join(HERE, f'a123_iso_{NM}.json')))['summary']; S2 = json.load(open(os.path.join(HERE, f'a123_M_{NM}.json')))['S2']
    L = ISO['min_Re_lam0_lb']; P0b = ISO['max_P0_norm_ub']; T00 = ISO['max_T00_norm_ub']; fac = (math.exp(12 * (rho + delta)) - 1) / 12
    F2 = 0.0; Fmax = 0.0; per = []
    for b in B:
        k = tuple(b['key']); Tb = max(b['lam_max_centres'], -b['lam_min_centres']) + (b['S0'] + b['S1']) * fac; src = 'A123'
        if k in NB: Tb = min(Tb, NB[k][f'Tub_{rho:.5f}']); src = 'A124'
        if k == (0, 0): Tb = min(Tb, T00); Fb = (c + 1) * P0b + (Tb / L) ** 7; src = 'iso'
        else: Fb = (Tb / L) ** 7
        F2 += b['m'] * Fb * Fb; Fmax = max(Fmax, Fb); per.append((k, b['m'], round(Tb, 4), round(Fb, 4), src))
    MF = S2 * math.sqrt(F2) + tau / math.sqrt(n); MO = CB ** 3 * (S2 * Fmax + tau / n); M = min(MF, MO)
    def err(N, R):
        q = R / rho; x = delta / rho; ali = (1 - q ** N) ** -2 - 1; tot = 2 * x * x / (1 - x) ** 4 / delta ** 2
        ins = sum(a * (a - 1) * x ** (a + b) for a in range(2, N) for b in range(N)) / delta ** 2
        return M * (ali * ins + (tot - ins))
    design = {}
    for R in (delta, 1.25 * delta, 1.5 * delta, 2 * delta):
        if R >= rho: continue
        for N in range(6, 41, 2):
            e = err(N, R); design[f'R={R:.5f},N={N}'] = dict(R=R, N=N, err=e, nodes=N * N // 2 + 2, est_min=(N * N // 2 + 2) * 23.5 / 60)
    best = {str(tol): min((v for v in design.values() if v['err'] <= tol), key=lambda v: (v['nodes'], -v['R']), default=None) for tol in (1e-4, 1e-5, 1e-6)}
    res[NM] = dict(rho=rho, S2=S2, L=L, sqrt_sum_mF2=math.sqrt(F2), max_F=Fmax, M_frob=MF, M_op=MO, M=M, M_A123=json.load(open(os.path.join(HERE, f'a123_M_{NM}.json')))['M'],
                   top=sorted(per, key=lambda p: -p[3])[:8], design_best=best, design=design)
    print(NM, json.dumps({k: v for k, v in res[NM].items() if k != 'design'}), flush=True)
json.dump(dict(Pi1_cb_ub=CB, PV_op_ub=CB ** 3, **res), open(os.path.join(HERE, 'a124_M.json'), 'w'), indent=1)
