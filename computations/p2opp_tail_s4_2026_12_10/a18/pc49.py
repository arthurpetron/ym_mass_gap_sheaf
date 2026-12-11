"""A49 sec. 2 pass C: apply L (= kreal o PVfull o W.W^*, the exact t0-independent map of G'_smooth) to the Hermitian Cauchy-DFT coefficients Zhat_n,
project on the A43 Schur pair (P, Q) of interval I_j, and assemble the certified sup bound of the Complex-Linear Cauchy-FFT Tail & Aliasing Theorem (A49 sec. 1):
sup_{|t-s|<=d} ||X G''_poly(t) Y|| <= sum_{n<NL} w_n (||X L(Zh_n) Y|| + ||W||^2 ||Za_n||_F) + sum_{NL<=n<N} w_n ||W||^2 ||Zhat_n||_F + sum_{2<=n<N} n(n-1) d^{n-2} Alias_n + Tail_N,
w_n = n(n-1) d^{n-2} / r^n, Alias_n = (M_R/R^n) rho^N/(1-rho^N), Tail_N = (M_R/R^2) x^{N-2}[N(N-1)/(1-x) + 2N x/(1-x)^2 + 2x^2/(1-x)^3], x = d/R, rho = r/R.
Then the A43/A48 Schur chord inequality.  A51: Schur pair + node files from schur44_g16.json / prep44.json for I_10..I_15 (same schema as schur43_g16.json).  usage: pc49.py tag iv d R  -> pc49_<tag>.json (in a18/)."""
import sys, gc
exec(open('/workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18/common49.py').read())
tag, IVJ, d, R = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]); t00 = time.time()
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01'); import blocks as BL
sys.path.insert(0, '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'); from common import phis_q
sys.path.insert(0, HERE); os.environ.setdefault('DATA25', os.path.join(HERE, 'data27', 'kc00')); os.environ.setdefault('BTAG', 'kc00')
import common25 as C25
n = C25.n; keys = BL.keys; dq = 14
S0 = int(np.load('/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02/results/k3/ex9149/X.npz')['S0']); ph = phis_q(np.array([1.0, 0, 0, 0]))[0]; kh = BL.kh
def Xmap(b):
    I = BL.BLK[keys[b]]; A4 = np.array(np.unravel_index(I, (dq,) * 4)); rest = [a for a in range(4) if a != S0]
    return np.ravel_multi_index(A4[rest], (dq,) * 3), ph[A4[S0]] * kh[I]
def toG(H):
    Hr = np.ascontiguousarray(H.real); Hi = np.ascontiguousarray(H.imag); Hr = 0.5 * (Hr + Hr.T); Hi = 0.5 * (Hi - Hi.T)
    Gr = C25.dd.PVfull(Hr); del Hr; Gi = C25.dd.PVfull(Hi); del Hi; G, lk = C25.kreal(Gr, Gi); del Gr, Gi; return 0.5 * (G + G.T), lk
Pi1 = C25.Pi1; chk = dict(Pi1_sym=float(np.abs(Pi1 - Pi1.T).max()), Pi1_idem=float(np.abs(Pi1 @ Pi1 - Pi1).max()), Q_orth=float(np.abs(C25.Q.T @ C25.Q - np.eye(n)).max()))
print('CHK', chk, flush=True)
D = '/tmp/ym35/a49/' + tag; PB = json.load(open(D + '/pb.json')); S1 = json.load(open('/tmp/ym35/a49/st1_' + tag + '.json'))
s, r, N, NL = PB['s'], PB['r'], PB['N'], PB['NL']; NS = PB['n']; fro = dict(zip(NS, PB['fro'])); herm = dict(zip(NS, PB['herm_fro']))
# crude certified disc bound (A49 sec. 1 lemma)
bl = S1['blocks']; l0, l1 = S1['l0'], S1['l1']; g = l0 - l1
def Dl(x, key, R): return sum(2 * (math.exp(q * R) - 1) * x[key][q] for q in range(1, 7))
D00 = Dl(bl[B00], 'nA', R); assert D00 < g / 2
lam_lo = l0 - D00; Pb = (g / 2) / (g / 2 - D00); tot2 = 0.0
for x in bl:
    dop = Dl(x, 'nA', R); dF = Dl(x, 'fq', R); tau = x['op']; F7 = x['F7'] + dF * ((tau + dop) ** 7 - tau ** 7) / dop
    zz = F7 / lam_lo ** 7 + ((1 + C0) * Pb if x['b'] == B00 else 0.0); tot2 += zz * zz
MZ = math.sqrt(tot2); MR = WN2 * MZ; rho = r / R; xx = d / R
assert max(p['dist_l0'] for p in PB['perron']) < g / 2 and r < R and d < R
tail = MR / R ** 2 * xx ** (N - 2) * (N * (N - 1) / (1 - xx) + 2 * N * xx / (1 - xx) ** 2 + 2 * xx ** 2 / (1 - xx) ** 3)
tail_direct = MR / R ** 2 * sum(k * (k - 1) * xx ** (k - 2) for k in range(N, 4000))
alias = sum(k * (k - 1) * d ** (k - 2) * MR / R ** k for k in range(2, N)) * rho ** N / (1 - rho ** N)
# Schur pair of interval IVJ
P43 = json.load(open(HERE + '/prep43.json')); SC = json.load(open(HERE + ('/schur43_g16.json' if IVJ < 10 else '/schur44_g16.json'))); iv = [x for x in SC['intervals'] if x['i'] == IVJ][0]; bst = iv['best']
SCR = '/tmp/ym35/a43'
P44 = json.load(open(HERE + '/prep44.json'))
def Ap(j):
    if IVJ < 10: return f'{SCR}/A8_{j // 2}.bin' if j % 2 == 0 else f'{SCR}/A16_{j}.bin'   # A43 nodes (unchanged, I_0..I_9)
    return P44['nodes8'][str(j // 2)]['A'] if j % 2 == 0 else P44['nodes16'][str(j)]['A']   # A51: exactly the node files schur44.py used (I_10..I_15)
Am = np.fromfile(Ap(IVJ), dtype=np.float64).reshape(n, n); Am += np.fromfile(Ap(IVJ + 1), dtype=np.float64).reshape(n, n); Am *= 0.5
w, E = np.linalg.eigh(Am); del Am; gc.collect(); rk = int(np.sum(w < bst['Lc'])); assert rk == bst['rank'], (rk, bst['rank'])
def opn(X): e = np.linalg.eigvalsh(X); return float(max(abs(e[0]), abs(e[-1])))
rows_ = [Xmap(b) for b in range(NB)]
coef = {}; wts = {k: k * (k - 1) * d ** (k - 2) / r ** k for k in NS}
remF = lambda k0: sum(wts[k] * WN2 * fro[k] for k in NS if k >= k0)
for k in NS:
    if k >= NL: break
    t = time.time(); f = open(f'{D}/Z{k}.bin', 'rb'); H = np.zeros((n, n), complex)
    for b in range(NB):
        m = B[b]['m']; f.seek(int(off[b]) * 16); Zb = np.frombuffer(f.read(m * m * 16), complex).reshape(m, m); ro, va = rows_[b]
        np.add.at(H, (ro[:, None], ro[None, :]), va[:, None] * (0.5 * (Zb + Zb.conj().T)) * va.conj()[None, :]); del Zb
    f.close(); G, lk = toG(H); del H; gc.collect()
    Gt = E.T @ (G @ E); Gt = 0.5 * (Gt + Gt.T); Gop = opn(G); del G
    X = Gt[:rk, rk:]; PQ = float(np.sqrt(max(np.linalg.eigvalsh(X.T @ X)[-1], 0.0))); del X
    coef[k] = dict(PP=opn(Gt[:rk, :rk]), PQ=PQ, QQ=opn(Gt[rk:, rk:]), op=Gop, K_leak=lk, herm_term=WN2 * herm[k] / 2, fro_bound=WN2 * fro[k], wall=time.time() - t); del Gt; gc.collect()
    print('C', k, json.dumps(coef[k]), 'remF', remF(k + 1), flush=True)
    if remF(k + 1) < 2e-7: break
NLu = max(coef) + 1
sup = {}
for key in ('PP', 'PQ', 'QQ'):
    ex = sum(wts[k] * (coef[k][key] + coef[k]['herm_term']) for k in coef); sup[key] = dict(exact_part=ex, frob_part=remF(NLu), alias=alias, tail=tail, total=ex + remF(NLu) + alias + tail)
h = math.pi / 16; c8 = h * h / 8; A48 = json.load(open(HERE + '/a48_psd.json')); assert A48['E'][IVJ]['j'] == IVJ; eta = A48['E'][IVJ]['E_op']
m_, Lam = bst['m'], bst['Lam']; EPP, EPQ, EQQ = (c8 * sup[k]['total'] for k in ('PP', 'PQ', 'QQ'))
gap = Lam - m_ - EQQ; ES = EPP + EPQ ** 2 / gap; surplus = m_ - 2 * eta - ES
fd = [c for c in iv['cands'] if c['Lc'] == bst['Lc']][0]
out = dict(tag=tag, interval=IVJ, I=iv['I'], schur_src=('schur43_g16.json' if IVJ < 10 else 'schur44_g16.json'), nodes=[Ap(IVJ), Ap(IVJ + 1)], A44_cond_surplus=bst['surplus'], s=s, d=d, r=r, R=R, N=N, NL_used=NLu, rho=rho, x=xx, checks=chk, D00=D00, gap_half=g / 2, lam0_lo=lam_lo, P0_bound=Pb,
           M_Z=MZ, M_R=MR, tail=tail, tail_direct=tail_direct, alias=alias, coef=coef, sup=sup, G2_mid=dict(PP=2 * coef[2]['PP'] / r ** 2, PQ=2 * coef[2]['PQ'] / r ** 2, QQ=2 * coef[2]['QQ'] / r ** 2, op=2 * coef[2]['op'] / r ** 2),
           FD_standin=dict(PP=fd['PP'], PQ=fd['PQ'], QQ=fd['QQ']), m=m_, Lam=Lam, eta=eta, E_PP=EPP, E_PQ=EPQ, E_QQ=EQQ, Lam_minus_m_minus_EQQ=gap, E_Schur=ES,
           surplus=surplus, passes=surplus > 0, verify_lmin_endpoints=bst['verify_lmin'], perron_max_res=max(max(p['res_right'], p['res_left']) for p in PB['perron']),
           perron_max_dist=max(p['dist_l0'] for p in PB['perron']))
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(HERE + f'/pc49_{tag}.json', 'w'), indent=1); print('DONE', json.dumps({k: out[k] for k in ('M_R', 'tail', 'alias', 'E_PP', 'E_PQ', 'E_QQ', 'E_Schur', 'surplus', 'passes')}), flush=True); res('end')
