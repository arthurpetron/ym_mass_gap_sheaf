"""A159 (a160_M_cert.py): a147_M_cert.py re-centred: TS = C1+ centre (3pi/4 + 3pi/128, pi/128) (env A160_TS0/A160_TS1 override, float; SLACK unchanged), scratch /tmp/ym35/a160, output a160_M.json; orth stage reads E from env A160_E (default /tmp/ym35/a160/E.bin = the C1+ psi = pi/2 corner basis of a160_basis.py; a122/E.bin no longer exists); nothing else changed.
A147 docstring follows.
A147 (a147_M_cert.py): RIGOROUS a-priori bound M(pi/24) >= sup ||H_B(z, psi)|| (B in PP, PQ, QQ) over the closed polydisc |z_j - t_j*| <= pi/24 and ALL psi,
for G'_poly as defined by a122_dft1d.node (stored binary64 data = exact inputs).  Replaces the rigorous* (float64) chain A123 -> A124 -> A125 -> A128 (M <= 1.0678e3).
Proof: a147_proofs.md sec. 2.  All matrix facts by the verified-float64 certificates of a147_vf.py; all scalar assembly in arb.  U(1)-false.
Changes vs the float chain (each proved in a147_proofs.md):
  (i)   S2 = ||S||^2 = sup_psi max_row sum_a C[row,a] |phi_a(psi)|^2 computed EXACTLY: |phi_a(psi)|^2 is a quadratic in x = cos 2psi (Wigner d^{1/2}, d^1), sup over x in [-1, 1] in arb
        (replaces the 4096-grid + Bernstein factor 1.00308);
  (ii)  non-Perron blocks: one Taylor cell centred at t* with |u_j| <= rho (the POLYDISC, which is all the Cauchy estimate needs) instead of the box |u_j| <= sqrt(2) rho (A124);
        all 144 blocks get min(Taylor, entire-function bound sum_k nb_k e^{|k|_1 rho});
  (iii) Perron block: A123 cells (h = rho/4) with an approximate unit eigenvector v~ (Schur lemma in the basis (v~, v~^perp): residual ||Q~ A v~|| added to beta,
        Rayleigh quotient for lam0, certified lambda_max(Q~ A Q~) for lam1), A125 contour lemma with certified lmin / lam1 / lam0;
  (iv)  binary64 Fourier-sum rounding (delta_X) and the anti-Hermitian part of the stored T_0 (added to e3) are carried explicitly;
  (v)   ||E||^2, ||Q||^2, ||Pi1||^3 enter as certified factors (>= 1) instead of 'checked to 1e-13'.
Stages (strictly serial, run18):  tk | perron | blocks | s2 | orth | assemble.   Scratch /tmp/ym35/a147 (JSON results; nothing large is written).
Usage: ./run18.sh a147_tk a147_M_cert.py tk ; ... perron [i0 i1] ; blocks ; s2 ; orth ; assemble"""
import numpy as np, os, sys, json, math, time, resource
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from a147_vf import *
from flint import arb, acb
PI = math.pi; SC = os.environ.get('A160_SC', '/tmp/ym35/a160'); os.makedirs(SC, exist_ok=True); t00 = time.time()
TK0 = '/tmp/ym35/a120/Tk'; TK1 = '/tmp/ym35/a121/Tk'
RHO = PI / 24; NC = 4; c = 0.715; n = 2744; tau = (1e-7 + 1e-8) * 285.7400595219444
SLACK = 1e-12                     # covers |t_float - t_exact| ~ 4e-16 in cell centres / polydisc centre
TS = (float(os.environ.get('A160_TS0', repr(3 * PI / 4 + 3 * PI / 128))), float(os.environ.get('A160_TS1', repr(PI / 128))))
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, round(time.time() - t00, 1), 's rss', rss(), 'MiB memavail', mem(), 'MiB', flush=True)
def jl_append(fn, row): row.update(rss_MiB=rss(), memavail_MiB=mem(), at=time.strftime('%Y-%m-%dT%H:%M:%S%z')); open(f'{SC}/{fn}', 'a').write(json.dumps(row) + '\n')
def jl_read(fn): return [json.loads(l) for l in open(f'{SC}/{fn}')] if os.path.exists(f'{SC}/{fn}') else []
def halfks(d, pref):
    return sorted(tuple(int(x) for x in f[len(pref):-4].split('_')) for f in os.listdir(d) if f.startswith(pref) and f.endswith('.bin'))
def load(d, pref, k, m=None):
    X = np.fromfile(os.path.join(d, f'{pref}{k[0]}_{k[1]}.bin'), dtype=np.complex128); mm = int(round(math.sqrt(X.size))); assert mm * mm == X.size; return X.reshape(mm, mm)
NAMES = ('A', 'D0', 'D1', 'D00', 'D01', 'D11')
def wt(nm, k):
    return {'A': acb(1), 'D0': acb(0, k[0]), 'D1': acb(0, k[1]), 'D00': acb(-k[0] * k[0]), 'D01': acb(-k[0] * k[1]), 'D11': acb(-k[1] * k[1])}[nm]
def phase(k, t): return (acb(0, 1) * (arb(k[0]) * arb(t[0]) + arb(k[1]) * arb(t[1]))).exp()
def to_c(w):
    wf = complex(float(w.real.mid()), float(w.imag.mid())); return wf, up(abs(acb(wf.real, wf.imag) - w))
def build(d, pref, t, names=NAMES):
    """X_nm = exact 85-term Fourier sum at the real point t (float t taken exactly); returns exactly-Hermitian float matrices and
    delta_nm >= ||X_float - Herm(X_exact)||_F, the anti-Hermitian part norm ah >= ||(T_0 - T_0^H)/2||_2, and per-k Frobenius norms.
    Rounding (Higham): each entry of fl(sum_j w_j Y_j) (K terms, complex scalar*matrix then add) is within 2 gamma_{K+4} sum_j |w_j||Y_j| of the exact sum
    with the ROUNDED weights; the weight rounding adds sum_j |w_j - w_j^fl| |Y_j|.  Frobenius by the triangle inequality."""
    ks = halfks(d, pref); assert len(ks) == 43 and (0, 0) in ks
    M = None; W = []; fro = {}; ah = 0.0
    for k in ks:
        Y = load(d, pref, k); fk = fro_ub(Y); fro[k] = fk
        if M is None: M = {nm: np.zeros(Y.shape, complex) for nm in names}
        if k == (0, 0): ah = up(arb(fro_ub(Y - Y.conj().T)) * (1 + arb(U)) / 2)
        for kk, conjT in [(k, False)] + ([((-k[0], -k[1]), True)] if k != (0, 0) else []):
            e = phase(kk, t)
            for nm in names:
                w = wt(nm, kk) * e
                wf, rad = to_c(w)
                if wf == 0 and rad == 0: continue
                if conjT: M[nm] += wf * Y.conj().T
                else: M[nm] += wf * Y
                W.append((nm, abs(wf), rad, fk))
        del Y
    out = {}; dl = {}
    for nm in names:
        Wn = [x for x in W if x[0] == nm]; g = 2 * gamA(len(Wn) + 4); s_ = arb(0)
        for (_, aw, rad, fk) in Wn: s_ += (g * arb(aw) * (1 + arb(U)) + arb(rad)) * arb(fk)
        Xs, ex = herm_sym(M.pop(nm)); out[nm] = Xs; dl[nm] = up(s_ * SAFE + arb(ex))
    return out, dl, ah, fro
def e3_of(nbk, r):
    """sum over all 85 k of nb_k g3(|k|_1 r), nbk: dict half-k -> norm bound (|+-k| share it)."""
    s = arb(0)
    for k, v in nbk.items():
        mult = 1 if k == (0, 0) else 2; s += mult * arb(v) * g3(arb(abs(k[0]) + abs(k[1])) * arb(r))
    return up(s)
# ------------------------------------------------------------------ stages
def stage_tk():
    """Perron-block Fourier coefficients: rigorous ||T_k||_2 (Gram + Cholesky), Frobenius, NB."""
    done = {tuple(r['k']) for r in jl_read('tk_perron.jsonl')}
    for k in halfks(TK0, 'T_'):
        if k in done: continue
        t = time.time(); Y = load(TK0, 'T_', k); nb, fr, b1 = nb_ub(Y)
        op, opf = gram_op_ub(Y) if k != (0, 0) else (None, None)
        best = min(x for x in (op, nb) if x is not None)
        jl_append('tk_perron.jsonl', dict(k=list(k), m=Y.shape[0], op_ub=op, op_float=opf, nb=nb, fro=fr, one_inf=b1, best=best, t=round(time.time() - t, 1))); log('tk', k, best, opf)
def cells24():
    h = RHO / NC; return [(TS[0] - RHO + (2 * i0 + 1) * h, TS[1] - RHO + (2 * i1 + 1) * h) for i0 in range(NC) for i1 in range(NC)], h
def stage_perron(i0=0, i1=16):
    import scipy.linalg as sl
    TKR = {tuple(r['k']): r['best'] for r in jl_read('tk_perron.jsonl')}; assert len(TKR) == 43, 'run stage tk first'
    cells, h = cells24(); hu = h + SLACK; ru = math.sqrt(hu * hu + (RHO + SLACK) ** 2)
    e3 = e3_of(TKR, ru); done = {r['i'] for r in jl_read('perron.jsonl')}
    for i in range(i0, i1):
        if i in done: continue
        t = cells[i]; tc = time.time(); X, dl, ah, fro = build(TK0, 'T_', t); A = X['A']; nn = A.shape[0]
        w, V = sl.eigh(A); lam0f, lam1f, lminf = float(w[-1]), float(w[-2]), float(w[0]); v = np.ascontiguousarray(V[:, -1]); del V, w
        nu = arb(0)
        for z in v: nu += arb(float(z.real)) ** 2 + arb(float(z.imag)) ** 2
        snu = nu.sqrt(); a = {}; q = {}
        for nm in ('A', 'D0', 'D1'):
            y, ey = matvec(X[nm], v); vy = acb(0)
            for vi, yi in zip(v, y): vy += acb(float(vi.real), -float(vi.imag)) * acb(float(yi.real), float(yi.imag))
            aa = vy.real / nu; aa = aa + arb(0, up(arb(ey) / snu))            # exact v^H X v / nu  (X = float matrix)
            zz = arb(0)
            for vi, yi in zip(v, y):
                zr = arb(float(yi.real)) - aa * arb(float(vi.real)); zi = arb(float(yi.imag)) - aa * arb(float(vi.imag)); zz += zr * zr + zi * zi
            a[nm] = aa; q[nm] = up((arb(max(up(zz), 0.0)).sqrt() + arb(ey)) / snu)   # A147 fix: zz's ball can dip below 0 when the residual ~ its radius; sqrt of its upper endpoint is a valid upper bound              # ||Q~ X v^|| for the float X
        # lambda_max(Q~ A Q~) via C = mu1p I - A + alpha v v^H >= 0
        mu1p = lam1f + 1e-7; alpha = lam0f - lam1f + 0.5
        C = alpha * np.outer(v, v.conj()); C -= A; C[np.diag_indices(nn)] += mu1p
        C, exC = herm_sym(C)   # A147 fix (2026-12-15): fl(alpha v v^H) is not bitwise Hermitian; exact symmetrisation keeps each entry inside the entrywise envelope of the exact Hermitian C, + u ||C||_F
        dC = up((2 * gamA(4) * (arb(alpha) * arb(fro_ub(v)) ** 2 + arb(fro_ub(A)) + arb(mu1p) * arb(nn).sqrt()) + arb(exC)) * SAFE)
        rc = lam_min_lb(C, 1.0, lf=1e-7); del C
        lamQ_hi = up(arb(mu1p) - arb(rc['lb']) + arb(dC) + arb(dl['A']))            # >= lambda_max(Q~ A_ex Q~) >= lambda_1(A_ex)  (interlacing)
        rl = lam_min_lb(A, max(lam0f, 1.0), lf=lminf); lmin_lo = lo(arb(rl['lb']) - arb(dl['A']))
        lam0_lo = lo(a['A'] - arb(dl['A']))                                          # Rayleigh quotient <= lambda_0
        nD = {}; opf = {}
        for nm in ('D0', 'D1', 'D00', 'D01', 'D11'):
            ub, of = herm_op_ub(X[nm]); nD[nm] = up(arb(ub) + arb(dl[nm])); opf[nm] = of
        del X, A
        # ---- A123 Schur lemma in the basis (v^, Q~), arb
        r_, h_ = arb(ru), arb(hu); E3 = arb(e3) + arb(ah)
        s2 = r_ * r_ / 2 * (arb(nD['D00']) + 2 * arb(nD['D01']) + arb(nD['D11']))
        absd = {nm: abs(a[nm]) + arb(dl[nm]) for nm in ('D0', 'D1')}
        mu0 = (a['A'] - arb(dl['A'])) - h_ * (absd['D0'] + absd['D1']) - s2 - E3
        mu1 = arb(lamQ_hi) + h_ * (arb(nD['D0']) + arb(nD['D1'])) + s2 + E3
        beta = (arb(q['A']) + arb(dl['A'])) + r_ * (arb(q['D0']) + arb(dl['D0']) + arb(q['D1']) + arb(dl['D1'])) + s2 + E3
        g = mu0 - mu1; margin = g - 2 * beta; ok = lo(margin) > 0; rec = dict(i=i, t=list(t), ok=ok, margin_lo=lo(margin))
        if ok:
            Xp = (g + (g * g - 4 * beta * beta).sqrt()) / 2; kap = beta / Xp
            rec.update(Re_lam0_lb=lo(mu1 + Xp), P0_ub=up((1 + kap * kap) / (1 - kap * kap)) if up(kap) < 1 else None)
            eps = r_ * (arb(nD['D0']) + arb(nD['D1'])) + s2 + E3; eps_u = up(eps)
            ctr = 0.5 * (lmin_lo + lamQ_hi); hw = max(up(arb(lamQ_hi) - arb(ctr)), up(arb(ctr) - arb(lmin_lo))); best = None
            room = lo((arb(lam0_lo) - arb(ctr) - arb(hw)) / 2)
            for j in range(1, 4001):
                eta = room * j / 4000
                if eta <= eps_u * (1 + 1e-12): continue
                rad = hw + eta; b = rad * (abs(ctr) + rad) ** 7 / (eta - eps_u)
                if best is None or b < best[0]: best = (b, eta)
            if best is not None:
                eta = best[1]; assert lo(arb(lam0_lo) - arb(ctr) - arb(hw) - 2 * arb(eta)) >= 0 and lo(arb(eta) - eps) > 0
                rad = arb(hw) + arb(eta); rec.update(eta=eta, eps=eps_u, TQ7_ub=up(rad * (abs(arb(ctr)) + rad) ** 7 / (arb(eta) - eps)))
            else: rec.update(TQ7_ub=None)
        rec.update(lam0_float=lam0f, lam1_float=lam1f, lmin_float=lminf, lam0_lo=lam0_lo, lamQ_hi=lamQ_hi, lmin_lo=lmin_lo, normD_ub=nD, normD_float=opf, delta=dl, ah=ah, e3=e3,
                   r=ru, h=hu, q=q, mu0=lo(mu0), mu1=up(mu1), beta=up(beta), shifts=dict(C=rc, lmin=rl), wall=round(time.time() - tc, 1))
        jl_append('perron.jsonl', rec); log('perron cell', i, json.dumps({kk: rec.get(kk) for kk in ('ok', 'margin_lo', 'Re_lam0_lb', 'P0_ub', 'TQ7_ub', 'wall')}))
def stage_blocks():
    B = json.load(open(os.path.join(HERE, 'a121_blocks.json')))['blocks']; done = {tuple(r['key']) for r in jl_read('blocks.jsonl')}
    ru = RHO + SLACK
    for b in sorted(B, key=lambda b: b['m']):
        key = tuple(b['key'])
        if key == (0, 0) or key in done: continue
        tb = time.time(); pref = f'b{key[0]}_{key[1]}_T_'; ks = halfks(TK1, pref); assert len(ks) == 43
        nbk = {}
        for k in ks:
            Y = load(TK1, pref, k); nbk[k] = nb_ub(Y)[0]; del Y
        crude = up(sum((arb(1) if k == (0, 0) else 2 * (arb(abs(k[0]) + abs(k[1])) * arb(ru)).exp()) * arb(v) for k, v in nbk.items()))
        X, dl, ah, fro = build(TK1, pref, TS); nr = {}
        for nm in NAMES:
            ub, of = herm_op_ub(X[nm]); nr[nm] = up(arb(ub) + arb(dl[nm]))
        m = X['A'].shape[0]; del X
        r_ = arb(ru); s2 = r_ * r_ / 2 * (arb(nr['D00']) + 2 * arb(nr['D01']) + arb(nr['D11']))
        nbk_nz = {k: v for k, v in nbk.items()}
        tay = up(arb(nr['A']) + r_ * (arb(nr['D0']) + arb(nr['D1'])) + s2 + arb(e3_of(nbk_nz, ru)) + arb(ah))
        rec = dict(key=list(key), m=m, m_json=b['m'], crude=crude, taylor=tay, Tub=min(crude, tay), norms=nr, delta=dl, ah=ah, wall=round(time.time() - tb, 1))
        jl_append('blocks.jsonl', rec); log('block', key, m, 'Tub', rec['Tub'], 'crude', crude, 'taylor', tay)
def stage_s2():
    H = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H)
    argv = sys.argv; sys.argv = [argv[0], 'noop3', 'ex9149']
    from famsdp import phis_q
    import kern as KM
    sys.argv = argv; d = 14
    def ph(p): return phis_q(np.array([math.sin(p), 0, math.cos(p), 0]))[0]
    # exact |phi_a(psi)|^2 as a quadratic in x = cos 2 psi: candidates (coefficients of 1, x, x^2) -- Wigner d^0, sqrt2 d^{1/2}, sqrt3 d^1 squared
    from fractions import Fraction as Fr
    cand = {'one': (Fr(1), Fr(0), Fr(0)), '1-x': (Fr(1), Fr(-1), Fr(0)), '1+x': (Fr(1), Fr(1), Fr(0)),
            '3((1+x)/2)^2': (Fr(3, 4), Fr(3, 2), Fr(3, 4)), '3((1-x)/2)^2': (Fr(3, 4), Fr(-3, 2), Fr(3, 4)), '3(1-x^2)/2': (Fr(3, 2), Fr(0), Fr(-3, 2)), '3x^2': (Fr(0), Fr(0), Fr(3)), 'zero': (Fr(0),) * 3}
    rng = np.random.default_rng(147); psis = list(rng.uniform(0, 2 * PI, 64)) + [0.0, PI / 4, PI / 2, PI]
    P2 = np.array([np.abs(ph(p)) ** 2 for p in psis]); xs = np.cos(2 * np.array(psis)); form = []
    for a_ in range(d):
        errs = {nm: float(np.abs(P2[:, a_] - (float(c0) + float(c1) * xs + float(c2) * xs * xs)).max()) for nm, (c0, c1, c2) in cand.items()}
        nm = min(errs, key=errs.get); srt = sorted(errs.values()); assert srt[0] < 1e-12 and srt[1] > 1e-2, (a_, errs); form.append(nm)
    S0i = int(np.load(os.path.join(H, 'results/k3/ex9149/X.npz'))['S0']); rem = [a_ for a_ in range(4) if a_ != S0i]
    from flint import ctx as _c; _c.prec = 300                  # |kh|^2 sums: exact (binary64 squares need 106 bits)
    Crow = {}; ncols = 0
    for key in KM.keys:
        I = KM.BLK[key]; ix = np.array(np.unravel_index(I, (d,) * 4)); row = np.ravel_multi_index(ix[rem], (d, d, d)); y = KM.kh[I]; ncols += len(I)
        for rr, aa, yy in zip(row.tolist(), ix[S0i].tolist(), y.tolist()):
            yy = complex(yy); Crow.setdefault(rr, [arb(0)] * d); Crow[rr] = list(Crow[rr]); Crow[rr][aa] += arb(yy.real) ** 2 + arb(yy.imag) ** 2
    best = arb(0); arg = None; vals = []
    for rr, cr in Crow.items():
        c0 = sum((cr[a_] * arb(cand[form[a_]][0].numerator) / cand[form[a_]][0].denominator for a_ in range(d)), arb(0))
        c1 = sum((cr[a_] * arb(cand[form[a_]][1].numerator) / cand[form[a_]][1].denominator for a_ in range(d)), arb(0))
        c2 = sum((cr[a_] * arb(cand[form[a_]][2].numerator) / cand[form[a_]][2].denominator for a_ in range(d)), arb(0))
        pts = [c0 - c1 + c2, c0 + c1 + c2]
        if lo(c2) < 0:
            xv = -c1 / (2 * c2)
            if up(xv) > -1 and lo(xv) < 1: pts.append(c0 - c1 * c1 / (4 * c2))
        if lo(c2) <= 0 <= up(c2): pts.append(c0 + abs(c1) + abs(c2))        # safe fallback if the sign of c2 is not resolved
        u_ = max(up(p) for p in pts); vals.append(u_)
        if u_ > up(best): best = arb(u_); arg = rr
    _c.prec = 106
    cf = np.array([float(Crow[arg][a_].mid()) for a_ in range(d)]); grid = max(float(cf @ (np.abs(ph(p)) ** 2)) for p in np.linspace(0, PI, 513))
    out = dict(S2_sup_ub=up(best), argrow=arg, forms=form, ncols=ncols, nrows=len(Crow), S2_grid_float_argrow=grid, S2_A128_float=4.1240814083542165, S2_pi2_float=4.111428885058031)
    json.dump(out, open(f'{SC}/s2.json', 'w'), indent=1); log('S2', json.dumps(out))
def stage_orth():
    import scipy.linalg as sl
    Z = np.load(os.path.join(HERE, 'data18', 'basis.npz')); Q = np.ascontiguousarray(np.hstack([Z[f'Q{i}'] for i in range(4)])); Pi1 = np.array(Z['Pi1']); del Z
    res = {}
    for nm, Xf in (('E', lambda: np.fromfile(os.environ.get('A160_E', '/tmp/ym35/a160/E.bin')).reshape(n, n)), ('Q', lambda: Q)):
        X = Xf(); m = X.shape[0]; fx = fro_ub(X); G = X.T @ X; G[np.diag_indices(G.shape[0])] -= 1.0
        dev = up(arb(fro_ub(G)) + (cdot(m) * arb(fx) ** 2 + 2 * arb(U) * (arb(fx) ** 2 + arb(G.shape[0]).sqrt())) * SAFE); del G, X
        res[nm] = dict(norm2_ub=up(1 + arb(dev)), dev_fro_ub=dev)                      # ||X||_2^2 = ||X^T X|| <= 1 + ||X^T X - I||_F
    assert np.array_equal(Pi1, Pi1.T); pn, pf = herm_op_ub(Pi1.astype(float)); res['Pi1'] = dict(norm_ub=pn, norm_float=pf, cube_ub=up(arb(pn) ** 3))
    json.dump(res, open(f'{SC}/orth.json', 'w'), indent=1); log('orth', json.dumps(res))
def stage_assemble():
    P = jl_read('perron.jsonl'); BL = jl_read('blocks.jsonl'); S2 = json.load(open(f'{SC}/s2.json')); OR = json.load(open(f'{SC}/orth.json'))
    Bj = json.load(open(os.path.join(HERE, 'a121_blocks.json')))['blocks']
    assert sorted(r['i'] for r in P) == list(range(16)) and all(r['ok'] and r.get('TQ7_ub') and r.get('P0_ub') for r in P), 'Perron cells incomplete or failed'
    assert len(BL) == 144 and all(r['m'] == r['m_json'] for r in BL)
    n00 = 1468; L = min(r['Re_lam0_lb'] for r in P); P0b = max(r['P0_ub'] for r in P); TQ = max(r['TQ7_ub'] for r in P)
    F00 = arb(c) * arb(P0b) + arb(n00 - 1).sqrt() * arb(TQ) / arb(L) ** 7
    F2 = F00 * F00; per = [('(0,0)', n00, up(F00))]
    for r in BL:
        Fb = (arb(r['Tub']) / arb(L)) ** 7; F2 += arb(r['m']) * Fb * Fb; per.append((str(tuple(r['key'])), r['m'], up(arb(r['m']).sqrt() * Fb)))
    assert sum(p[1] for p in per) == 38416
    fac = arb(OR['E']['norm2_ub']) * arb(OR['Q']['norm2_ub']) * arb(OR['Pi1']['cube_ub'])
    M = fac * (arb(S2['S2_sup_ub']) * F2.sqrt() + arb(tau) / arb(n).sqrt())
    from fractions import Fraction as Fr
    x = Fr(3, 16); N = 18; ali = (1 - x ** N) ** -2 - 1; tot = 2 * x * x / (1 - x) ** 4; ins = sum(a_ * (a_ - 1) * x ** (a_ + b_) for a_ in range(2, N) for b_ in range(N))
    Q_ = ali * ins + (tot - ins); Err = arb(Q_.numerator) / arb(Q_.denominator) / (arb.pi() / 128) ** 2
    out = dict(centre=list(TS), M_pi24_ub=up(M), L=L, P0_ub=P0b, TQ7_ub=TQ, F00_frob_ub=up(F00), sqrt_sum_mF2_ub=up(F2.sqrt()), S2_sup_ub=S2['S2_sup_ub'], orth_factor_ub=up(fac),
               err_per_direction_ub=up(M * Err), Err_per_unit_M=[lo(Err), up(Err)], vs_used=dict(M_used=1.0678e3, err_used=7.2e-5, M_ok=up(M) <= 1.0678e3, err_ok=up(M * Err) <= 7.2e-5),
               top_blocks=sorted(per, key=lambda p: -p[2])[:10], min_perron_margin=min(r['margin_lo'] for r in P),
               tag='U(1)-false; rigorous (verified binary64 + arb), stored binary64 data (Tk, kh, Pi1, Q, E) taken as exact inputs')
    json.dump(out, open(os.path.join(HERE, os.environ.get('A160_OUT', 'a160_M.json')), 'w'), indent=1); log('M', json.dumps(out))
if __name__ == '__main__':
    st = sys.argv[1]; log('start', st, sys.argv[2:])
    if st == 'tk': stage_tk()
    elif st == 'perron': stage_perron(*(int(x) for x in sys.argv[2:4]))
    elif st == 'blocks': stage_blocks()
    elif st == 's2': stage_s2()
    elif st == 'orth': stage_orth()
    elif st == 'assemble': stage_assemble()
    log('done', st)
