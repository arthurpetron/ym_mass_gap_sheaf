"""A44 sec. 3 (copy of schur43.py, A43, applied to the 6 remaining pi/16 intervals I_10..I_15 covering [5pi/8, pi]; usage: [IV=..] schur44.py 16 -> schur44_g16.json.
Node matrices / D2 stand-ins are read from prep44.json (A44 midpoints j = 11, 13, 15; even nodes A8_k from prep43 unless an A44 top-up improved them; D16_k, k = 10..15).
Everything else (Schur-complement Lambda, original-basis full-eigvalsh LMI re-verification, E_Schur, surplus, model counts) is IDENTICAL to A43.)
A43 sec. 2: test of the Schur-Complement Decoupled Chord Theorem (proved, A43) on the already-built t1 = 0 edge grids (S = 2, c0 = 0.715, psi = pi/2, Thm J).
usage: [LC=.. FR=.. IV=i,j TAG=sfx] schur43.py 8|16  -> schur43_g8.json (8 intervals [k pi/8, (k+1) pi/8], k = 0..7) / schur43_g16.json (10 intervals [j pi/16, (j+1) pi/16] on [0, 5pi/8]).
Per interval [a, b]: A_a = G'_a + L_a, A_b = G'_b + L_b (prep43.py; certified A41/A42 witnesses), A_mid = (A_a + A_b)/2 = E diag(w) E^T (full eigh).
For each spectral cutoff Lc: P = span{E_i : w_i < Lc} (rank r), Q = I - P.  For m = f * min(m_a, m_b) (f grid): EXACT max Lambda with A_x >= m P + Lambda Q is
Lambda_x(m) = m + lmin(S_x(m)), S_x(m) = D - C^T B^{-1} C the Schur complement of A_x - m I in the E basis (B = P-block > 0, C = PQ-block, D = QQ-block)
[A - m I >= delta Q  <=>  delta <= lmin(S) given B > 0].  Lambda = m + (1 - 1e-3) min_x lmin(S_x) and then lmin(A_x - m P - Lambda Q) >= 0 is RE-VERIFIED in the
ORIGINAL basis by full eigvalsh (rigorous* float).  Remainders E_XY = (h^2/8) max_{stand-ins} ||X D2 Y||_op with D2 = finite-difference second-derivative
matrices at the interval's endpoints (h-grid; endpoint 0 -> node 1, last -> previous node; SAME local convention as A41/A42; NUMERIC stand-in for sup_s ||X G''(s) Y||).
E_Schur = E_PP + E_PQ^2 / (Lambda - m - E_QQ) (needs Lambda - m > E_QQ); Weyl (A41/A42) E_Weyl = (h^2/8) max ||D2||_op.  Surplus = m - E_Schur (CONDITIONAL on the stand-ins).
Sec. 2c (g8): model refinement count n_k = least n with m - E_PP/n^2 - (E_PQ/n^2)^2/(Lambda - m - E_QQ/n^2) > 0 assuming sub-node witnesses keep (m, Lambda) (conjectural model).
Scratch only in /tmp/ym35/a43.  Nothing binary written."""
import numpy as np, scipy.linalg as sl, sys, os, json, time, resource, gc
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
os.environ.setdefault('DATA25', os.path.join(HERE, 'data27', 'kc00')); os.environ.setdefault('BTAG', 'kc00')
from common25 import n, res
g = int(sys.argv[1]); SCR = '/tmp/ym35/a43'; t00 = time.time(); P43 = json.load(open(os.path.join(HERE, 'prep43.json'))); P44 = json.load(open(os.path.join(HERE, 'prep44.json'))); assert g == 16
LC = [float(x) for x in os.environ.get('LC', '5e-5,2e-4,1e-3,5e-3,2e-2').split(',')]; FR = [float(x) for x in os.environ.get('FR', '0.5,0.8,0.9,0.95,0.98').split(',')]
TAG = os.environ.get('TAG', ''); IV = os.environ.get('IV')
if g == 8:
    h = np.pi / 8; NI = 8; Dn = 'D8'; Dmax = 7
    def Ap(k): return f'{SCR}/A8_{k}.bin', P43['nodes8'][str(k)]['lmin_full']
else:
    h = np.pi / 16; NI = 16; Dn = 'D16'; Dmax = 15
    def Ap(j): N = P44['nodes8'][str(j // 2)] if j % 2 == 0 else P44['nodes16'][str(j)]; return N['A'], N['lmin_full']
c8 = h * h / 8
def ld(p): return np.fromfile(p, dtype=np.float64).reshape(n, n)
def opn(A): e = np.linalg.eigvalsh(A); return float(max(abs(e[0]), abs(e[-1])))
def sym(A): return 0.5 * (A + A.T)
def schur_lmin(At, r, m):
    B = At[:r, :r] - m * np.eye(r); cf = sl.cho_factor(B, lower=True, check_finite=False); C = At[:r, r:]; Y = sl.cho_solve(cf, C, check_finite=False)
    S = At[r:, r:] - C.T @ Y; del Y; S[np.diag_indices_from(S)] -= m; S = sym(S)
    v = sl.eigh(S, eigvals_only=True, subset_by_index=[0, 0], driver='evr', overwrite_a=True, check_finite=False); return float(v[0])
def ncount(m, Lam, EPP, EPQ, EQQ, nmax=40):
    for k in range(1, nmax + 1):
        a, b, c = EPP / k ** 2, EPQ / k ** 2, EQQ / k ** 2
        if Lam - m - c > 0 and m - a - b * b / (Lam - m - c) > 0: return k
    return None
outp = os.path.join(HERE, f'schur44_g{g}{TAG}.json'); out = dict(grid=g, h=h, Lc=LC, fractions=FR, intervals=[])
for i in ([int(x) for x in IV.split(',')] if IV else range(10, NI)):
    ti = time.time(); (pa, ma), (pb, mb) = Ap(i), Ap(i + 1); mmin = min(ma, mb); sd = sorted({max(1, i), min(Dmax, i + 1)})
    Aa = ld(pa); Ab = ld(pb); Am = 0.5 * (Aa + Ab); w, E = sl.eigh(Am, overwrite_a=True, check_finite=False); del Am
    At = [sym(E.T @ (Aa @ E)), sym(E.T @ (Ab @ E))]; del Aa, Ab; gc.collect()
    Dt = []
    for k in sd:
        D = ld(f'/tmp/ym35/a44/{Dn}_{k}.bin'); Dt.append(sym(E.T @ (D @ E))); del D
    EW = c8 * max(P44[Dn][str(k)] for k in sd)
    rec = dict(i=i, I=[i * h, (i + 1) * h], m_a=ma, m_b=mb, m_min=mmin, D2_standins=sd, E_Weyl=EW, weyl_surplus=mmin - EW, w_low=[float(x) for x in w[:6]], cands=[])
    for Lc in LC:
        r = int(np.sum(w < Lc))
        if r == 0 or r >= n: rec['cands'].append(dict(Lc=Lc, rank=r, skipped=True)); continue
        PP = max(opn(X[:r, :r]) for X in Dt); PQ = max(float(np.sqrt(max(np.linalg.eigvalsh(X[:r, r:] @ X[:r, r:].T)[-1], 0))) for X in Dt); QQ = max(opn(X[r:, r:]) for X in Dt)
        EPP, EPQ, EQQ = c8 * PP, c8 * PQ, c8 * QQ; scan = []
        for f in FR:
            m = f * mmin; dl = min(schur_lmin(X, r, m) for X in At); Lam = m + (1 - 1e-3) * dl; gap = Lam - m - EQQ
            ES = EPP + EPQ ** 2 / gap if gap > 0 else None
            scan.append(dict(f=f, m=m, delta_min=dl, Lam=Lam, Lam_minus_m_minus_EQQ=gap, E_Schur=ES, surplus=(m - ES) if ES is not None else None))
        ok = [s for s in scan if s['surplus'] is not None]
        best = max(ok, key=lambda s: s['surplus']) if ok else max(scan, key=lambda s: s['Lam_minus_m_minus_EQQ'])
        U = E[:, :r]; ver = []
        for p in (pa, pb):
            X = ld(p); X[np.diag_indices_from(X)] -= best['Lam']; X += (best['Lam'] - best['m']) * (U @ U.T); X = sym(X); ver.append(float(np.linalg.eigvalsh(X)[0])); del X
        c = dict(Lc=Lc, rank=r, PP=PP, PQ=PQ, QQ=QQ, E_PP=EPP, E_PQ=EPQ, E_QQ=EQQ, scan=scan, best=best, verify_lmin=ver, verified=min(ver) >= 0,
                 shrink=(EW / best['E_Schur']) if best['E_Schur'] else None, n_model=min([x for x in (ncount(s['m'], s['Lam'], EPP, EPQ, EQQ) for s in scan) if x is not None], default=None))
        rec['cands'].append(c); print('I', i, 'Lc', Lc, 'r', r, 'EPP', EPP, 'EPQ', EPQ, 'EQQ', EQQ, 'best', json.dumps(best), 'ver', ver, flush=True)
    good = [c for c in rec['cands'] if not c.get('skipped') and c['verified'] and c['best']['surplus'] is not None]
    if good:
        b = max(good, key=lambda c: c['best']['surplus']); rec['best'] = dict(Lc=b['Lc'], rank=b['rank'], m=b['best']['m'], Lam=b['best']['Lam'], E_PP=b['E_PP'], E_PQ=b['E_PQ'], E_QQ=b['E_QQ'],
            PQ_term=b['E_PQ'] ** 2 / b['best']['Lam_minus_m_minus_EQQ'], E_Schur=b['best']['E_Schur'], shrink=b['shrink'], surplus=b['best']['surplus'], passes=b['best']['surplus'] > 0, verify_lmin=b['verify_lmin'])
    else: rec['best'] = None
    nm = [c['n_model'] for c in rec['cands'] if not c.get('skipped') and c['n_model']]
    rec['n_schur_model'] = min(nm) if nm else None
    rec['n_weyl_model'] = next((k for k in range(1, 41) if mmin - EW / k ** 2 > 0), None)
    rec['wall_s'] = time.time() - ti; out['intervals'].append(rec); del At, Dt, E, w; gc.collect()
    print('INTERVAL', i, json.dumps(rec['best']), 'nS', rec['n_schur_model'], 'nW', rec['n_weyl_model'], 'wall', round(rec['wall_s']), flush=True); res(f'I{i}')
    json.dump(out, open(outp, 'w'), indent=1)
bs = [r['best'] for r in out['intervals']]
out['summary'] = dict(passes=[(b is not None and b['passes']) for b in bs], surplus=[(b['surplus'] if b else None) for b in bs], shrink=[(b['shrink'] if b else None) for b in bs],
    weyl_surplus=[r['weyl_surplus'] for r in out['intervals']], n_schur=[r['n_schur_model'] for r in out['intervals']], n_weyl=[r['n_weyl_model'] for r in out['intervals']])
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00)
json.dump(out, open(outp, 'w'), indent=1); print('DONE', json.dumps(out['summary']), flush=True); res('end')
