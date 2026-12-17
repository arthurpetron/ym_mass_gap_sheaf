# PORTED by cellchain/port.py from ../a155_fcert.py (A160); do not edit by hand -- edit the substitutions in cellchain/build_ports.py
"""A154 (a155_fcert.py): close convention (f) of Addendum 153 -- rigorous a-posteriori rounding bounds for the float-formed derived matrices of the A140/A146 chain, propagated
into the layer surpluses.  U(1)-false.  Stored binary64 inputs (acc.bin modes M_{k,i}, Omt, W, the layer bases E (L6.basis floats), the transport M = kop(u_left(dl))) stay convention (a)/(b).
Families (exactly as regenerated and certified in A144/A146; the certified numbers are op/Frobenius norms of the FLOAT matrices X_f):
  R  rows      X = sym(EW^T (sum_i cw_i M_{k,i}) EW),  k in S_K (20), every layer grid psi_j          (enter Eg with weight k_j (k_j - 1)/2)
  C  corners   Y = sym(EW^T Dg EW), Dg = G2 + 2 ad(G1) + ad(ad(G0)), G_a = sum_{k in AFF} sum_i (s^k c_a,i) M_{k,i}   (enter pm via max over corners)
  K2 pairs     P0 = ad(ad(M0)), (P_m, Q_m) = d2pair(M_cos, M_sin, m), k in S_K                     (enter K2t and REST, x FAC)
  K4 pairs     ad(ad(P0)), d2pair(P_m, Q_m, m), k in AFF                                               (enter K4s, x FAC)
  with ad(A) = fl(T + T^T), T = fl(Omt A); EW = fl(W^T fl(M^T E))[P].
Lemma (proved; standard gamma_n model, real dgemm/axpy, no underflow): track for each float matrix X_f an upper bound N >= ||X_f||_F and E >= ||X_f - X_ex||_F, X_ex the same formula in exact
arithmetic on the stored inputs and on the exact coefficients cos/sin(f psi_j), psi_j = pi/2 + j pi/16 (j the stored grid value):
  input M: (nu, 0), nu = arb Frobenius of the stored mode (A146 journal 'fro|k|Mi');  fl(c~ X): (|c~| N (1+u), |c~| E + |c~ - c| (N + E) + u |c~| N);  fl(X + Y): ((N1+N2)(1+u), E1 + E2 + u (N1 + N2));
  ad: t = (omega + g alpha) N, (2 t (1+u), 2 g alpha N + 2 omega E + 2 u t), omega >= ||Omt||_2 (A150: 6(1+1e-9)), alpha >= || |Omt| ||_2, g = gamma_2744;
  ||fl(A B) - A B||_F <= g || |A| |B| ||_F <= g ||A||_F || |B| ||_2;  EW error e <= g aW (mn fE + g aM fE) + wn g aM fE;  compression:
  E_Y = eta_f g beta N + g beta (eta_f N + g beta N) + eta_f^2 E + (2 eta_ex + e) e (N + E) + u y,  y = eta_f^2 N + 2 eta_f g beta N + g^2 beta^2 N,  with
  eta_ex = wn mn En >= ||EW_ex||_2, eta_f = eta_ex + e, beta >= || |EW_f| ||_2 (computed), and ||sym(Z) - S||_F <= ||Z - S||_F for symmetric S.
  Op norms <= Frobenius, so ||X_ex||_op <= cert(X_f) + E; K-values: delta K = E_P0 + sum_m hypot(E_Pm, E_Qm).
Propagation into e_B (all three blocks, every grid interval [ja, jb] of every layer):
  dE_B = sum_{j=0,1} [max(dEg_j(ja), dEg_j(jb)) + rem dK2t_j] + sps^2/8 (max_corner dY + max_i (h_i)^2/8 dK4s + dREST),
  dEg_j(jj) = sum_{k in S_K} k_j(k_j-1)/2 dRow(k, jj), dK2t_j = FAC sum_k k_j(k_j-1)/2 dK2(k), dK4s = FAC sum_AFF dK4, dREST = FAC sum_{S_K} dK2  -- injected into the unmodified A146/A150/A151
  recombination together with the A153 fixes (sharp C-acc shift, FAC on ERR/TAIL20/ERR_psi).  Corner LMIs (A149) carry their own full rounding budget already (a151: two_sided, orth_dev(M)).
Stages: alpha | nu | mats L (per layer: E, every grid j: M, EW stats) | bound | combine.  Scratch /tmp/ym35/a155f (jsonl, resumable)."""
import sys as _s, os as _o; _s.path.insert(0, _o.path.dirname(_o.path.abspath(__file__))); _s.path.insert(1, _o.path.dirname(_o.path.dirname(_o.path.abspath(__file__))))
import os, sys, json, math, time, gc, inspect, resource
import cellcfg as K; HERE = K.A18; sys.path.insert(0, HERE)
H2 = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'; sys.path.insert(0, H2)
import numpy as np
from flint import arb, ctx
SC = f'{K.sd("a155f")}'; os.makedirs(SC, exist_ok=True); t00 = time.time(); n = 2744; PI = math.pi
LAYS = [(0, 1), (1, 2), (2, 4), (4, 6), (6, 8)]; LN = {(0, 1): 'L1', (1, 2): 'L2', (2, 4): 'L3', (4, 6): 'L4', (6, 8): 'L5'}
MO = ['A0', 'cos2', 'cos4', 'sin2', 'sin4', 'cos1', 'cos3', 'sin1', 'sin3']; FR = [0, 2, 4, 2, 4, 1, 3, 1, 3]; PAIRS = {1: (5, 7), 2: (1, 3), 3: (6, 8), 4: (2, 4)}
AFF = [(0, 0), (1, 0), (0, 1), (1, 1)]; CORN = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
def log(*a): print(*a, round(time.time() - t00, 1), 's rss', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024, 'MiB memavail', int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024, 'MiB', flush=True)
def SK(): return [tuple(k) for k in json.load(open(f'{K.sd("a138")}/stage_split.json'))['S']]
def grid(JA, JB):
    L = f'{JA}_{JB}'; js = {}
    for f in (f'{K.sd("a138")}/layer_{L}.jsonl', f'{K.sd("a139")}/layer_{L}.jsonl'):
        if os.path.exists(f):
            for l in open(f): j = json.loads(l)['j']; js.setdefault(round(j, 12), ('row', j))
    rows = dict(js); aff = {}
    for l in open(f'{K.sd("a146")}/mix/aff_{L}.jsonl'): j = json.loads(l)['j']; aff.setdefault(round(j, 12), j)
    return {r: v[1] for r, v in rows.items()}, aff
def jl(fn): return [json.loads(l) for l in open(f'{SC}/{fn}')] if os.path.exists(f'{SC}/{fn}') else []
def stage_alpha():
    from a147_vf import nb_ub
    O = np.fromfile(f'{K.sd("a139")}/Omt.bin').reshape(n, n); _, fO, aO = nb_ub(O)
    W = np.fromfile(f'{K.AD}/W.bin').reshape(n, n); _, fW, aW = nb_ub(W)
    json.dump(dict(alpha=aO, fro_Omt=fO, aW=aW, fro_W=fW), open(f'{SC}/alpha.json', 'w')); log('alpha', aO, 'aW', aW)
def stage_nu():
    """arb Frobenius (fro_ub) of the 36 stored AFF modes M_{k,i} (read_mode of acc.bin: exact unpacking, no arithmetic)."""
    from a147_vf import fro_ub
    import c140_psi_term as P
    out = {}
    for k in AFF:
        for i in range(9): X = P.read_mode(k, i); out[f'{k[0]}_{k[1]}|M{i}'] = fro_ub(X); del X
    json.dump(out, open(f'{SC}/nu.json', 'w'), indent=1); log('nu', json.dumps(out))
def stage_mats(li):
    from a147_vf import nb_ub, fro_ub
    import a116_lib as L6
    from a114_lib import kop, u_left
    from c150_rest_cert import orth_dev
    JA, JB = LAYS[li]; done = {(x['JA'], x['jr']) for x in jl('mats.jsonl')}; rows, aff = grid(JA, JB); allj = dict(rows); allj.update(aff)
    todo = [r for r in sorted(allj) if (JA, r) not in done]
    if not todo: return
    C = K.corners(JA, JB)   # cellcfg: edge corners (weight 2) + interior corners (weight 1), same insertion order as the C1 original
    E, r = L6.basis(C); fE = fro_ub(E); log('basis', JA, JB, r, fE)
    ev = np.load(f'{K.AD}/ev.npy'); Pm = np.concatenate([np.where(ev > 0)[0], np.where(ev < 0)[0]]); W = np.fromfile(f'{K.AD}/W.bin').reshape(n, n)
    Mc = {x['jr']: x for x in jl('mats.jsonl')}
    for jr in todo:
        j = allj[jr]; dl = j * PI / 16; M, kb = kop(u_left(dl)[0]); M = np.ascontiguousarray(M)
        if jr in Mc: m2, aM = Mc[jr]['M_norm2_ub'], Mc[jr]['aM']
        else: m2 = orth_dev(M)['norm2_ub']; aM = nb_ub(M)[2]
        EW = np.ascontiguousarray((W.T @ (M.T @ E))[Pm]); del M; _, fEW, beta = nb_ub(EW); del EW; gc.collect()
        rec = dict(JA=JA, JB=JB, jr=jr, j=j, rank=r, fro_E=fE, M_norm2_ub=m2, aM=aM, fro_EW=fEW, beta=beta, is_row=jr in rows, is_aff=jr in aff)
        open(f'{SC}/mats.jsonl', 'a').write(json.dumps(rec) + '\n'); Mc[jr] = rec; log('mats', json.dumps(rec))
# ------------------------------------------------------------------ the (N, E) calculus
def ops():
    from a147_vf import gamA, U
    al = json.load(open(f'{SC}/alpha.json')); g = gamA(n); u = arb(U); om = 6 * (1 + arb(1e-9)); A_ = arb(al['alpha'])
    def cs(cf, cx, X): N, E = X; a = abs(arb(cf)); return (a * N * (1 + u), a * E + abs(arb(cf) - cx) * (N + E) + u * a * N)
    def add(X, Y): return ((X[0] + Y[0]) * (1 + u), X[1] + Y[1] + u * (X[0] + Y[0]))
    def ad(X): N, E = X; t = (om + g * A_) * N; return (2 * t * (1 + u), 2 * g * A_ * N + 2 * om * E + 2 * u * t)
    def d2pair(A, B, m):
        aA = ad(A); aB = ad(B); m2 = arb(m * m)
        P = add(add(cs(float(-m * m), -m2, A), cs(float(2 * m), arb(2 * m), aB)), ad(aA)); Q = add(add(cs(float(-m * m), -m2, B), cs(float(2 * m), arb(2 * m), aA)), ad(aB)); return P, Q
    def comp(X, ew):
        N, E = X; ef, ee, b, e = ew['eta_f'], ew['eta_ex'], ew['beta'], ew['e']
        y = ef ** 2 * N + 2 * ef * g * b * N + g ** 2 * b ** 2 * N
        return ef * g * b * N + g * b * (ef * N + g * b * N) + ef ** 2 * E + (2 * ee + e) * e * (N + E) + u * y
    return dict(cs=cs, add=add, ad=ad, d2pair=d2pair, comp=comp, g=g, u=u)
def coeffs(j):
    psi = PI / 2 + j * PI / 16; px = arb.pi() / 2 + arb(j) * arb.pi() / 16
    cw = [1.0, math.cos(2 * psi), math.cos(4 * psi), math.sin(2 * psi), math.sin(4 * psi), math.cos(psi), math.cos(3 * psi), math.sin(psi), math.sin(3 * psi)]
    cwx = [arb(1), (2 * px).cos(), (4 * px).cos(), (2 * px).sin(), (4 * px).sin(), px.cos(), (3 * px).cos(), px.sin(), (3 * px).sin()]
    c0 = [1.0 if f == 0 else (math.cos(f * psi) if 'cos' in MO[i] else math.sin(f * psi)) for i, f in enumerate(FR)]
    c1 = [0.0 if f == 0 else (-f * math.sin(f * psi) if 'cos' in MO[i] else f * math.cos(f * psi)) for i, f in enumerate(FR)]
    c2 = [-f * f * c0[i] for i, f in enumerate(FR)]
    x0 = [arb(1) if f == 0 else ((f * px).cos() if 'cos' in MO[i] else (f * px).sin()) for i, f in enumerate(FR)]
    x1 = [arb(0) if f == 0 else (-f * (f * px).sin() if 'cos' in MO[i] else f * (f * px).cos()) for i, f in enumerate(FR)]
    x2 = [-f * f * x0[i] for i, f in enumerate(FR)]
    return (cw, cwx), (c0, x0), (c1, x1), (c2, x2)
def stage_bound():
    from a147_vf import up
    O = ops(); cs, add, ad, d2pair, comp, g = O['cs'], O['add'], O['ad'], O['d2pair'], O['comp'], O['g']
    J = {x['key']: x for x in (json.loads(l) for l in open(f'{K.sd("a146")}/journal.jsonl')) if 'key' in x}
    NU = json.load(open(f'{SC}/nu.json')); nu = {k: [arb(J[f'fro|{k[0]}_{k[1]}|M{i}']['fro_ub']) for i in range(9)] for k in SK()}
    nu.update({k: [arb(NU[f'{k[0]}_{k[1]}|M{i}']) for i in range(9)] for k in AFF})
    al = json.load(open(f'{SC}/alpha.json')); orth = json.load(open(f'{K.sd("a150")}/orth.json')); wn = arb(orth['W']['norm2_ub']).sqrt(); aW = arb(al['aW'])
    Bn = {(b['JA'], b['JB']): arb(b['norm2_ub']).sqrt() for b in (json.loads(l) for l in open(f'{K.sd("a150")}/basis.jsonl'))}
    FAC = arb(json.load(open(K.out('a150_rest.json')))['FAC'])
    # K2 / K4
    dK2 = {}; dK4 = {}
    for k in SK() + AFF:
        Mi = [(nu[k][i], arb(0)) for i in range(9)]; P0 = ad(ad(Mi[0])); PQ = {m: d2pair(Mi[a], Mi[b], m) for m, (a, b) in PAIRS.items()}
        dK2[k] = P0[1] + sum((((P[1] ** 2 + Q[1] ** 2).sqrt()) for P, Q in PQ.values()), arb(0))
        if k in AFF:
            P40 = ad(ad(P0)); PQ4 = {m: d2pair(PQ[m][0], PQ[m][1], m) for m in PAIRS}
            dK4[k] = P40[1] + sum((((P[1] ** 2 + Q[1] ** 2).sqrt()) for P, Q in PQ4.values()), arb(0))
    dK2t = {j: FAC * sum((arb(k[j] * (k[j] - 1)) / 2 * dK2[k] for k in SK()), arb(0)) for j in (0, 1)}
    dK4s = FAC * sum((dK4[k] for k in AFF), arb(0)); dREST = FAC * sum((dK2[k] for k in SK()), arb(0))
    mats = {(x['JA'], x['jr']): x for x in jl('mats.jsonl')}; out = {}
    for (JA, JB) in LAYS:
        rows, aff = grid(JA, JB); dEg = {0: {}, 1: {}}; dRowmax = arb(0); dC = arb(0); ewn = {}
        for jr in sorted(set(rows) | set(aff)):
            x = mats[(JA, jr)]; mn = arb(x['M_norm2_ub']).sqrt(); aM = arb(x['aM']); fE = arb(x['fro_E'])
            e = g * aW * (mn * fE + g * aM * fE) + wn * g * aM * fE; ee = wn * mn * Bn[(JA, JB)]; ew = dict(eta_ex=ee, eta_f=ee + e, beta=arb(x['beta']), e=e); ewn[jr] = up(e)
            (cw, cwx), (c0, x0), (c1, x1), (c2, x2) = coeffs(x['j'])
            if jr in rows:
                for jj in (0, 1): dEg[jj][jr] = arb(0)
                for k in SK():
                    G = cs(cw[0], cwx[0], (nu[k][0], arb(0)))
                    for i in range(1, 9): G = add(G, cs(cw[i], cwx[i], (nu[k][i], arb(0))))
                    dr = comp(G, ew); dRowmax = max(dRowmax, dr)
                    for jj in (0, 1): dEg[jj][jr] += arb(k[jj] * (k[jj] - 1)) / 2 * dr
            if jr in aff:
                for sg in CORN:
                    Gs = []
                    for cf, cx in ((c0, x0), (c1, x1), (c2, x2)):
                        G = (arb(0), arb(0))
                        for k in AFF:
                            w = sg[0] ** k[0] * sg[1] ** k[1]
                            for i in range(9): G = add(G, cs(w * cf[i], w * cx[i], (nu[k][i], arb(0))))
                        Gs.append(G)
                    Dg = add(add(Gs[2], cs(2.0, arb(2), ad(Gs[1]))), ad(ad(Gs[0]))); dC = max(dC, comp(Dg, ew))
        aj = sorted(aff.values()); hmax = max(((arb(b) - arb(a)) * arb.pi() / 16) ** 2 / 8 for a, b in zip(aj, aj[1:]))
        out[LN[(JA, JB)]] = dict(dEg={str(jj): {str(r): up(v) for r, v in dEg[jj].items()} for jj in (0, 1)}, dRow_max=up(dRowmax), dCorner_max=up(dC), pm_add=up(dC + hmax * dK4s + dREST), e_EW_max=max(ewn.values()))
    res = dict(dK2={f'{k[0]}_{k[1]}': up(v) for k, v in dK2.items()}, dK4={f'{k[0]}_{k[1]}': up(v) for k, v in dK4.items()}, dK2t={str(j): up(v) for j, v in dK2t.items()}, dK4s=up(dK4s), dREST=up(dREST),
               layers=out, alpha=al['alpha'], aW=al['aW'], gamma_n=float(g.mid()))
    json.dump(res, open(f'{SC}/bound.json', 'w'), indent=1); log('bound', json.dumps({k: v for k, v in res.items() if k != 'layers'}), json.dumps({L: {kk: v[kk] for kk in ('dRow_max', 'dCorner_max', 'pm_add', 'e_EW_max')} for L, v in out.items()}))
def stage_combine():
    import c146_arb_inputs as A, c151_lmi_poly as P1
    B = json.load(open(f'{SC}/bound.json')); D3 = json.load(open(K.out('a153_acc.json'))); D5 = json.load(open(K.out('a150_rest.json')))
    X = 2 * arb(D5['FAC']) * arb(D3['delta_acc_ub']); LNr = {v: k for k, v in LN.items()}
    def DF155(JA, JB, ja, jb, rem, sps):
        b = B['layers'][LN[(JA, JB)]]; tot = arb(0)
        for j in (0, 1):
            dg = b['dEg'][str(j)]; tot += max(arb(dg[str(round(ja, 12))]), arb(dg[str(round(jb, 12))])) + rem * arb(B['dK2t'][str(j)])
        return tot + sps * sps / 8 * arb(b['pm_add'])
    src = inspect.getsource(P1.stage_combine)
    reps = [("open(K.out('a151_lmi_poly.json'), 'w')", "open(OUT155, 'w')"), ("os.makedirs(f'{SC}/comb', exist_ok=True)", "os.makedirs(f'{SC155}/comb', exist_ok=True)"),
            ("open(f'{SC}/comb/{f_}', 'w')", "open(f'{SC155}/comb/{f_}', 'w')"),
            ("R5.SC = f'{SC}/comb'; R5.OUT151 = f'{SC}/comb/a150_style.json';", "srcR = srcR.replace(INJ_OLD, INJ_NEW); assert srcR.count('DF155') == 1 and srcR.count('DACC155') == 1; R5.SC = f'{SC155}/comb'; R5.OUT151 = f'{SC155}/comb/a150_style.json';"),
            ("out = dict(addendum=151,", "out = dict(addendum=154,")]
    for a_, b_ in reps:
        assert src.count(a_) == 1, a_
        src = src.replace(a_, b_)
    src = 'def combine155():' + src[len('def stage_combine():'):]
    P1.SC155 = SC; P1.OUT155 = f'{SC}/a151_style.json'; P1.INJ_OLD = "    src = src0\n"
    P1.INJ_NEW = ("    reps.append((\"sv = mm - e['PP'] - e['PQ'] ** 2 / den\", \"sv = mm - DACC155 - e['PP'] - e['PQ'] ** 2 / den\"))\n"
                  "    reps.append((\"s2 * (ERR + sc['TAIL20'][j] + arb(EU[j]))\", \"s2 * (ERR * FAC150 + sc['TAIL20'][j] * FAC150 + arb(EU[j]))\"))\n"
                  "    reps.append((\"+ REST + sc['ERR_psi'])\", \"+ REST + sc['ERR_psi'] * FAC150)\"))\n"
                  "    reps.append((\"+ sps * sps / 8 * arb(pm[B]) for B in\", \"+ sps * sps / 8 * arb(pm[B]) + DFS155 * DF155(JA, JB, ja, jb, rem, sps) for B in\"))\n    src = src0\n")
    exec(compile(src, 'a151 combine (a155 patched)', 'exec'), P1.__dict__)
    A.DF155 = DF155; res = {}
    for tag, x, s in (('A153_reproduce', X, 0), ('with_f', X, 1), ('with_f_x100_stress', X, 100)):
        A.DACC155 = x; A.DFS155 = arb(s); P1.combine155(); d_ = json.load(open(P1.OUT155)); res[tag] = d_['surplus']['rigorous']['layers']
    a154 = json.load(open(K.out('a154_recomb.json')))['surplus_sharp']
    out = dict(addendum=154, tag='U(1)-false; rigorous (verified binary64 + arb); stored binary64 inputs convention (a), transport (b)', bound=B, surplus_A153_sharp=a154,
               reproduce_max_rel_diff=max(abs(res['A153_reproduce'][L] - a154[L]) / a154[L] for L in a154), surplus_with_f=res['with_f'], impact_f={L: a154[L] - res['with_f'][L] for L in a154},
               stress_x100=res['with_f_x100_stress'], closes={L: res['with_f'][L] > 0 for L in a154}, generated=time.strftime('%Y-%m-%dT%H:%M:%S%z'))
    json.dump(out, open(K.out('a155_fcert.json'), 'w'), indent=1); log('A155', json.dumps({k: out[k] for k in ('reproduce_max_rel_diff', 'surplus_with_f', 'impact_f', 'stress_x100', 'closes')}))
if __name__ == '__main__':
    st = sys.argv[1]; log('start', st, sys.argv[2:])
    if st == 'alpha': stage_alpha()
    elif st == 'nu': stage_nu()
    elif st == 'mats': stage_mats(int(sys.argv[2]))
    elif st == 'bound': stage_bound()
    elif st == 'combine': stage_combine()
    log('done', st)
