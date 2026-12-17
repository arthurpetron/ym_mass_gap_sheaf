# PORTED by cellchain/port.py from ../a146_budget.py (A160); do not edit by hand -- edit the substitutions in cellchain/build_ports.py
"""A146 (a146_budget.py): sensitivity budget of the A140/A145 layer surpluses w.r.t. every non-corner input.  U(1)-false.
Re-implements a140_psi_term.stage_final as a pure function of its inputs (reproduces A145 to rounding), with corner blocks = the A144/A145 arb values
(/tmp/ym35/a146/mix = copy of /tmp/ym35/a144/mix).  For each layer: decomposition of e_PP/e_PQ/e_QQ at the worst psi-interval, first-order sensitivities,
exact (bisection) maximal admissible absolute increase / relative scale for each input, and per-k what-ifs (Lemma-U F_k for an Eg row; crude Frobenius D2 for a
REST / K2_tt term).  Stage: budget [out.json].  numeric bookkeeping on float64 certificates (the budget itself certifies nothing)."""
import sys as _s, os as _o; _s.path.insert(0, _o.path.dirname(_o.path.abspath(__file__))); _s.path.insert(1, _o.path.dirname(_o.path.dirname(_o.path.abspath(__file__))))
import numpy as np, sys, os, json, math, time, resource, shutil
import cellcfg as K; HERE = K.A18; sys.path.insert(0, HERE); PI = math.pi
OD = f'{K.sd("a146")}'; os.makedirs(OD, exist_ok=True); MIX = f'{OD}/mix'
A8 = f'{K.sd("a138")}'; A9 = f'{K.sd("a139")}'; A0 = f'{K.sd("a140")}'; t00 = time.time()
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
def log(*a): print(*a, round(time.time() - t00, 1), 's rss', rss(), 'MiB memavail', mem(), flush=True)
if not os.path.exists(MIX): shutil.copytree(f'{K.sd("a144")}/mix', MIX)
import c140_psi_term as P
R = P.R; s = P.s; KL = P.KL; AFF = P.AFF
LAY = P.LAY
def load():
    ds = {tuple(json.loads(l)['k']): json.loads(l) for l in open(f'{A0}/dsup.jsonl')}
    d9 = {tuple(json.loads(l)['k']): json.loads(l)['K2op'] for l in open(f'{A9}/dsup.jsonl')}
    d4 = {tuple(json.loads(l)['k']): json.loads(l)['K4op'] for l in open(f'{A0}/dsup4.jsonl')}
    D2 = [float(x) for x in P.k2crude()]
    sp = json.load(open(f'{A8}/stage_split.json')); S = [tuple(k) for k in sp['S']]; EU = {int(j): v for j, v in sp['E_uniform_outside_S'].items()}
    lay = {}
    for (JA, JB), (nm, fj, dL, src) in LAY.items():
        a = json.load(open(os.path.join(HERE, fj))); b = a['res'][a['best']]
        gd = {}
        for l in open(f'{MIX}/aff_{JA}_{JB}.jsonl'):
            o = json.loads(l); gd.setdefault(round(o['j'], 12), []).append(o['cR'])
        g = sorted(((jj, {B: max(c[B] for c in cs) for B in ('PP', 'PQ', 'QQ')}) for jj, cs in gd.items() if len(cs) == 4), key=lambda x: x[0])
        rows = [json.loads(l) for l in open(f'{A8}/layer_{JA}_{JB}.jsonl')]
        if os.path.exists(f'{A9}/layer_{JA}_{JB}.jsonl'): rows += [json.loads(l) for l in open(f'{A9}/layer_{JA}_{JB}.jsonl')]
        cnt = {}
        for r_ in rows: cnt.setdefault(round(r_['j'], 12), set()).add(tuple(r_['k']))
        grid = sorted(j for j, ks in cnt.items() if set(S) <= ks)
        rows = [r_ for r_ in rows if round(r_['j'], 12) in grid and tuple(r_['k']) in S]
        lay[nm] = dict(JA=JA, JB=JB, sps=a['s_psi'], m=b['m'], Lam=b['Lam'], dL=dL, corners=g, rows=rows, grid=grid)
    rest = {k: (ds[k]['K2op'] if k in ds else (d9[k] if k in d9 else D2[i])) for i, k in enumerate(KL) if k not in AFF}
    rest_src = {k: ('a140' if k in ds else ('a139' if k in d9 else 'crudeD2')) for k in rest}
    return dict(ds=ds, d9=d9, d4=d4, D2=D2, S=S, EU=EU, lay=lay, rest=rest, rest_src=rest_src, K4={**{(0, 0): ds[(0, 0)]['K4op']}, **d4})
IN = load()
def base_params():
    return dict(rest=dict(IN['rest']), K4=dict(IN['K4']), EPS=P.err_psi(), ERR=P.ERR, TAIL20=P.TAIL20, EU=dict(IN['EU']),
                K2k={k: (IN['d9'][k] if k in IN['d9'] else IN['D2'][KL.index(k)]) for k in IN['S']}, row=None, corner_scale=1.0, dL_scale=1.0)
def wfac(k, j): return P.wfac(k, j)
def layer_eval(nm, p, detail=False):
    L = IN['lay'][nm]; mm, LL = L['m'] - p['dL_scale'] * L['dL'], L['Lam'] - p['dL_scale'] * L['dL']; sps = L['sps']; g = L['corners']
    K4 = sum(p['K4'].values()); REST = sum(p['rest'].values()); EPS = p['EPS']
    K2t = {j: sum(wfac(k, j) * p['K2k'][k] for k in IN['S']) for j in (0, 1)}
    comp = {}
    pm = {}
    for B in ('PP', 'PQ', 'QQ'):
        best = None
        for i in range(len(g) - 1):
            c = p['corner_scale'] * max(g[i][1][B], g[i + 1][1][B]); rem4 = ((g[i + 1][0] - g[i][0]) * PI / 16) ** 2 / 8 * K4
            if best is None or c + rem4 > best[0] + best[1]: best = (c, rem4)
        pm[B] = best[0] + best[1] + REST + EPS; comp[B] = dict(psi_corner=sps * sps / 8 * best[0], psi_K4rem=sps * sps / 8 * best[1], psi_REST=sps * sps / 8 * REST, psi_ERRpsi=sps * sps / 8 * EPS)
    epsi = {B: sps * sps / 8 * pm[B] for B in pm}
    rv = p['row'] or (lambda r_, B: r_['cR'][B])
    Eg = {}
    for jj in L['grid']:
        Eg[jj] = {}
        for j in (0, 1):
            Eg[jj][j] = {}
            for B in ('PP', 'PQ', 'QQ'):
                Eg[jj][j][B] = p['ERR'] + p['TAIL20'] + p['EU'][j] + sum(wfac(tuple(r_['k']), j) * rv(r_, B) for r_ in L['rows'] if round(r_['j'], 12) == jj)
    ints = []
    for ja, jb in zip(L['grid'], L['grid'][1:]):
        h = (jb - ja) * PI / 16; rem = h * h / 8
        e = {B: s * s / 8 * sum(max(Eg[ja][j][B], Eg[jb][j][B]) + rem * K2t[j] for j in (0, 1)) + epsi[B] for B in ('PP', 'PQ', 'QQ')}
        ints.append((P.surplus(e, mm, LL), ja, jb, e, rem))
    w = min(ints, key=lambda x: x[0])
    if not detail: return w[0]
    sv, ja, jb, e, rem = w
    for B in ('PP', 'PQ', 'QQ'):
        jmax = {j: (ja if Eg[ja][j][B] >= Eg[jb][j][B] else jb) for j in (0, 1)}
        comp[B].update(tt_ERR_alias=s * s / 8 * 2 * p['ERR'], tt_TAIL20=s * s / 8 * 2 * p['TAIL20'], tt_EU=s * s / 8 * (p['EU'][0] + p['EU'][1]),
                       tt_rows=s * s / 8 * sum(Eg[jmax[j]][j][B] - p['ERR'] - p['TAIL20'] - p['EU'][j] for j in (0, 1)), tt_K2rem=s * s / 8 * rem * (K2t[0] + K2t[1]), total=e[B])
    den = LL - mm - e['QQ']; x = e['PQ'] / den
    return dict(surplus=sv, worst=[ja, jb], e=e, m=mm, Lam=LL, den=den, x=x, dS_de=dict(PP=-1.0, PQ=-2 * x, QQ=-x * x), dS_dcommon=-(1 + x) ** 2, comp=comp,
                K2t=K2t, K4=K4, REST=REST, EPS=EPS, sps=sps)
def max_scale(nm, mk, lo=0.0, hi=1e4):
    if layer_eval(nm, mk(hi)) > 0: return hi
    for _ in range(80):
        mid = 0.5 * (lo + hi); lo, hi = (mid, hi) if layer_eval(nm, mk(mid)) > 0 else (lo, mid)
    return lo
def stage_budget(out):
    res = {}
    for nm in IN['lay']:
        p0 = base_params(); d = layer_eval(nm, p0, True); L = IN['lay'][nm]; c = d['dS_dcommon']; sps = d['sps']
        def mkK4(f): p = base_params(); p['K4'] = {k: v * f for k, v in p['K4'].items()}; return p
        def mkREST(f): p = base_params(); p['rest'] = {k: v * f for k, v in p['rest'].items()}; return p
        def mkEPS(f): p = base_params(); p['EPS'] *= f; return p
        def mkK2(f): p = base_params(); p['K2k'] = {k: v * f for k, v in p['K2k'].items()}; return p
        def mkERR(f): p = base_params(); p['ERR'] *= f; return p
        def mkROWS(f): p = base_params(); p['row'] = lambda r_, B: f * r_['cR'][B]; return p
        def mkEU(f): p = base_params(); p['EU'] = {j: v * f for j, v in p['EU'].items()}; return p
        def mkCOR(f): p = base_params(); p['corner_scale'] = f; return p
        def mkDL(f): p = base_params(); p['dL_scale'] = f; return p
        sc = {nmx: max_scale(nm, f) for nmx, f in (('K4op_sum', mkK4), ('REST_sum', mkREST), ('ERR_psi', mkEPS), ('K2_tt_all', mkK2), ('ERR_alias_7.2e-5', mkERR),
                                                   ('Eg_rows_all_S', mkROWS), ('E_U_outside_S', mkEU), ('psi_corners_all', mkCOR), ('delta_L', mkDL))}
        lin = dict(per_unit_ERR_psi=c * sps * sps / 8, per_unit_REST=c * sps * sps / 8, per_unit_K4op=c * sps * sps / 8 * max(((L['corners'][i + 1][0] - L['corners'][i][0]) * PI / 16) ** 2 / 8 for i in range(len(L['corners']) - 1)),
                   per_unit_e_psi_common=c, per_unit_EgPP_one_direction=-(s * s / 8), per_unit_EgPQ_one_direction=d['dS_de']['PQ'] * s * s / 8, per_unit_EgQQ_one_direction=d['dS_de']['QQ'] * s * s / 8)
        # per-k Eg-row what-if: replace the row (all grid points, all blocks) by the psi/block-free Lemma-U F_k (A138; float norms.npz)
        F = P.np.load(f'{K.sd("a136")}/norms.npz')['fro_max'][:, :, 0]; Fk = F[:, 0] + np.hypot(F[:, 1], F[:, 3]) + np.hypot(F[:, 2], F[:, 4]) + np.hypot(F[:, 5], F[:, 7]) + np.hypot(F[:, 6], F[:, 8])
        perk = {}
        for k in IN['S']:
            def mkF(f, k=k): p = base_params(); fk = float(Fk[KL.index(k)]); p['row'] = lambda r_, B: (fk if tuple(r_['k']) == k else r_['cR'][B]); return p
            def mkS(f, k=k): p = base_params(); p['row'] = lambda r_, B: (f * r_['cR'][B] if tuple(r_['k']) == k else r_['cR'][B]); return p
            rows_k = [r_ for r_ in L['rows'] if tuple(r_['k']) == k]
            contrib = max(s * s / 8 * sum(wfac(k, j) for j in (0, 1)) * r_['cR']['PP'] for r_ in rows_k)
            perk[str(k)] = dict(F_k=float(Fk[KL.index(k)]), max_row_PP=max(r_['cR']['PP'] for r_ in rows_k), e_PP_contrib=contrib,
                                surplus_if_lemmaU=layer_eval(nm, mkF(1)), max_scale_this_row=max_scale(nm, mkS))
        perrest = {}
        for k, v in IN['rest'].items():
            if v < 1e-12: continue
            def mkR(f, k=k): p = base_params(); p['rest'][k] = IN['D2'][KL.index(k)]; return p
            perrest[str(k)] = dict(K2op=v, src=IN['rest_src'][k], crude_D2=IN['D2'][KL.index(k)], surplus_if_crude=layer_eval(nm, mkR(1)))
        perk2 = {}
        for k in IN['S']:
            def mkC(f, k=k): p = base_params(); p['K2k'][k] = IN['D2'][KL.index(k)]; return p
            perk2[str(k)] = dict(K2op=p0['K2k'][k], crude_D2=IN['D2'][KL.index(k)], surplus_if_crude=layer_eval(nm, mkC(1)))
        res[nm] = dict(base={kk: vv for kk, vv in d.items()}, max_scale=sc, linear=lin, Eg_row_whatif=perk, REST_whatif=perrest, K2tt_whatif=perk2)
        log('BUDGET', nm, 'surplus %.6e' % d['surplus'], 'x %.4f' % d['x'], {kk: round(vv, 4) for kk, vv in sc.items()})
    json.dump(dict(addendum=146, tag='U(1)-false; numeric bookkeeping over float64/arb certificates', layers=res), open(out, 'w'), indent=1, default=str)
if __name__ == '__main__':
    if sys.argv[1] == 'budget': stage_budget(sys.argv[2] if len(sys.argv) > 2 else f'{OD}/budget.json')
