"""Addendum 164 Part 3 (a164_recomb.py): rigorously propagate convention (b) (a164_conv_b.json)
and all 7 closed components of convention (a) (a164_conv_a.json) into BOTH C1 and C1+
(all 30 corner LMIs of a151/c151, accumulator DACC of a153/c153, and 5-layer surpluses of a155/c155).
Usage: CELL_CFG=cellchain/cells/C1.json ./run18.sh a164_recomb_C1 a164_recomb.py C1
       CELL_CFG=cellchain/cells/C1plus.json ./run18.sh a164_recomb_C1plus a164_recomb.py C1plus
U(1)-false; rigorous (verified binary64 + arb, 128-bit)."""
import os, sys, json, math, time, inspect, resource
import numpy as np
from flint import arb, ctx

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'cellchain'))
sys.path.insert(1, HERE)
H2 = '/workspace/push_wt/computations/p2opp_slice_tail_2026_12_02'
sys.path.insert(2, H2)

import cellcfg as K
import c146_arb_inputs as A
import c151_lmi_poly as P1
from a147_vf import gamA, up, lo, U, SAFE

ctx.prec = 128
n = 2744
PI = math.pi
tau = (1e-7 + 1e-8) * 285.7400595219444
LAYS = [(0, 1), (1, 2), (2, 4), (4, 6), (6, 8)]
LN = {(0, 1): 'L1', (1, 2): 'L2', (2, 4): 'L3', (4, 6): 'L4', (6, 8): 'L5'}
MO = ['A0', 'cos2', 'cos4', 'sin2', 'sin4', 'cos1', 'cos3', 'sin1', 'sin3']
FR = [0, 2, 4, 2, 4, 1, 3, 1, 3]
PAIRS = {1: (5, 7), 2: (1, 3), 3: (6, 8), 4: (2, 4)}
AFF = [(0, 0), (1, 0), (0, 1), (1, 1)]
CORN = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
t0 = time.time()

def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a): print(*a, f'{time.time()-t0:.1f}s rss={rss()}MiB memavail={mem()}MiB', flush=True)

def SK(): return [tuple(k) for k in json.load(open(f'{K.sd("a138")}/stage_split.json'))['S']]

def grid(JA, JB):
    L = f'{JA}_{JB}'; js = {}
    for f in (f'{K.sd("a138")}/layer_{L}.jsonl', f'{K.sd("a139")}/layer_{L}.jsonl'):
        if os.path.exists(f):
            for l in open(f): j = json.loads(l)['j']; js.setdefault(round(j, 12), ('row', j))
    rows = dict(js); aff = {}
    for l in open(f'{K.sd("a146")}/mix/aff_{L}.jsonl'): j = json.loads(l)['j']; aff.setdefault(round(j, 12), j)
    return {r: v[1] for r, v in rows.items()}, aff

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

def compute_bound_with_ab(SC155, convB, convA, cell_key, include_b, include_a):
    """Exact c155_fcert.stage_bound with convention (b) dM_2 and convention (a) dOmt + dQ_exact injected."""
    al = json.load(open(f'{SC155}/alpha.json'))
    g = gamA(n); u = arb(U)
    A_ = arb(al['alpha'])
    orth = json.load(open(f'{K.sd("a150")}/orth.json'))
    wn = arb(orth['W']['norm2_ub']).sqrt()
    aW = arb(al['aW'])

    dQ_exact = arb(convA['Q']['dQ_exact_2_ub']) if include_a else arb(0)
    if include_a:
        om = arb(convA['Omt_W'][cell_key]['Omt_ex_QW_op_ub'])
        dOmt = arb(convA['Omt_W'][cell_key]['dOmt_QW_F_ub']) + 12 * wn * wn * dQ_exact
    else:
        om = 6 * (1 + arb(1e-9))
        dOmt = arb(0)

    def cs(cf, cx, X):
        N, E = X; a = abs(arb(cf))
        return (a * N * (1 + u), a * E + abs(arb(cf) - cx) * (N + E) + u * a * N)
    def add(X, Y):
        return ((X[0] + Y[0]) * (1 + u), X[1] + Y[1] + u * (X[0] + Y[0]))
    def ad(X):
        N, E = X; t = (om + g * A_) * N
        # Exact Omt perturbation: ||(Omt_f - Omt_ex) X_ex||_F <= dOmt * (N + E), symmetric -> factor 2
        return (2 * t * (1 + u), 2 * g * A_ * N + 2 * om * E + 2 * dOmt * (N + E) + 2 * u * t)
    def d2pair(A_, B_, m):
        aA = ad(A_); aB = ad(B_); m2 = arb(m * m)
        P = add(add(cs(float(-m * m), -m2, A_), cs(float(2 * m), arb(2 * m), aB)), ad(aA))
        Q_ = add(add(cs(float(-m * m), -m2, B_), cs(float(2 * m), arb(2 * m), aA)), ad(aB))
        return P, Q_
    def comp(X, ew):
        N, E = X; ef, ee, b, e = ew['eta_f'], ew['eta_ex'], ew['beta'], ew['e']
        y = ef ** 2 * N + 2 * ef * g * b * N + g ** 2 * b ** 2 * N
        return ef * g * b * N + g * b * (ef * N + g * b * N) + ef ** 2 * E + (2 * ee + e) * e * (N + E) + u * y

    J = {x['key']: x for x in (json.loads(l) for l in open(f'{K.sd("a146")}/journal.jsonl')) if 'key' in x}
    NU = json.load(open(f'{SC155}/nu.json'))
    nu = {k: [arb(J[f'fro|{k[0]}_{k[1]}|M{i}']['fro_ub']) for i in range(9)] for k in SK()}
    nu.update({k: [arb(NU[f'{k[0]}_{k[1]}|M{i}']) for i in range(9)] for k in AFF})
    Bn = {(b['JA'], b['JB']): arb(b['norm2_ub']).sqrt() for b in (json.loads(l) for l in open(f'{K.sd("a150")}/basis.jsonl'))}
    FAC = arb(json.load(open(K.out('a150_rest.json')))['FAC'])

    dK2 = {}; dK4 = {}
    for k in SK() + AFF:
        Mi = [(nu[k][i], arb(0)) for i in range(9)]
        P0 = ad(ad(Mi[0]))
        PQ = {m: d2pair(Mi[a], Mi[b], m) for m, (a, b) in PAIRS.items()}
        dK2[k] = P0[1] + sum((((P[1] ** 2 + Q_[1] ** 2).sqrt()) for P, Q_ in PQ.values()), arb(0))
        if k in AFF:
            P40 = ad(ad(P0))
            PQ4 = {m: d2pair(PQ[m][0], PQ[m][1], m) for m in PAIRS}
            dK4[k] = P40[1] + sum((((P[1] ** 2 + Q_[1] ** 2).sqrt()) for P, Q_ in PQ4.values()), arb(0))
    dK2t = {j: FAC * sum((arb(k[j] * (k[j] - 1)) / 2 * dK2[k] for k in SK()), arb(0)) for j in (0, 1)}
    dK4s = FAC * sum((dK4[k] for k in AFF), arb(0))
    dREST = FAC * sum((dK2[k] for k in SK()), arb(0))

    mats = {(x['JA'], x['jr']): x for x in (json.loads(l) for l in open(f'{SC155}/mats.jsonl'))}
    out = {}
    for (JA, JB) in LAYS:
        rows, aff = grid(JA, JB); dEg = {0: {}, 1: {}}; dRowmax = arb(0); dC = arb(0); ewn = {}
        for jr in sorted(set(rows) | set(aff)):
            x = mats[(JA, jr)]; mn = arb(x['M_norm2_ub']).sqrt(); aM = arb(x['aM']); fE = arb(x['fro_E'])
            e_fl = g * aW * (mn * fE + g * aM * fE) + wn * g * aM * fE
            dM_2 = arb(convB['per_j'][repr(x['j'])]['dM_2_ub']) if include_b else arb(0)
            # EW error: float rounding e_fl + ||W||_2 * (dM_2 + 2*dQ_exact) * ||E||_2
            e = e_fl + wn * (dM_2 + 2 * dQ_exact) * Bn[(JA, JB)]
            mn_ex = arb(1) if include_a else (arb(convB['Q_stats']['q2_ub']) if include_b else mn)
            ee = wn * mn_ex * Bn[(JA, JB)]
            ew = dict(eta_ex=ee, eta_f=ee + e, beta=arb(x['beta']), e=e); ewn[jr] = up(e)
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
        out[LN[(JA, JB)]] = dict(dEg={str(jj): {str(r): up(v) for r, v in dEg[jj].items()} for jj in (0, 1)},
                                 dRow_max=up(dRowmax), dCorner_max=up(dC), pm_add=up(dC + hmax * dK4s + dREST), e_EW_max=max(ewn.values()))
    return dict(dK2t={str(j): up(v) for j, v in dK2t.items()}, dK4s=up(dK4s), dREST=up(dREST), layers=out)

def audit_corner_lmis(convB, convA, cell_key):
    """Verify all 30 corner LMIs remain strictly positive after adding convention (b) and (a) perturbations."""
    sd151 = K.sd('a151')
    S2 = arb(json.load(open(f'{K.sd("a147")}/s2.json'))['S2_sup_ub'])
    rows = [json.loads(l) for l in open(f'{sd151}/lmi.jsonl')]
    w_info = convA['witnesses_L'][cell_key]['per_corner']
    dPV_op = arb(convA['Pi1']['dPV_op_ub'])
    dkh_inf = arb(convA['kh']['dkh_inf_ub'])
    dQ_exact = arb(convA['Q']['dQ_exact_2_ub'])
    q2 = arb(convA['Q']['q2_ozaki_ub'])
    qn = q2.sqrt()
    dS_kh = arb(38416).sqrt() * dkh_inf * arb(3).sqrt()

    out_b = {}; out_ba = {}; out_x100 = {}
    min_m_orig = 1e9; min_m_b = 1e9; min_m_ba = 1e9; min_m_x100 = 1e9
    max_delta_b = 0.0; max_delta_ba = 0.0

    for r in rows:
        L = r['layer']; cn = r['corner']; m0 = arb(r['margin'])
        A_inf = json.load(open(f'{sd151}/A_{cn.replace("|", "_")}.json'))
        F_inf = json.load(open(f'{sd151}/F_{A_inf["tag"]}.json'))
        j = int(A_inf['j'])
        froA = arb(A_inf['froA']); eG = arb(A_inf['eG']); pP = arb(A_inf['pP']); eM = arb(A_inf['eM'])
        froLs = arb(w_info[cn]['fro_Ls'])
        fG_ub = froA + froLs + eG  # rigorous ||G_ex||_F <= ||A_c||_F + ||L_s||_F + eG
        froF_tot = arb(F_inf['froF_total'])

        # Convention (b) transport perturbation
        if j != 0:
            dM_2 = arb(convB['per_j'][repr(float(j))]['dM_2_ub'])
            mn_f = arb(A_inf['Mt_norm2']).sqrt()
            d_M_b = (mn_f + q2) * dM_2 * fG_ub
            d_M_ba = (mn_f + 1) * (dM_2 + 2 * dQ_exact) * fG_ub
        else:
            d_M_b = arb(0); d_M_ba = arb(0)

        # Convention (a) perturbations
        d_PVL = arb(w_info[cn]['e_PVL_F_ub'])
        M_ub = S2 * froF_tot + arb(tau) / arb(n).sqrt() + eM
        d_Pi1 = 2 * q2 * dPV_op * M_ub
        d_kh = q2 * (pP ** 3) * dS_kh * (2 * S2.sqrt() + dS_kh) * froF_tot
        d_Q = 2 * (qn + 1) * dQ_exact * fG_ub

        del_b = d_M_b * SAFE
        del_ba = (d_M_ba + d_PVL + d_Pi1 + d_kh + d_Q) * SAFE

        mb = lo(m0 - del_b); mba = lo(m0 - del_ba); mx100 = lo(m0 - 100 * del_ba)
        min_m_orig = min(min_m_orig, r['margin'])
        min_m_b = min(min_m_b, mb); min_m_ba = min(min_m_ba, mba); min_m_x100 = min(min_m_x100, mx100)
        max_delta_b = max(max_delta_b, up(del_b)); max_delta_ba = max(max_delta_ba, up(del_ba))
        out_b.setdefault(L, {})[cn] = mb
        out_ba.setdefault(L, {})[cn] = mba
        out_x100.setdefault(L, {})[cn] = mx100

    return dict(
        n_corners=len(rows),
        all_ok_b=min_m_b > 0,
        all_ok_ba=min_m_ba > 0,
        all_ok_x100=min_m_x100 > 0,
        min_margin_orig=min_m_orig,
        min_margin_b=min_m_b,
        min_margin_ba=min_m_ba,
        min_margin_x100=min_m_x100,
        max_delta_b=max_delta_b,
        max_delta_ba=max_delta_ba,
        margins_ba=out_ba,
    )

def compute_dacc_add(convA, cell_key):
    """Additional accumulator error delta_acc_add from closing Pi1, kh, Q, W (parity) in arb."""
    D3 = json.load(open(K.out('a153_acc.json')))
    PR = json.load(open(f'{K.sd("a153")}/prep.json'))
    S2 = arb(PR['S2']); qw = arb(PR['qw']); pP = arb(PR['pPi1'])
    wn = (1 + arb(convA['Omt_W'][cell_key]['dW_orth_ozaki_ub'])).sqrt()
    Gmax = arb(D3['node_fro_ub_max'])
    lam2d = arb(D3['Lambda2d']['factor_ub'])

    d_par_W = arb(convA['Omt_W'][cell_key]['d_par_W_2_ub'])
    dPV_op = arb(convA['Pi1']['dPV_op_ub'])
    dkh_inf = arb(convA['kh']['dkh_inf_ub'])
    dQ_exact = arb(convA['Q']['dQ_exact_2_ub'])
    dS_kh = arb(38416).sqrt() * dkh_inf * arb(3).sqrt()

    # Read max froF_tot across all 164 nodes
    froF_max = max(json.loads(l)['froF_tot'] for l in open(f'{K.sd("a153")}/nodes.jsonl'))

    d_par_node = (d_par_W + arb(0.5) * d_par_W * d_par_W) * Gmax
    d_Pi1_node = 2 * qw * qw * dPV_op * Gmax
    d_kh_node = 2 * qw * qw * (pP ** 3) * dS_kh * (2 * S2.sqrt() + dS_kh) * arb(froF_max)
    d_Q_node = 2 * (qw + dQ_exact * wn) * (dQ_exact * wn) * Gmax

    eps_add = (d_par_node + d_Pi1_node + d_kh_node + d_Q_node) * SAFE
    delta_acc_add = (arb(2 * 164).sqrt() * eps_add * lam2d) * SAFE
    return dict(
        d_par_node=up(d_par_node),
        d_Pi1_node=up(d_Pi1_node),
        d_kh_node=up(d_kh_node),
        d_Q_node=up(d_Q_node),
        eps_add_node=up(eps_add),
        delta_acc_add_ub=up(delta_acc_add),
        delta_acc_orig=D3['delta_acc_ub'],
    )

def run_combine_with(SC_tmp, B, X_dacc, scale_f):
    """Run unmodified c151_lmi_poly.stage_combine with injected DACC155 and DF155."""
    os.makedirs(SC_tmp, exist_ok=True)
    def DF155(JA, JB, ja, jb, rem, sps):
        b = B['layers'][LN[(JA, JB)]]; tot = arb(0)
        for j in (0, 1):
            dg = b['dEg'][str(j)]; tot += max(arb(dg[str(round(ja, 12))]), arb(dg[str(round(jb, 12))])) + rem * arb(B['dK2t'][str(j)])
        return tot + sps * sps / 8 * arb(b['pm_add'])

    src = inspect.getsource(P1.stage_combine)
    reps = [
        ("open(K.out('a151_lmi_poly.json'), 'w')", "open(OUT155, 'w')"),
        ("os.makedirs(f'{SC}/comb', exist_ok=True)", "os.makedirs(f'{SC155}/comb', exist_ok=True)"),
        ("open(f'{SC}/comb/{f_}', 'w')", "open(f'{SC155}/comb/{f_}', 'w')"),
        ("R5.SC = f'{SC}/comb'; R5.OUT151 = f'{SC}/comb/a150_style.json';",
         "srcR = srcR.replace(INJ_OLD, INJ_NEW); assert srcR.count('DF155') == 1 and srcR.count('DACC155') == 1; R5.SC = f'{SC155}/comb'; R5.OUT151 = f'{SC155}/comb/a150_style.json';"),
        ("out = dict(addendum=151,", "out = dict(addendum=164,"),
    ]
    for a_, b_ in reps:
        assert src.count(a_) == 1, a_
        src = src.replace(a_, b_)
    src = 'def combine164():' + src[len('def stage_combine():'):]
    P1.SC155 = SC_tmp; P1.OUT155 = f'{SC_tmp}/a151_style.json'; P1.INJ_OLD = "    src = src0\n"
    P1.INJ_NEW = (
        "    reps.append((\"sv = mm - e['PP'] - e['PQ'] ** 2 / den\", \"sv = mm - DACC155 - e['PP'] - e['PQ'] ** 2 / den\"))\n"
        "    reps.append((\"s2 * (ERR + sc['TAIL20'][j] + arb(EU[j]))\", \"s2 * (ERR * FAC150 + sc['TAIL20'][j] * FAC150 + arb(EU[j]))\"))\n"
        "    reps.append((\"+ REST + sc['ERR_psi'])\", \"+ REST + sc['ERR_psi'] * FAC150)\"))\n"
        "    reps.append((\"+ sps * sps / 8 * arb(pm[B]) for B in\", \"+ sps * sps / 8 * arb(pm[B]) + DFS155 * DF155(JA, JB, ja, jb, rem, sps) for B in\"))\n"
        "    src = src0\n"
    )
    exec(compile(src, 'a151 combine (a164 patched)', 'exec'), P1.__dict__)
    A.DF155 = DF155; A.DACC155 = X_dacc; A.DFS155 = arb(scale_f)
    P1.combine164()
    return json.load(open(P1.OUT155))['surplus']['rigorous']['layers']

def main():
    cell_key = sys.argv[1]  # 'C1' or 'C1plus'
    log('start a164_recomb', cell_key)
    convB = json.load(open(os.path.join(HERE, 'a164_conv_b.json')))
    convA = json.load(open(os.path.join(HERE, 'a164_conv_a.json')))
    SC155 = K.sd('a155f')
    SC_tmp = f'/tmp/ym35/a164/recomb_{cell_key}'
    D3 = json.load(open(K.out('a153_acc.json')))
    D5 = json.load(open(K.out('a150_rest.json')))
    A155 = json.load(open(K.out('a155_fcert.json')))
    FAC = arb(D5['FAC'])

    log('1. Auditing all 30 corner LMIs...')
    lmi_res = audit_corner_lmis(convB, convA, cell_key)
    log('  LMIs:', json.dumps({k: v for k, v in lmi_res.items() if k != 'margins_ba'}))
    assert lmi_res['all_ok_b'] and lmi_res['all_ok_ba'], 'corner LMI failed!'

    log('2. Computing accumulator DACC shift...')
    dacc_res = compute_dacc_add(convA, cell_key)
    log('  DACC shift:', json.dumps(dacc_res))

    log('3. Computing DF155 bounds (baseline, b-only, b+a)...')
    B_base = compute_bound_with_ab(SC155, convB, convA, cell_key, include_b=False, include_a=False)
    B_b = compute_bound_with_ab(SC155, convB, convA, cell_key, include_b=True, include_a=False)
    B_ba = compute_bound_with_ab(SC155, convB, convA, cell_key, include_b=True, include_a=True)

    X_orig = 2 * FAC * arb(D3['delta_acc_ub'])
    X_ba = 2 * FAC * (arb(D3['delta_acc_ub']) + arb(dacc_res['delta_acc_add_ub']))
    X_x100 = 2 * FAC * (arb(D3['delta_acc_ub']) + 100 * arb(dacc_res['delta_acc_add_ub']))

    log('4. Recombining 5-layer surpluses...')
    s_repro = run_combine_with(SC_tmp, B_base, X_orig, 1)
    s_b = run_combine_with(SC_tmp, B_b, X_orig, 1)
    s_ba = run_combine_with(SC_tmp, B_ba, X_ba, 1)
    s_b_x100 = run_combine_with(SC_tmp, B_b, X_orig, 100)
    s_x100 = run_combine_with(SC_tmp, B_ba, X_x100, 100)

    ref = A155['surplus_with_f']
    repro_err = max(abs(s_repro[L] - ref[L]) / ref[L] for L in ref)
    impact_b = {L: ref[L] - s_b[L] for L in ref}
    impact_ba = {L: ref[L] - s_ba[L] for L in ref}

    out = dict(
        addendum=164,
        cell=cell_key,
        tag='U(1)-false; rigorous (verified binary64 + arb, 128-bit + Ozaki); convention (b) closed, 7/8 of (a) closed (T_k open)',
        reproduce_A155_max_rel_diff=repro_err,
        corner_lmis=lmi_res,
        dacc_shift=dacc_res,
        surplus_A155_before=ref,
        surplus_closed_b_only=s_b,
        surplus_closed_b_and_a=s_ba,
        surplus_b_x100_stress=s_b_x100,
        surplus_x100_stress=s_x100,
        impact_b_only=impact_b,
        impact_b_and_a=impact_ba,
        closes_b_only={L: s_b[L] > 0 for L in ref},
        closes_b_and_a={L: s_ba[L] > 0 for L in ref},
        closes_b_x100_stress={L: s_b_x100[L] > 0 for L in ref},
        closes_x100_stress={L: s_x100[L] > 0 for L in ref},
        bound_summary_ba={L: {k: B_ba['layers'][L][k] for k in ('dRow_max', 'dCorner_max', 'pm_add', 'e_EW_max')} for L in ref},
        peak_rss_MiB=rss(),
        generated=time.strftime('%Y-%m-%dT%H:%M:%S%z'),
    )
    out_path = os.path.join(HERE, f'a164_recomb_{cell_key}.json')
    json.dump(out, open(out_path, 'w'), indent=1)
    log('SAVED', out_path)
    print('SUMMARY', cell_key, json.dumps({
        'repro_err': repro_err,
        'surplus_before': ref,
        'surplus_b': s_b,
        'surplus_ba': s_ba,
        'surplus_x100': s_x100,
        'impact_ba': impact_ba,
        'closes_ba': out['closes_b_and_a'],
        'closes_x100': out['closes_x100_stress'],
    }), flush=True)

if __name__ == '__main__':
    main()
