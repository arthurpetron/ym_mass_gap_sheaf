"""A160 (cellchain/build_ports.py): regenerates every cellchain/c1NN_*.py from the committed C1 originals with cellchain/port.py and the per-script substitution lists below
(the remaining C1 geometry/constants -> cellcfg).  Run: python3 cellchain/build_ports.py  (pure text processing; prints a JSON port report)."""
import os, sys, json
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from port import port
CORN_OLD = """    C = {'000': (f'{L6.S0}/G_00.bin', f'{L6.S0}/n00/L.bin', 2.0), '100': (f'{L6.S0}/G_10.bin', '/tmp/ym35/a116/n10t/L.bin', 2.0)}
    for t in ('01', '11'):
        for j in (JA, JB): C[f'{t}|{j}'] = (L6.gt(t, j), L6.wit(t, j), 1.0)
"""
CORN_NEW = """    C = K.corners(JA, JB)   # cellcfg: edge corners (weight 2) + interior corners (weight 1), same insertion order as the C1 original
"""
P = {}
P['a136_readout.py'] = ('c136_readout.py', [
    ("NN = 18; delta = PI / 128; rho = PI / 24; s = PI / 64", "NN = K.NN; delta = K.DELTA; rho = K.RHO; s = K.S", 1),
    ("M = 1.0678e3; tail = {0: 0.0, 1: 0.0}", "M = K.M; tail = {0: 0.0, 1: 0.0}", 1)])
P['a138_psi_cert.py'] = ('c138_psi_cert.py', [
    ("NN = 18; R = PI / 128; delta = PI / 128; rho = PI / 24; s = PI / 64", "NN = K.NN; R = K.R; delta = K.DELTA; rho = K.RHO; s = K.S", 1),
    ("ERR = 7.2e-5; TAIL20 = 1.9122e-6;", "ERR = K.ERR; TAIL20 = K.TAIL20;", 1),
    (CORN_OLD, CORN_NEW, 1),
    ("    A117 = {(0, 1): 'a117_cell_01.json', (1, 2): 'a117_cell_12.json', (2, 4): 'a117_cell_24.json', (4, 6): 'a117_cell_46.json', (6, 8): 'a117_cell_68.json'}\n",
     "    A117 = {(l['JA'], l['JB']): l['cell_json'] for l in K.LAYERS}\n", 1),
    ("""LAYERS = [('L1', PI / 2, 9 * PI / 16, 5.1847e-07, 4.5931e-05, 1.2689e-9, 2.2285e-7), ('L2', 9 * PI / 16, 5 * PI / 8, 6.4808e-07, 4.7472e-05, 1.2426e-9, 3.5231e-7),
          ('L3', 5 * PI / 8, 3 * PI / 4, 8.0667e-07, 4.7409e-05, 1.1688e-9, 7.2447e-8), ('L4', 3 * PI / 4, 7 * PI / 8, 8.0667e-07, 4.7084e-05, 1.0685e-9, 7.0334e-8),
          ('L5', 7 * PI / 8, PI, 8.0667e-07, 4.5214e-05, 1.0278e-9, 7.5072e-8)]""", "LAYERS = K.layer_rows()", 1),
    ("    DL = {(0, 1): 1.2689e-9, (1, 2): 1.2426e-9, (2, 4): 1.1688e-9, (4, 6): 1.0685e-9, (6, 8): 1.0278e-9}; res = {}\n",
     "    DL = {(l['JA'], l['JB']): l['delta_L'] for l in K.LAYERS}; res = {}\n", 1)])
P['a139_psi_unif.py'] = ('c139_psi_unif.py', [
    ("NN = 18; R = PI / 128; delta = PI / 128; s = PI / 64", "NN = K.NN; R = K.R; delta = K.DELTA; s = K.S", 1),
    ("ERR = 7.2e-5; TAIL20 = 1.9122e-6", "ERR = K.ERR; TAIL20 = K.TAIL20", 1),
    ("LAY = {(2, 4): ('L3', 'a117_cell_24.json', 1.1688e-9), (4, 6): ('L4', 'a117_cell_46.json', 1.0685e-9), (6, 8): ('L5', 'a117_cell_68.json', 1.0278e-9)}",
     "LAY = {(l['JA'], l['JB']): (l['name'], l['cell_json'], l['delta_L']) for l in K.LAYERS if l['tt'] == 'a139'}", 1),
    (CORN_OLD, CORN_NEW, 1)])
P['a140_psi_term.py'] = ('c140_psi_term.py', [
    ("R = PI / 128; RHO = PI / 24; NN = 18; MENV = 1.0678e3; s = PI / 64; ERR = 7.2e-5; TAIL20 = 1.9122e-6", "R = K.R; RHO = K.RHO; NN = K.NN; MENV = K.M; s = K.S; ERR = K.ERR; TAIL20 = K.TAIL20", 1),
    ("""LAY = {(0, 1): ('L1', 'a117_cell_01.json', 1.2689e-9, A8), (1, 2): ('L2', 'a117_cell_12.json', 1.2426e-9, A8),
       (2, 4): ('L3', 'a117_cell_24.json', 1.1688e-9, A9), (4, 6): ('L4', 'a117_cell_46.json', 1.0685e-9, A9), (6, 8): ('L5', 'a117_cell_68.json', 1.0278e-9, A9)}""",
     "LAY = {(l['JA'], l['JB']): (l['name'], l['cell_json'], l['delta_L'], A8 if l['tt'] == 'a138' else A9) for l in K.LAYERS}", 1),
    (CORN_OLD, CORN_NEW, 2)])
P['a141_dprime.py'] = ('c141_dprime.py', [("dl = PI / 128; s2 = 4.12408", "dl = K.DELTA; s2 = 4.12408", 1)])
P['a142_audit.py'] = ('c142_audit.py', [
    ("lam0c = A141['cen']['lam0']; s2 = 4.12408; dl = PI / 128", "lam0c = A141['cen']['lam0']; s2 = 4.12408; dl = K.DELTA", 1),
    ("eps = np.array([PI / 128 * (A121[k]['S0'] + A121[k]['S1']) for k in keys])", "eps = np.array([K.DELTA * (A121[k]['S0'] + A121[k]['S1']) for k in keys])", 1),
    ("h = PI / 128 / G", "h = K.DELTA / G", 1),
    ("t = (3 * PI / 4 + (2 * i + 1) * h, (2 * j + 1) * h)", "t = (K.TS[0] - K.DELTA + (2 * i + 1) * h, K.TS[1] - K.DELTA + (2 * j + 1) * h)", 1)])
P['a143_tasks.py'] = ('c143_tasks.py', [(CORN_OLD.replace('for j in (JA, JB): C[f\'{t}|{j}\'] = (L6.gt(t, j), L6.wit(t, j), 1.0)', 'for jj in (JA, JB): C[f\'{t}|{jj}\'] = (L6.gt(t, jj), L6.wit(t, jj), 1.0)'), CORN_NEW, 1)])
CORN_JJ = CORN_OLD.replace("for j in (JA, JB): C[f'{t}|{j}'] = (L6.gt(t, j), L6.wit(t, j), 1.0)", "for jj in (JA, JB): C[f'{t}|{jj}'] = (L6.gt(t, jj), L6.wit(t, jj), 1.0)")
P['a144_arb_corners.py'] = ('c144_arb_corners.py', [(CORN_JJ, CORN_NEW, 1)])
P['a146_arb_inputs.py'] = ('c146_arb_inputs.py', [(CORN_JJ, CORN_NEW, 1),
    ("    P = P_(); KLs = set(P.KL); q = Fr(3, 16); Mq = Fr(10678, 10)", "    K.assert_design(); P = P_(); KLs = set(P.KL); q = Fr(3, 16); Mq = Fr(10678, 10)", 1),
    ("'M(pi/24) <= 1.0678e3 (A125/A128) inside ERR_psi and TAIL20'", "'M(pi/24) <= Mq of exact_scalars (C1: 1.0678e3 A125/A128; replaced by the cell M_json bound in A149/A150 ports) inside ERR_psi and TAIL20'", 1)])
P['a146_budget.py'] = ('c146_budget.py', [])
P['a148_l1_tighten.py'] = ('c148_l1_tighten.py', [])
P['a149_recombine.py'] = ('c149_recombine.py', [
    ("json.load(open('a147_M.json'))", "json.load(open(K.inp('a147_M.json')))", 2),
    ("ERR_alias=err_alias if err_alias is not None else 7.2e-5", "ERR_alias=err_alias if err_alias is not None else K.ERR", 1)])
P['a150_rest_cert.py'] = ('c150_rest_cert.py', [(CORN_JJ, CORN_NEW, 1)])
P['a151_lmi_poly.py'] = ('c151_lmi_poly.py', [
    ("TAGS = {'c00': (0, 0), 'c10': (1, 0), 'c01': (0, 1), 'c11': (1, 1)}", "TAGS = K.TAGS151   # cellcfg corner_ab: t = (3pi/4 + a pi/64, b pi/64)", 1),
    ("LAYERS = {'L1': (0, 1), 'L2': (1, 2), 'L3': (2, 4), 'L4': (4, 6), 'L5': (6, 8)}", "LAYERS = {l['name']: (l['JA'], l['JB']) for l in K.LAYERS}", 1),
    ("LFILE = {'L1': 'a117_cell_01.json', 'L2': 'a117_cell_12.json', 'L3': 'a117_cell_24.json', 'L4': 'a117_cell_46.json', 'L5': 'a117_cell_68.json'}", "LFILE = {l['name']: l['cell_json'] for l in K.LAYERS}", 1),
    ("    JA, JB = LAYERS[L]; return ['000', '100'] + [f'{t}|{j}' for t in ('01', '11') for j in (JA, JB)]", "    JA, JB = LAYERS[L]; return list(K.corners(JA, JB))", 1),
    ("""def cn_info(cn):
    if cn == '000': return 'c00', 0
    if cn == '100': return 'c10', 0
    t, j = cn.split('|'); return ('c01' if t == '01' else 'c11'), int(j)
""", "def cn_info(cn): return K.cn_info(cn)\n", 1),
    ("    wp = f'{L6.S0}/n00/L.bin' if cn == '000' else ('/tmp/ym35/a116/n10t/L.bin' if cn == '100' else L6.wit(tg, jj))", "    wp = K.witness(cn)", 1),
    ("""JA, JB = LAYERS[L]; Cc = {'000': (f'{L6.S0}/G_00.bin', f'{L6.S0}/n00/L.bin', 2.0), '100': (f'{L6.S0}/G_10.bin', '/tmp/ym35/a116/n10t/L.bin', 2.0)}
    for t in ('01', '11'):
        for jj in (JA, JB): Cc[f'{t}|{jj}'] = (L6.gt(t, jj), L6.wit(t, jj), 1.0)
""", "JA, JB = LAYERS[L]; Cc = K.corners(JA, JB)\n", 1)])
P['a152_smooth.py'] = ('c152_smooth.py', [
    ("h = PI / 128 / G8; return (3 * PI / 4 + (2 * i + 1) * h, (2 * j + 1) * h)", "h = K.DELTA / G8; return (K.TS[0] - K.DELTA + (2 * i + 1) * h, K.TS[1] - K.DELTA + (2 * j + 1) * h)", 1)])
P['a153_acc_cert.py'] = ('c153_acc_cert.py', [("NN = 18; R = PI / 128; TS = (3 * PI / 4 + PI / 128, PI / 128)", "NN = K.NN; R = K.R; TS = K.TS", 1),
    # A161: zexact() had the C1 centre hard-coded; take the exact centre/radius from the cell config (C1 config -> identical expression values)
    ("pi = arb.pi(); t = (3 * pi / 4 + pi / 128, pi / 128); Rx = pi / 128",
     "pi = arb.pi(); _cx = lambda e: eval(e, {'PI': pi, 'pi': pi}) if isinstance(e, str) else arb(e); t = tuple(_cx(e) for e in K.CFG['centre']); Rx = _cx(K.CFG['delta'])", 1)])
P['a154_gamma.py'] = ('c154_gamma.py', [])
P['a154_recomb.py'] = ('c154_recomb.py', [])
P['a154_modefro.py'] = ('c154_modefro.py', [("os.path.join(HERE, 'a130_stream_psi.py')", "K.STREAM", 2),
    ("        if ci in (0, 6, 13): s |= {f[0], f[-1]}", "        NCH = len(chunks())\n        if ci in ((0, 6, 13) if NCH == 14 else (0, NCH // 2, NCH - 1)): s |= {f[0], f[-1]}   # C1 (14 chunks): exactly (0, 6, 13) as A154; other chunk counts: first, middle, last chunk", 1),
    ("for ci in range(14) for r in rows", "for ci in range(len(chunks())) for r in rows", 1)])
P['a155_fcert.py'] = ('c155_fcert.py', [(CORN_JJ, CORN_NEW, 1)])
P['a155_refold.py'] = ('c155_refold.py', [
    ("NSL = 259; SPLIT = 130", "NSL = 259; NPASS = int(os.environ.get('NPASS155', '2'))   # slab passes (C1: 2 -> 0..129, 130..258 as A155)", 1),
    ("def subset(P): return list(range(0, SPLIT)) if P == 0 else list(range(SPLIT, NSL))", "def subset(P): q = -(-NSL // NPASS); return list(range(P * q, min(NSL, (P + 1) * q)))", 1),
    ("os.path.join(HERE, 'a130_stream_psi.py')", "K.STREAM", 2)])
if __name__ == '__main__':
    only = sys.argv[1:]; rep = {}
    for src, (dst, subs) in P.items():
        if only and src not in only: continue
        r = port(src, dst, subs); rep[dst] = dict(n_paths=len(r['paths']), outs=r['outs'], inps=r['inps'], mods=r['mods'], n_subs=len(r['subs']), residual_paths=r['residual_paths'])
    print(json.dumps(rep, indent=1))
