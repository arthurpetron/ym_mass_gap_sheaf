"""A160 (cellchain/cellcfg.py): cell configuration for the parameterised A136-A155 certificate chain (cellchain/c1xx_*.py).
Select a cell with env CELLCFG=<path to JSON> (default: cellchain/cells/C1.json, which reproduces the original C1 paths/constants exactly).
JSON fields (all required unless noted):
  name, centre [t0, t1] (python expressions in PI), delta (cell half-width = torus radius R), N (torus grid), rho (polydisc radius of the M bound), s (cell width),
  acc_dir (accumulator dir), stream_script (accumulator source, for refold), chunks [[r0, r1], ...] (the exact chunk ranges used to build acc.bin),
  scratch {stage: dir} (per-stage scratch; missing stage -> scratch_root/stage), scratch_root, out_dir (JSON outputs, relative to a18/), inputs {name: path} (overrides of
  C1-specific input JSONs such as a117_cell_01.json -> the cell's own stage-2 tables), M_json (rigorous M bound JSON), E_bin, E_json (psi = pi/2 basis),
  edge_corners [[tag, G, W, weight]] (psi-free t1 = 0 corners), int_tags [tag_a, tag_b] (psi-dependent corners, t0-ordered), G_paths {tag: {j: path}}, W_paths {tag: {j: path}},
  layers [[name, JA, JB, cell_json, delta_L, tt_stage]] (tt_stage = 'a138' or 'a139': which stage certified the (t0, t1) grid for the layer),
  corner_t {tag: [t0, t1]} (python expressions; corner coordinates for the G'_poly corner LMIs / A128 shifts).
U(1)-false; configuration only."""
import os, json, math
PI = math.pi; HERE = os.path.dirname(os.path.abspath(__file__)); A18 = os.path.dirname(HERE)
CFGP = os.environ.get('CELLCFG', os.path.join(HERE, 'cells', 'C1.json')); CFG = json.load(open(CFGP))
def _ev(x): return float(eval(x, {'PI': PI, 'pi': PI, 'math': math})) if isinstance(x, str) else float(x)
NAME = CFG['name']; TS = tuple(_ev(x) for x in CFG['centre']); DELTA = _ev(CFG['delta']); R = DELTA; NN = int(CFG['N']); RHO = _ev(CFG['rho']); S = _ev(CFG['s'])
AD = CFG['acc_dir']; STREAM = os.path.join(A18, CFG['stream_script']); CHUNKS = [tuple(c) for c in CFG['chunks']]
_MJ = json.load(open(os.path.join(A18, CFG['M_json']))); M = float(CFG.get('M_override', _MJ['M_pi24_ub'])); ERR = float(CFG.get('ERR_override', _MJ['err_per_direction_ub']))
M_RIG = float(_MJ['M_pi24_ub']); ERR_RIG = float(_MJ['err_per_direction_ub'])   # the rigorous (verified binary64 + arb) values of M_json
def sd(stage):
    d = CFG.get('scratch', {}).get(stage) or os.path.join(CFG['scratch_root'], stage); os.makedirs(d, exist_ok=True); return d
OUTD = os.path.join(A18, CFG['out_dir']); os.makedirs(OUTD, exist_ok=True)
def out(name): return os.path.join(OUTD, name)
def inp(name):   # C1-specific input JSON -> this cell's file (relative to a18/ or absolute); default: the original a18/<name> (C1)
    p = CFG.get('inputs', {}).get(name, name); return p if os.path.isabs(p) else os.path.join(A18, p)
E_BIN = CFG['E_bin']; E_JSON = CFG['E_json']
EDGE = [(c[0], c[1], c[2], float(c[3])) for c in CFG['edge_corners']]; ITAGS = list(CFG['int_tags'])
def gpath(tag, j): return CFG['G_paths'][tag][str(int(j))]
def wpath(tag, j): return CFG['W_paths'][tag][str(int(j))]
def corners(JA, JB):
    """layer basis corner dict {label: (G, W, weight)} exactly as a117_cell / a138-a140 stage_layer build it (edge corners weight 2, interior corners weight 1)."""
    C = {t: (g, w, wt) for t, g, w, wt in EDGE}
    for t in ITAGS:
        for j in (JA, JB): C[f'{t}|{j}'] = (gpath(t, j), wpath(t, j), 1.0)
    return C
LAYERS = [dict(name=l[0], JA=int(l[1]), JB=int(l[2]), cell_json=l[3], delta_L=(float(l[4]) if l[4] is not None else float('nan')), tt=l[5]) for l in CFG['layers']]
LAYD = {(l['JA'], l['JB']): l for l in LAYERS}
def layer_rows():   # A138 LAYERS schema: (name, psi_a, psi_b, m, Lambda, delta_L, cell-test surplus) from this cell's stage-2 cell jsons (best res)
    R = []
    for l in LAYERS:
        a = json.load(open(os.path.join(A18, l['cell_json']))); b = a['res'][a['best']]
        R.append((l['name'], PI / 2 + l['JA'] * PI / 16, PI / 2 + l['JB'] * PI / 16, b['m'], b['Lam'], l['delta_L'], b['surplus']))
    return R
CORNER_T = {k: tuple(_ev(x) for x in v) for k, v in CFG.get('corner_t', {}).items()}
# G'_poly corner LMIs (A151 port): corner_ab {short tag: [a, b]} = integer offsets of the corner t = (3pi/4 + a pi/64, b pi/64) on the A151 lattice (exact in arb)
CORNER_AB = {k: (int(v[0]), int(v[1])) for k, v in CFG['corner_ab'].items()}; TAGS151 = {'c' + k: v for k, v in CORNER_AB.items()}
for _k, (_a, _b) in CORNER_AB.items():
    _t = CORNER_T.get(_k) or CORNER_T.get(_k + '0')
    assert _t is None or (abs(_t[0] - (3 * PI / 4 + _a * PI / 64)) < 1e-14 and abs(_t[1] - _b * PI / 64) < 1e-14), (_k, _t)
def cn_info(cn):   # A151 corner label -> (t-corner tag, psi grid index j): edge 'XY0' -> ('cXY', 0); interior 'XY|j' -> ('cXY', j)
    if '|' in cn: t, j = cn.split('|'); return 'c' + t, int(j)
    return 'c' + cn[:2], 0
def witness(cn):
    if '|' in cn: t, j = cn.split('|'); return wpath(t, j)
    return {t: w for t, g, w, wt in EDGE}[cn]
def assert_design():   # the exact-arithmetic scalars of A146 (q = 3/16, 18 x 18 grid, K = 20, R = pi/128, s = pi/64) are hard-wired there; refuse other designs
    assert NN == 18 and abs(DELTA - PI / 128) < 1e-15 and abs(RHO - PI / 24) < 1e-15 and abs(S - PI / 64) < 1e-15, describe()
def tail_K(K=20):
    """K-tail (A136 formula) per direction for this grid: sum over grid pairs k0 + k1 > K of k_j (k_j - 1) M rho^-|k| delta^(|k|-2) (float; the arb version is a160_err.py)."""
    x = DELTA / RHO; return M * sum(a * (a - 1) * x ** (a + b) for a in range(NN) for b in range(NN) if a + b > K) / DELTA ** 2
TAIL20 = float(CFG.get('TAIL20', tail_K(20)))
def describe(): return dict(cfg=CFGP, name=NAME, TS=TS, DELTA=DELTA, N=NN, RHO=RHO, S=S, AD=AD, M=M, ERR=ERR, TAIL20=TAIL20, layers=[l['name'] for l in LAYERS])
