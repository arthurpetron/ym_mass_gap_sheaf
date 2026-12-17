# PORTED by cellchain/port.py from ../a150_rest_cert.py (A160); do not edit by hand -- edit the substitutions in cellchain/build_ports.py
"""A150 (a150_rest_cert.py): rigorous version of the 195 outside-S REST terms of the A140/A146 psi-curvature majorant, and recombination of the
per-layer arb surpluses with M(pi/24) <= 719.995 and err <= 4.675e-5 (A147).  U(1)-false.
Lemma R (proved).  X_k(psi) = E_L^T M(dl) W_P G_k(psi) W_P^T M(dl)^T E_L (dl = psi - pi/2), G_k = A0 + sum_{m=1..4} (cos m psi C_m + sin m psi S_m) (stored modes),
M(dl) = exp(dl Om) the exact transport (left translation by e^{j dl} on the spin <= 1 link features, threefold tensor, K-real basis): M orthogonal and
||Om||_op <= 6 (rep theory: on spin l the generator has eigenvalues 2 i m, |m| <= l <= 1, so <= 2 per link; three commuting links give <= 6).  Then
  X_k'' = E^T M [V'' ] M^T E with V = W_P G_k W_P^T and the product rule, so for every block B
  ||(X_k'')_B||_op <= ||E_L||^2 ||W||^2 ( ||G_k''|| + 4 w ||G_k'|| + 4 w^2 ||G_k|| ),  w = 6,
  ||G_k^(p)||_op <= sum_m m^p h_m,  h_0 = ||A0||_op, h_m = sqrt(||C_m||_op^2 + ||S_m||_op^2)  (Cauchy-Schwarz on each (cos, sin) pair),
  ||Y||_op <= ||Y||_F <= sqrt(#stored entries) max|y|   (odd modes [[0,B],[B^T,0]]: ||.||_op = ||B||_op <= ||B||_F).
  This is exactly A146's 'maxabs-crudeD2' formula (der(2) + 24 der(1) + 144 der(0)) times FAC = ||W||^2 max_L ||E_L||^2, which is certified here
  (||X||_2^2 <= 1 + ||X^T X - I||_F, verified binary64 + arb, a147_vf).  FAC also multiplies every other mode-space bound (K2op, K4op, Lemma-U EU and lemmaU rows).
Stored binary64 data (acc.bin, W.bin, layer witnesses) are exact inputs (A143-A148 convention).  Consistency check (numeric->rigorous on stored data): ||Omt||_op <= 6(1+1e-9).
Stages: orth | basis JA JB | combine.   Scratch /tmp/ym35/a150."""
import sys as _s, os as _o; _s.path.insert(0, _o.path.dirname(_o.path.abspath(__file__))); _s.path.insert(1, _o.path.dirname(_o.path.dirname(_o.path.abspath(__file__))))
import numpy as np, sys, os, json, math, time, inspect
import cellcfg as K; HERE = K.A18; sys.path.insert(0, HERE)
SC = f'{K.sd("a150")}'; os.makedirs(SC, exist_ok=True); t00 = time.time(); n = 2744
def mem(): return int(open('/proc/meminfo').read().split('MemAvailable:')[1].split()[0]) // 1024
def log(*a):
    import resource; print(*a, round(time.time() - t00, 1), 's rss', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024, 'MiB memavail', mem(), flush=True)
def orth_dev(X):
    from a147_vf import fro_ub, cdot, U, SAFE, up
    from flint import arb
    m = X.shape[0]; fx = fro_ub(X); G = X.T @ X; G[np.diag_indices(G.shape[0])] -= 1.0
    dev = up(arb(fro_ub(G)) + (cdot(m) * arb(fx) ** 2 + 2 * arb(U) * (arb(fx) ** 2 + arb(G.shape[0]).sqrt())) * SAFE); del G
    return dict(norm2_ub=up(1 + arb(dev)), dev_fro_ub=dev)
def stage_orth():
    from a147_vf import gram_op_ub
    W = np.fromfile(f'{K.AD}/W.bin').reshape(n, n); rW = orth_dev(W); del W
    O = np.fromfile(f'{K.sd("a139")}/Omt.bin').reshape(n, n); skew = float(np.abs(O + O.T).max()); ob, of = gram_op_ub(O); del O
    out = dict(W=rW, Omt=dict(op_ub=ob, op_float=of, max_abs_skew_defect=skew, ok=ob <= 6 * (1 + 1e-9)))
    json.dump(out, open(f'{SC}/orth.json', 'w'), indent=1); log('orth', json.dumps(out))
def stage_basis(JA, JB):
    import a116_lib as L6
    C = K.corners(JA, JB)   # cellcfg: edge corners (weight 2) + interior corners (weight 1), same insertion order as the C1 original
    E, r = L6.basis(C); res = orth_dev(np.ascontiguousarray(E)); res.update(JA=JA, JB=JB, rank=r, shape=list(E.shape)); del E
    open(f'{SC}/basis.jsonl', 'a').write(json.dumps(res) + '\n'); log('basis', json.dumps(res))
def stage_combine():
    from fractions import Fraction as Fr
    from flint import arb
    import flint; flint.ctx.prec = 53
    import c146_arb_inputs as A
    OR = json.load(open(f'{SC}/orth.json')); BS = [json.loads(l) for l in open(f'{SC}/basis.jsonl')]
    assert sorted((b['JA'], b['JB']) for b in BS) == sorted(A.LN), 'run basis for all 5 layers'
    assert OR['Omt']['ok']
    FAC = A.upper(arb(OR['W']['norm2_ub']) * arb(max(b['norm2_ub'] for b in BS)))
    mg = f'{SC}/merged.jsonl'
    with open(mg, 'w') as f:
        for fn in (f'{K.sd("a146")}/journal.jsonl', f'{K.sd("a148")}/journal.jsonl'): f.write(open(fn).read())
    A.JR = mg
    M147 = json.load(open(K.inp('a147_M.json'))); MNEW = M147['M_pi24_ub']; ENEW = M147['err_per_direction_ub']
    ES = inspect.getsource(A.exact_scalars); o1 = "Mq = Fr(10678, 10)"; assert ES.count(o1) == 1
    exec(compile(ES.replace(o1, f"Mq = Fr({MNEW!r})").replace('def exact_scalars(', 'def es150('), 'es150', 'exec'), A.__dict__)
    src0 = inspect.getsource(A.stage_combine)
    reps = [("sc = exact_scalars()", "sc = es150()"),
            ("K.out('a146_arb_inputs.json')", "OUT150"),
            ("ERR = arb(P.ERR)", f"ERR = arb({ENEW!r})"),
            ("cand.append((F_luS[k], 'lemmaU-arb'))", "cand.append((upper(arb(F_luS[k]) * FAC150), 'lemmaU-arb'))"),
            ("elif k in D2m and mode == 'arb': restv[k], restsrc[k] = D2m[k], 'maxabs-crudeD2'",
             "elif k in D2m and mode == 'arb': restv[k], restsrc[k] = upper(arb(D2m[k]) * FAC150 * R195X), 'maxabs-crudeD2-LemmaR'"),
            ("REST = sum(arb(v) for v in restv.values()); K4s = sum(arb(K4[k][0]) for k in AFF)",
             "REST = sum(arb(v) * (FAC150 if restsrc[kk] == 'K2op' else 1) for kk, v in restv.items()); K4s = sum(arb(K4[k][0]) for k in AFF) * FAC150; REST195[0] = (upper(sum([arb(v) for kk, v in restv.items() if restsrc[kk].startswith('maxabs')], arb(0))) if mode == 'arb' else REST195[0])"),
            ("K2t = {j: sum(arb(k[j] * (k[j] - 1)) / 2 * arb(K2[k][0]) for k in S_K) for j in (0, 1)}",
             "K2t = {j: sum(arb(k[j] * (k[j] - 1)) / 2 * arb(K2[k][0]) for k in S_K) * FAC150 for j in (0, 1)}"),
            ("s2 = (arb.pi() / 64) ** 2 / 8; ERR =", "EU = {j: (upper(arb(EU[j]) * FAC150) if mode == 'arb' else EU[j]) for j in (0, 1)}; s2 = (arb.pi() / 64) ** 2 / 8; ERR =")]
    src = src0
    for a, b in reps:
        assert src.count(a) == 1, a
        src = src.replace(a, b)
    src = src.replace('def stage_combine(', 'def combine150(')
    exec(compile(src, 'a146 combine (a150 patched)', 'exec'), A.__dict__)
    A.FAC150 = arb(FAC); A.REST195 = [None]; res = {}
    for tag, x in (('rigorous', 1), ('stress_REST195_x10', 10), ('stress_REST195_x100', 100)):
        A.R195X = arb(x); A.OUT150 = f'{SC}/combine_{tag}.json'; A.combine150(final=True); d = json.load(open(A.OUT150))['modes']['arb']
        res[tag] = dict(REST195_ub=A.REST195[0], REST_ub=d['REST_ub'], REST_sources=d['REST_sources'], K4_sum_ub=d['K4_sum_ub'], EU_ub=d['EU_ub'],
                        layers={L: v['min_surplus_lb'] for L, v in d['layers'].items()}, closes={L: v['closes'] for L, v in d['layers'].items()},
                        row_sources={L: v['row_sources'] for L, v in d['layers'].items()})
    out = dict(addendum=150, tag='U(1)-false; surplus rigorous* (float64) overall (m/Lam A116/A117, delta_L A128, A142, A123 still float64)',
               FAC=FAC, W=OR['W'], Omt=OR['Omt'], E_L=BS, M_used=MNEW, err_alias_used=ENEW, results=res, generated=time.strftime('%Y-%m-%dT%H:%M:%S%z'))
    json.dump(out, open(K.out('a150_rest.json'), 'w'), indent=1); log('A150', json.dumps({t: r['layers'] for t, r in res.items()}), 'FAC', FAC, 'REST195', res['rigorous']['REST195_ub'])
if __name__ == '__main__':
    import flint; flint.ctx.prec = 53
    st = sys.argv[1]; log('start', st, sys.argv[2:])
    if st == 'orth': stage_orth()
    elif st == 'basis': stage_basis(int(sys.argv[2]), int(sys.argv[3]))
    elif st == 'combine': stage_combine()
    log('done', st)
