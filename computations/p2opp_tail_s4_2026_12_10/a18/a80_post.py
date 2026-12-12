"""A80 post: a80_reuse.json (V_pi0 witness reuse: 1-node touch-up at (pi-0.04,0.02), pure reuse at (pi-0.03,0.015)) + corner-fiber budget model.
rigorous* (float) per fiber, U(1)-false; budget numeric."""
import json, os, re, math
HERE = os.path.dirname(os.path.abspath(__file__)); S = '/tmp/ym35/a80'; L = os.path.join(HERE, 'logs'); pi = math.pi
def best(n):
    p = os.path.join(L, n + '.out')
    if not os.path.exists(p): return None
    b = [json.loads(x) for x in re.findall(r'^BEST (\{.*\})', open(p).read(), re.M)]; return b[-1] if b else None
def res(n):
    p = os.path.join(L, n + '.res')
    if not os.path.exists(p): return None
    t = open(p).read(); a = re.search(r'start (\S+)', t).group(1); m = re.search(r'exit=(\d+) end (\S+) peakRSS_KiB=(\d+)', t)
    from datetime import datetime
    return dict(peak_rss_MiB=int(m.group(3)) // 1024, wall_s=(datetime.fromisoformat(m.group(2)) - datetime.fromisoformat(a)).total_seconds()) if m else None
def fib(tag):
    p = S + '/fib_%s/fiber.json' % tag
    if not os.path.exists(p): return None
    f = json.load(open(p)); return {k: f.get(k) for k in ('R', 'fiber_LB', 'ncells_pos', 'ncells', 'chord_pl', 'sup_d2_G_bound', 'fail_cells')}
tests = []
pt = [pi - 0.04, 0.02]
t = dict(tag='Vn04', t=pt, dist_from_Vpi0=math.hypot(0.04, 0.02), A79_pure_reuse=dict(fiber_LB=-2.769617033751269e-07, ncells_pos=59, fail_cells=[23, 24, 31, 32, 33]),
         kbuild=dict(texb=res('texb80_Vn04'), build=res('build80_Vn04')))
t['touchup_psi_pi4'] = dict(admm=best('admm80_Vn04_q5'), run=res('admm80_Vn04_q5'), fiber=fib('Vn04_t1'), fiber_run=res('fiber80_Vn04_t1'))
if fib('Vn04_t2'): t['touchup_psi_3pi16'] = dict(admm=best('admm80_Vn04_q3'), run=res('admm80_Vn04_q3'), fiber=fib('Vn04_t2'), fiber_run=res('fiber80_Vn04_t2'))
tests.append(t)
tests.append(dict(tag='Vn03', t=[pi - 0.03, 0.015], dist_from_Vpi0=math.hypot(0.03, 0.015), witnesses='V_pi0 7 nodes (A77/A78), zero ADMM', fiber=fib('Vn03'), fiber_run=res('fiber80_Vn03'),
                  kbuild=dict(texb=res('texb80_Vn03'), build=res('build80_Vn03'))))
# corner-fiber budget model (numeric): corners on a square grid of spacing a = sqrt(2) * reach over Delta_2D (area pi^2/4), per-corner cost measured.
AREA = pi ** 2 / 4; model = []
def cost(tag, nodes_admm):
    kb = t['kbuild']; c = (kb['texb']['wall_s'] + kb['build']['wall_s']) if kb['texb'] and kb['build'] else 180.0
    return c
kb = tests[0]['kbuild']; kcost = (kb['texb']['wall_s'] + kb['build']['wall_s']) if kb['texb'] and kb['build'] else None
fcost = tests[1]['fiber_run']['wall_s'] if tests[1].get('fiber_run') else None
tu = tests[0]['touchup_psi_pi4']; tucost = tu['run']['wall_s'] if tu.get('run') else None
for label, reach, extra in (('pure reuse, reach 0.0224 (A79 certified)', 0.0224, 0.0),
                            ('pure reuse, reach 0.0335 (if Vn03 positive)', 0.0335, 0.0),
                            ('1-node touch-up, reach 0.0447', 0.0447, tucost or 0.0),
                            ('2-node touch-up, reach 0.0447', 0.0447, 2 * (tucost or 0.0))):
    a = math.sqrt(2) * reach; ncorner_per_anchor = None
    # anchors (full 7-node ADMM, ~7 x 4 min) every 2*reach in each direction; each anchor serves corners within the reach disk
    nanch = AREA / (2 * reach) ** 2
    per = (kcost or 180) + (fcost or 150) + extra
    model.append(dict(rule=label, reach=reach, n_points=nanch, sec_per_point=per, hours=nanch * per / 3600))
out = dict(label='rigorous* (float) per fiber; budget model numeric', U1='U(1)-false', tests=tests, corner_budget_model=model,
           model_note='one fiber point per (2 reach)^2 square of Delta_2D (area pi^2/4); each point costs k-build + R=16 fiber (+ touch-up ADMM nodes); the witnesses it reuses must come from a solved anchor within reach (anchor cost not included, anchors are ~1 per 4-9 points); reach measured only at V_pi0 (hardest A75 vertex), so this is a model, not a cover.')
json.dump(out, open(os.path.join(HERE, 'a80_reuse.json'), 'w'), indent=1)
print(json.dumps(out)[:3000])
