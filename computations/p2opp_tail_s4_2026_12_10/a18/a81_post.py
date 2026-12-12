"""A81 post: compact E0 = (3pi/4, 0) node summary (a81_e0_fiber.json) from /tmp/ym35/a81 node res.json files + run18 logs.  U(1)-false, rigorous* (float) node LBs."""
import json, os, math
HERE = os.path.dirname(os.path.abspath(__file__)); S = '/tmp/ym35/a81'; out = dict(point='E0', t=[3 * math.pi / 4, 0.0], U1='U(1)-false', label='rigorous* (float) single-node LBs; R=16 fiber NOT run (time)', nodes=[])
for q, warm in (('q0', 'A77 V_pi0 psi=0 node'), ('q4', 'A77 V_pi0 psi=pi/2 node'), ('q1', 'E0 q0 node')):
    f = os.path.join(S, 'n_E0_' + q, 'res.json')
    if not os.path.exists(f): continue
    d = json.load(open(f)); res = open(os.path.join(HERE, 'logs', 'admm81_E0_%s.res' % q)).read().split('peakRSS_KiB=')[-1].split()[0]
    out['nodes'].append(dict(node=q, psi_over_pi=d['psi'] / math.pi, warm=warm, best=d['best'], iters=d['iters'], wall_s=d['wall_s'], maxrss_MiB=d['maxrss_MiB'], peakRSS_KiB=int(res)))
json.dump(out, open(os.path.join(HERE, 'a81_e0_fiber.json'), 'w'), indent=1)
print(json.dumps([(n['node'], n['best']['LB'], n['best']['UB'], n['iters'], round(n['wall_s'])) for n in out['nodes']]))
