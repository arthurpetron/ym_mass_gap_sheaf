"""A79 post: small JSON summaries of the I1 R=16 fiber (a79_i1_fiber.json) and the V_pi0 witness-reuse reach test (a79_vnear_reuse.json). rigorous* (float), U(1)-false."""
import json, os, re
HERE = os.path.dirname(os.path.abspath(__file__)); S = '/tmp/ym35/a79'; L = os.path.join(HERE, 'logs')
def best(n):
    t = open(os.path.join(L, n + '.out')).read(); b = [json.loads(x) for x in re.findall(r'^BEST (\{.*\})', t, re.M)]; return b[-1] if b else None
def peak(n):
    t = open(os.path.join(L, n + '.res')).read(); m = re.search(r'peakRSS_KiB=(\d+)', t); return int(m.group(1)) // 1024 if m else None
nodes = [dict(psi_over_pi=0.0, solved_in='a77', LB=1.360e-6), dict(psi_over_pi=0.5, solved_in='a76', LB=2.171e-6)]
for nm, p in (('q1', 0.0625), ('q2', 0.125), ('q3', 0.1875), ('q5', 0.25), ('q6', 0.375)):
    bb = best('admm79_I1_' + nm); nodes.append(dict(psi_over_pi=p, solved_in='a79', LB=bb['LB'], UB=bb['UB'], LB_it=bb['LB_it'], peak_rss_MiB=peak('admm79_I1_' + nm)))
nodes.sort(key=lambda d: d['psi_over_pi'])
f = json.load(open(S + '/fib_I1_R16/fiber.json'))
o = dict(label='rigorous* (float)', U1='U(1)-false', point='I1=(pi/2,pi/4)', c=0.715, nodes=nodes, **{k: f[k] for k in ('R', 'fiber_LB', 'ncells_pos', 'ncells', 'chord_pl', 'sup_d2_G_bound', 'fail_cells')})
json.dump(o, open(os.path.join(HERE, 'a79_i1_fiber.json'), 'w'), indent=1)
rr = []
for tag, pt in (('Vn04', [3.141592653589793 - 0.04, 0.02]), ('Vn02', [3.141592653589793 - 0.02, 0.01])):
    p = S + '/fib_%s/fiber.json' % tag
    if os.path.exists(p):
        f = json.load(open(p)); rr.append(dict(tag=tag, t=pt, dist_from_Vpi0=(((pt[0] - 3.141592653589793) ** 2 + pt[1] ** 2) ** 0.5), witnesses='V_pi0 7 nodes (A77/A78), zero ADMM iterations',
                                              **{k: f.get(k) for k in ('R', 'fiber_LB', 'ncells_pos', 'ncells', 'chord_pl', 'sup_d2_G_bound', 'fail_cells', 'wall_s')}))
json.dump(dict(label='rigorous* (float) per fiber', U1='U(1)-false', tests=rr), open(os.path.join(HERE, 'a79_vnear_reuse.json'), 'w'), indent=1)
print(json.dumps(o)[:600]); print(json.dumps(rr)[:900])
