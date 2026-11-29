import re, sys, collections
txt = open(sys.argv[1]).read().split('\n')
rows = collections.defaultdict(list); cur = None
for l in txt:
    m = re.match(r'(su2|u1) L=(\d+) tau=(\d+) R=\S+ \|V\|=(\d+) \|dV\|=(\d+)', l)
    if m: cur = m.groups(); rows[cur].append({}); continue
    if cur is None: continue
    for key, pat in [('m', r'magnetisation m = ([\d.]+)'), ('Y', r'Y_low \(split.*= ([-\d.]+)'),
                     ('Y2', r'eta = 1/5\)\s+= ([-\d.]+)'), ('cpu', r'cpu=([\d.]+)s maxrss=(\d+)')]:
        mm = re.search(pat, l)
        if mm: rows[cur][-1][key] = mm.groups() if key == 'cpu' else float(mm.group(1))
print("group L tau |V| |dV| | m(mean) | Y_low(eta=0.958) per seed | Y_low(eta=1/5) per seed | cpu s / maxrss MiB")
for k, v in rows.items():
    print(f"{k[0]:4s} {k[1]} {k[2]} {k[3]:4s} {k[4]:4s} | " +
          " ".join(f"{d.get('m',float('nan')):.3f}" for d in v) + " | " +
          " ".join(f"{d.get('Y',float('nan')):.3f}" for d in v) + " | " +
          " ".join(f"{d.get('Y2',float('nan')):.3f}" for d in v) + " | " +
          " ".join(f"{d['cpu'][0]}/{d['cpu'][1]}" for d in v if 'cpu' in d))
