"""OPEN-BASE: pinned-face patterns of the unit cube up to the cube symmetry group (48 elements).
For each pattern P: dynamic links (not on any pinned face), interior vertices (not on any pinned face),
pinned vertices touched by dynamic links (no Gauss law), dimension of the gauge-fixed configuration space
(#dyn links - #interior vertices touched, as SU(2) factors), plaquettes with >=1 dynamic link, and the number of
independent face-holonomy classes of the pinned complex (adversary parameters after the gauge-class reduction P2)."""
import itertools, numpy as np
V = list(itertools.product((0, 1), repeat=3))
E = [(a, b) for a in V for b in V if a < b and sum(abs(x - y) for x, y in zip(a, b)) == 1]
F = []  # faces: (axis, value)
for ax in range(3):
    for val in (0, 1):
        F.append((ax, val))
def on_face(v, f): return v[f[0]] == f[1]
def edge_on_face(e, f): return on_face(e[0], f) and on_face(e[1], f)
def face_edges(f): return [e for e in E if edge_on_face(e, f)]
syms = []
for perm in itertools.permutations(range(3)):
    for flips in itertools.product((0, 1), repeat=3):
        syms.append((perm, flips))
def act_face(g, f):
    perm, flips = g; ax, val = f
    nax = perm.index(ax)
    return (nax, val ^ flips[nax])
def canon(P):
    return min(tuple(sorted(act_face(g, f) for f in P)) for g in syms)
seen = {}
for r in range(0, 7):
    for P in itertools.combinations(F, r):
        c = canon(P)
        seen.setdefault(c, P)
print(f'{len(seen)} classes of pinned-face sets')
rows = []
for c, P in sorted(seen.items(), key=lambda kv: (len(kv[0]), kv[0])):
    pinE = {e for f in P for e in face_edges(f)}
    dyn = [e for e in E if e not in pinE]
    pinV = {v for f in P for v in V if on_face(v, f)}
    intV = [v for v in V if v not in pinV and any(v in e for e in dyn)]
    dim = len(dyn) - len(intV)
    plaq = [f for f in F if f not in P and any(e in dyn for e in face_edges(f))]
    # pinned complex: edges pinE on vertices pinV; independent holonomy classes ~ cycle rank = |pinE| - |pinV| + #components
    comp = 0; seenv = set()
    adj = {v: set() for v in pinV}
    for (a, b) in pinE: adj[a].add(b); adj[b].add(a)
    for v in pinV:
        if v in seenv: continue
        comp += 1; st = [v]
        while st:
            x = st.pop()
            if x in seenv: continue
            seenv.add(x); st += list(adj[x])
    cyc = len(pinE) - len(pinV) + comp
    name = {0: 'none'}.get(len(P), '')
    rows.append((len(P), P, len(dyn), len(intV), dim, len(plaq), cyc))
    print(f'|P|={len(P)} P={P}: dyn links {len(dyn)}, interior vertices {len(intV)}, gauge-fixed SU(2)^{dim}, '
          f'unpinned plaquettes touching dyn {len(plaq)}, pinned cycle rank {cyc}')
