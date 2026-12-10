"""Addendum 10: block_comb_v3.py (Addendum 8, Lemma V3) generalised to a MIXED truncation: end steps (slice 1 and 8) at S_e, interior steps at S_i.
Every constant is attached to the truncated step(s) it covers: vertex v[S], vertex2 v2[(S_s,S_o)], edge e[S_i], end-2 end2[S_e], absorbed eps_L1[S], orphan eps[S].
Admissibility is unchanged (Lemmas V, V2, V3 are per-block statements whose constants depend only on which k_> sits in the block).
Rule tail (orders > NFLOAT): Addendum-4 rule with per-step constants (even owners (a,1),(a,7) own one end and one interior step; odd-link orphans are end steps).
usage: block_comb_mixed.py consts.json NOPT NFLOAT out.json     (consts.json: exact decimal strings)"""
import itertools, json, sys, time, resource, math
from fractions import Fraction as Fr
C = json.load(open(sys.argv[1])); NOPT = int(sys.argv[2]); NFLOAT = int(sys.argv[3]); OUT = sys.argv[4]
Se, Si = int(C['Se']), int(C['Si'])
def F_(x): return Fr(x)
v = {int(k): F_(x) for k, x in C['v'].items()}; eps = {int(k): F_(x) for k, x in C['eps'].items()}; eL = {int(k): F_(x) for k, x in C['epsL1'].items()}
e = F_(C['edge']); end2 = F_(C['end2']); v2 = {tuple(sorted(int(t) for t in k.split(','))): F_(x) for k, x in C['v2'].items()}
L = 4; T = 8
steps = [(a, i) for a in range(L) for i in range(1, T+1)]
def Sof(s): return Se if s[1] in (1, T) else Si
def ends(s):
    a, i = s; return [x for x in [(a, i-1), (a, i)] if 1 <= x[1] <= T-1]
def inc(x):
    a, i = x; return [(a, i), (a, i+1)]
def adj(x, y):
    return (x[1] == y[1] and (x[0]-y[0]) % L in (1, L-1)) or (x[0] == y[0] and abs(x[1]-y[1]) == 1)
def blocks_for(s, A):
    a, i = s; out = []
    for x in ends(s):
        o = [t for t in inc(x) if t != s][0]
        if o not in A: out.append((v[Sof(s)], frozenset([x]), frozenset([s])))
        else: out.append((v2[tuple(sorted((Sof(s), Sof(o))))], frozenset([x]), frozenset([s, o])))
    if 2 <= i <= T-1: out.append((e, frozenset(ends(s)), frozenset([s])))
    if i in (1, T):
        j = 1 if i == 1 else T-1; jj = 2 if i == 1 else T-2
        out.append((end2, frozenset([(a, j), (a, jj), ((a-1) % L, j), ((a+1) % L, j)]), frozenset([s])))
    return out
def valid(blk, A):
    c, V, cov = blk
    if not cov <= A: return False
    for x in V:
        for t in inc(x):
            if t in A and t not in cov: return False
    return True
def mincost(A, flt=False):
    cv = (lambda q: float(q)) if flt else (lambda q: q)
    A = frozenset(A); best = [cv(Fr(1))]
    for s in A: best[0] = best[0]*cv(eps[Sof(s)])
    order = sorted(A); need = []
    def leaf_ok(blocks, L1):
        for x in L1:
            for (c, V, cov) in blocks:
                if x in V: return False
                if sum(1 for y in V if adj(x, y)) > 1: return False
        for (c, V, cov) in blocks:
            if sum(1 for x in L1 if any(adj(x, y) for y in V)) > 1: return False
        return True
    def rec(idx, covered, used, blocks, L1, cost):
        while idx < len(order) and order[idx] in covered: idx += 1
        if idx == len(order):
            if cost < best[0] and leaf_ok(blocks, L1) and all(any(V == frozenset([y]) and cov == frozenset([o]) for (c, V, cov) in blocks) for (o, y) in need):
                best[0] = cost
            return
        s = order[idx]
        for blk in blocks_for(s, A):
            c, V, cov = blk
            if cov & covered or not valid(blk, A): continue
            if any(x == y or adj(x, y) for x in V for y in used): continue
            if any(x in V for x in L1): continue
            rec(idx+1, covered | cov, used | V, blocks + [blk], L1, cost*cv(c))
        for x in ends(s):
            o = [t for t in inc(x) if t != s][0]
            if x in used or x in L1 or any(adj(x, y) for y in L1): continue
            if o in A:
                far = [y for y in ends(o) if y != x]
                if not far: continue
                need.append((o, far[0]))
                rec(idx+1, covered | {s}, used, blocks, L1 | {x}, cost*cv(eL[Sof(s)]))
                need.pop()
            else:
                rec(idx+1, covered | {s}, used, blocks, L1 | {x}, cost*cv(eL[Sof(s)]))
        rec(idx+1, covered | {s}, used, blocks, L1, cost*cv(eps[Sof(s)]))
    rec(0, frozenset(), frozenset(), [], frozenset(), cv(Fr(1)))
    return best[0]
def pmul(p, q):
    r = [Fr(0)]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q): r[i+j] += x*y
    return r
def padd(p, q):
    n = max(len(p), len(q)); return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]
def rule_poly():
    u_even = [Fr(0), v[Se] + v[Si], v2[tuple(sorted((Se, Si)))]]     # owner (a,1), a even: steps 1 (end) and 2 (interior)
    u_odd = [Fr(0), 2*v[Si], v2[(Si, Si)]]                          # owner (a,2), a odd: steps 2, 3
    ev = [a for a in range(L) if a % 2 == 0]; od = [a for a in range(L) if a % 2 == 1]
    F = [Fr(0)]
    for Eu_ in itertools.product([0, 1], repeat=len(ev)):
        for Ou_ in itertools.product([0, 1], repeat=len(od)):
            for R in itertools.product([0, 1], repeat=len(od)):
                p = [Fr(1)]
                for x in Eu_:
                    if x: p = pmul(p, u_even)
                for x in Ou_:
                    if x: p = pmul(p, u_odd)
                Eu = dict(zip(ev, Eu_)); Ou = dict(zip(od, Ou_))
                for a, r in zip(od, R):
                    if r:
                        free = (not Ou[a]) and (not Eu[(a-1) % L]) and (not Eu[(a+1) % L])
                        p = pmul(p, [Fr(0), v[Se] if free else eps[Se]])
                F = padd(F, p)
    n_mid = (L//2)*(T//2) + (L//2)*(T//2-1) - 2*(L//2) - 2*(L//2)
    P = pmul(F, F); base = padd([Fr(1)], u_odd)
    for _ in range(n_mid): P = pmul(P, base)
    P[0] -= 1
    return P, n_mid
t0 = time.time()
P, n_mid = rule_poly()
assert P[0] == 0 and len(P) == 33
O = []
for n in range(1, NOPT+1):
    O.append(sum((mincost(A) for A in itertools.combinations(steps, n)), Fr(0)))
    print('order', n, float(O[-1]), 'cpu', time.process_time(), flush=True)
for n in range(NOPT+1, NFLOAT+1):
    O.append(Fr(sum(mincost(A, True) for A in itertools.combinations(steps, n))*(1+1e-9)))
    print('order', n, float(O[-1]), '(float)', 'cpu', time.process_time(), flush=True)
tail = sum(P[NFLOAT+1:], Fr(0))
E = sum(O, Fr(0)) + tail
Ef = float(E)*(1+1e-15)
shift = 2*math.log((1+Ef)/(1-Ef)) if Ef < 1 else float('inf')
out = dict(consts=C, NOPT=NOPT, NFLOAT=NFLOAT, opt_order_sums=[float(x) for x in O], rule_order_sums=[float(x) for x in P[1:]], rule_E=float(sum(P, Fr(0))),
           rule_tail_above_NFLOAT=float(tail), E_upper=Ef, Delta_shift_upper=shift*(1+1e-12), Delta_model_needed=6.30 - shift*(1+1e-12),
           cpu_s=time.process_time(), maxrss_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024)
json.dump(out, open(OUT, 'w'), indent=1)
print(json.dumps({k: out[k] for k in ('opt_order_sums', 'rule_tail_above_NFLOAT', 'rule_E', 'E_upper', 'Delta_shift_upper', 'Delta_model_needed', 'cpu_s', 'maxrss_MiB')}, indent=0))
print('rule order sums (1..8):', [float(x) for x in P[1:9]])
