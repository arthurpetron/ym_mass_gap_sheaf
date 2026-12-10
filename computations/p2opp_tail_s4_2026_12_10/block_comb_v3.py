"""v3: as block_comb_hybrid.py plus absorbed L1 vertices (Lemma V3, Addendum 8).
Hybrid rigorous bound on E_S = sum_{A != empty} c(A) (Addendum 8).
For |A| <= NOPT: c(A) = minimal cost over admissible Lemma-V2 block assignments (vertex, vertex2, edge, end-2, orphan), exhaustive.
For |A| > NOPT:  c(A) = the Addendum-4 rule cost (V_odd owners + orphans), summed in closed form by the degree-marked polynomial
    E_rule(t) = F(t)^2 (1 + 2 g t + g2 t^2)^{n_mid} - 1, keeping only the coefficients of t^n, n > NOPT.
Both choices are admissible for every A, so E_S <= sum_{n<=NOPT} O_n + sum_{n>NOPT} R_n.  Exact rational arithmetic (Fractions).
usage: block_comb_v3.py S v v2 e end2 eps NOPT out.json epsL1 [NFLOAT]  (orders NOPT+1..NFLOAT by float min-cost x(1+1e-9), rest by rule)   (constants as exact decimal strings)"""
import itertools, json, sys, time, resource, math
from fractions import Fraction as Fr
S = int(sys.argv[1]); v, v2, e, end2, eps = [Fr(x) for x in sys.argv[2:7]]; NOPT = int(sys.argv[7]); OUT = sys.argv[8]; eL = Fr(sys.argv[9]); NFLOAT = int(sys.argv[10]) if len(sys.argv) > 10 else NOPT
L = 4; T = 8
steps = [(a, i) for a in range(L) for i in range(1, T+1)]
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
        if o not in A: out.append((v, frozenset([x]), frozenset([s])))
        else: out.append((v2, frozenset([x]), frozenset([s, o])))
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
def mincost(A, one=Fr(1)):
    """min over assignments: cancellation blocks (vertex, vertex2, edge, end-2), absorbed L1 vertices, orphans (pointwise eps)."""
    A = frozenset(A); best = [one*eps ** len(A)]; order = sorted(A); need = []
    E_, EL_, V_, V2_, EN_ = one*e, one*eL, one*v, one*v2, one*end2
    cmap = {v: V_, v2: V2_, e: E_, end2: EN_}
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
            rec(idx+1, covered | cov, used | V, blocks + [blk], L1, cost*cmap[c])
        for x in ends(s):                      # absorbed L1 vertex at a free endpoint x of s
            o = [t for t in inc(x) if t != s][0]
            if x in used or x in L1 or any(adj(x, y) for y in L1): continue
            if o in A:
                far = [y for y in ends(o) if y != x]
                if not far: continue
                need.append((o, far[0]))
                rec(idx+1, covered | {s}, used, blocks, L1 | {x}, cost*EL_)
                need.pop()
            else:
                rec(idx+1, covered | {s}, used, blocks, L1 | {x}, cost*EL_)
        rec(idx+1, covered | {s}, used, blocks, L1, cost*eps if one == 1 else cost*float(eps))
    rec(0, frozenset(), frozenset(), [], frozenset(), one)
    return best[0]
# ---- rule polynomial (degree-marked) ----
def pmul(p, q):
    r = [Fr(0)]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q): r[i+j] += x*y
    return r
def padd(p, q):
    n = max(len(p), len(q)); return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]
def rule_poly():
    u = [Fr(0), 2*v, v2]
    ev = [a for a in range(L) if a % 2 == 0]; od = [a for a in range(L) if a % 2 == 1]
    F = [Fr(0)]
    for Eu_ in itertools.product([0, 1], repeat=len(ev)):
        for Ou_ in itertools.product([0, 1], repeat=len(od)):
            for R in itertools.product([0, 1], repeat=len(od)):
                p = [Fr(1)]
                for x in list(Eu_)+list(Ou_):
                    if x: p = pmul(p, u)
                Eu = dict(zip(ev, Eu_)); Ou = dict(zip(od, Ou_))
                for a, r in zip(od, R):
                    if r:
                        free = (not Ou[a]) and (not Eu[(a-1) % L]) and (not Eu[(a+1) % L])
                        p = pmul(p, [Fr(0), v if free else eps])
                F = padd(F, p)
    n_mid = (L//2)*(T//2) + (L//2)*(T//2-1) - 2*(L//2) - 2*(L//2)
    P = pmul(F, F); base = padd([Fr(1)], u)
    for _ in range(n_mid): P = pmul(P, base)
    P[0] -= 1
    return P, n_mid
t0 = time.time()
P, n_mid = rule_poly()
assert P[0] == 0 and len(P) == 33
O = []
for n in range(1, NOPT+1):
    O.append(sum((mincost(A) for A in itertools.combinations(steps, n)), Fr(0)))
for n in range(NOPT+1, NFLOAT+1):
    O.append(Fr(sum(mincost(A, 1.0) for A in itertools.combinations(steps, n))*(1+1e-9)))
    print('order', n, float(O[-1]), 'cpu', time.process_time(), flush=True)
tail = sum(P[NFLOAT+1:], Fr(0))
E = sum(O, Fr(0)) + tail
Ef = float(E)*(1+1e-15)
shift = 2*math.log((1+Ef)/(1-Ef)) if Ef < 1 else float('inf')
out = dict(S=S, consts=dict(epsL1=str(eL), NFLOAT=NFLOAT, v=str(v), v2=str(v2), e=str(e), end2=str(end2), eps=str(eps)), NOPT=NOPT,
           opt_order_sums=[float(x) for x in O], rule_order_sums=[float(x) for x in P[1:]], rule_E=float(sum(P, Fr(0))),
           rule_tail_above_NFLOAT=float(tail), E_upper=Ef, E_upper_exact_num_den=[str(E.numerator)[:40]+'...', len(str(E.denominator))],
           Delta_shift_upper=shift*(1+1e-12), Delta_model_needed=6.30 - shift*(1+1e-12),
           cpu_s=time.process_time(), maxrss_MiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024)
json.dump(out, open(OUT, 'w'), indent=1)
print(json.dumps({k: out[k] for k in ('S', 'opt_order_sums', 'rule_tail_above_NFLOAT', 'rule_E', 'E_upper', 'Delta_shift_upper', 'Delta_model_needed', 'cpu_s', 'maxrss_MiB')}, indent=0))
print('rule order sums (1..6):', [float(x) for x in P[1:7]])
