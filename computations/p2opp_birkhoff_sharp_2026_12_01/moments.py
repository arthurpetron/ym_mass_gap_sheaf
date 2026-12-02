"""Phase 3 (b): rigorous derivative bounds along transverse rays (and any product of link geodesics with speeds w_a, sum w_a^2 = 1).
psi = Kh Phi(x); right-translation along a geodesic of speed w_a on link a has frequencies |m| <= w_a s_a on the spin-s_a part, so
||G^j psi||^2 <= sum_{(s_a)} (sum_a w_a s_a)^{2j} prod_a (s_a+1)^2 w^{s_a(s_a+2)}  <=  same with (sum w_a s_a) -> |s|_2 (CS).
g(t) = <psi_t, A' psi_t>,  ||A'|| <= c s0  ==>  |g^{(n)}| <= c s0 sum_j C(n,j) m_j m_{n-j}.   Exact rationals/arb."""
from flint import arb, ctx
import itertools, json, math
ctx.prec = 120; w = arb(779) / 1000
wt = {s: (s + 1) ** 2 * w ** (s * (s + 2)) for s in range(3)}
m = []
for j in range(5):
    tot = arb(0)
    for ss in itertools.product(range(3), repeat=4):
        n2 = sum(x * x for x in ss); p = wt[ss[0]] * wt[ss[1]] * wt[ss[2]] * wt[ss[3]]
        tot += arb(n2) ** j * p
    m.append(tot.sqrt())
M = {n: sum(math.comb(n, j) * m[j] * m[n - j] for j in range(n + 1)) for n in (1, 2, 4)}
out = dict(m=[float(x.upper()) for x in m], M_over_cs0={n: float(v.upper()) for n, v in M.items()})
print(json.dumps(out)); json.dump(out, open('results/moments.json', 'w'))
