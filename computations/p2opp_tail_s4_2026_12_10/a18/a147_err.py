"""A147 (a147_err.py): EXACT evaluation (rationals + arb pi) of the A123/A125 2D torus-DFT aliasing + truncation constant for the locked grid
(rho, R, N) = (pi/24, pi/128, 18), delta = pi/128 (so q = R/rho = x = delta/rho = 3/16 exactly):
  err_j <= M * Err,  Err = { [(1 - q^N)^-2 - 1] * sum_{2<=n0<N, 0<=n1<N} n0(n0-1) x^{n0+n1} + sum_{n not in [0,N)^2} n0(n0-1) x^{n0+n1} } / delta^2,
  sum over all n in N^2 of n0(n0-1) x^{n0+n1} = 2x^2/(1-x)^4.   (Proof: a147_proofs.md sec. 1.)  M = any proved bound on sup ||H_B|| over the closed polydisc of radius rho.
Prints Err, err at the M values in play, and the largest M that keeps err <= 7.2e-5 (the value used in A126/A127/A137/A140).  U(1)-false (pure analysis).
Usage: a147_err.py [M ...]   (also reads a147_M.json if present)"""
import sys, os, json
from fractions import Fraction as Fr
from flint import arb, ctx
ctx.prec = 200
HERE = os.path.dirname(os.path.abspath(__file__))
def up(x): return float(x.mid()) + float(x.rad()) + abs(float(x.mid())) * 2.0 ** -49 + 1e-300
def lo(x): return float(x.mid()) - float(x.rad()) - abs(float(x.mid())) * 2.0 ** -49 - 1e-300
x = Fr(3, 16); N = 18
ali = (1 - x ** N) ** -2 - 1
ins = sum(a * (a - 1) * x ** (a + b) for a in range(2, N) for b in range(N))
tot = 2 * x * x / (1 - x) ** 4
out_ = tot - ins
Qr = ali * ins + out_
delta2 = (arb.pi() / 128) ** 2
Err = arb(Qr.numerator) / arb(Qr.denominator) / delta2
res = dict(Err_per_unit_M=[lo(Err), up(Err)], alias_factor=float(ali), in_sum=float(ins), out_sum=float(out_),
           alias_part=[lo(arb((ali * ins).numerator) / arb((ali * ins).denominator) / delta2), up(arb((ali * ins).numerator) / arb((ali * ins).denominator) / delta2)])
Ms = {'A125_pi2': 1.0645e3, 'A128_uniform_psi': 1.0678e3}
for i, a in enumerate(sys.argv[1:]): Ms[f'arg{i}'] = float(a)
J = os.path.join(HERE, 'a147_M.json')
if os.path.exists(J): Ms['A147_rigorous'] = json.load(open(J))['M_pi24_ub']
res['err_at'] = {k: up(arb(v) * Err) for k, v in Ms.items()}
res['M_max_for_7.2e-5'] = lo(arb(7.2e-5) / Err)
res['A110_cost_in_e_per_layer_at_7.2e-5'] = up((arb.pi() / 64) ** 2 / 8 * 2 * arb(7.2e-5))
print(json.dumps(res, indent=1))
