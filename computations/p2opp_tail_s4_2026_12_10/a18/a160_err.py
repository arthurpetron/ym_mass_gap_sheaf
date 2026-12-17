"""A159 (a160_err.py): EXACT (rationals + arb pi) aliasing/truncation and K-tail constants for a C1+-centred A130-type 9-psi accumulator, with M = the
rigorous a160_M.json bound at the C1+ centre (polydisc radius rho = pi/24), grid radius R = pi/128, cell half-width delta = pi/128 (q = x = 3/16 exactly, as A147),
plus the exact accumulator disk layout (A130: Lacc = 5 Ld + 4 Lpm, n+ = 1480, n- = 1264, acc = NK * Lacc * 8 bytes; per staged node modes file 2 * Lacc * 8 bytes, 12-node chunks;
journal slab NK * 65536 * 8 bytes).  Err formula = a147_err.py / a147_proofs.md sec. 1; TAIL_K formula = a136_readout.py stage tail (k_j (k_j - 1) M rho^-|k| delta^(|k|-2) over grid
pairs with k0 + k1 > K).  U(1)-false (pure analysis; M rigorous (verified binary64 + arb))."""
import sys, os, json
from fractions import Fraction as Fr
from flint import arb, ctx
ctx.prec = 200
HERE = os.path.dirname(os.path.abspath(__file__))
def up(x): return float(x.mid()) + float(x.rad()) + abs(float(x.mid())) * 2.0 ** -49 + 1e-300
def F(q): return arb(q.numerator) / arb(q.denominator)
MJ = json.load(open(os.path.join(HERE, 'a160_M.json'))); M = arb(MJ['M_pi24_ub']); M147 = arb(json.load(open(os.path.join(HERE, 'a147_M.json')))['M_pi24_ub'])
x = Fr(3, 16); d2 = (arb.pi() / 128) ** 2; s2_8 = (arb.pi() / 64) ** 2 / 8
npl, nmi = 1480, 1264; Ld = npl * (npl + 1) // 2 + nmi * (nmi + 1) // 2; Lpm = npl * nmi; Lacc = 5 * Ld + 4 * Lpm; assert Lacc == 16959980
res = dict(M_C1plus=MJ['M_pi24_ub'], M_C1_A147=float(M147.mid()), centre=MJ.get('centre'), Lacc=Lacc, grids={})
for N in (16, 18, 20):
    ali = (1 - x ** N) ** -2 - 1; ins = sum(a * (a - 1) * x ** (a + b) for a in range(2, N) for b in range(N)); tot = 2 * x * x / (1 - x) ** 4
    Err = F(ali * ins + (tot - ins)) / d2
    for K in sorted({N + 2, 20, 2 * N - 2} if N != 18 else {16, 18, 20, 22}):
        tail = F(sum(a * (a - 1) * x ** (a + b) for a in range(N) for b in range(N) if a + b > K)) / d2
        NK = sum(1 for a in range(N) for b in range(N) if a + b <= K); can = sum(1 for p in range(N * N) if p <= ((-(p // N)) % N) * N + (-(p % N)) % N)
        acc = NK * Lacc * 8; modes = 2 * Lacc * 8; chunk = 12 * modes; jr = NK * 65536 * 8; W = 2744 * 2744 * 8
        res['grids'][f'N={N},K={K}'] = dict(N=N, K=K, NK=NK, canonical_nodes=can, err_per_dir_ub=up(M * Err), tail_per_dir_ub=up(M * tail),
            ecost_err_ub=up(s2_8 * 2 * M * Err), ecost_tail_ub=up(s2_8 * 2 * M * tail), acc_bytes=acc, peak_bytes=acc + chunk + jr + W + 22080,
            free_needed_bytes_for_10GB_rule=acc + chunk + jr + W + 22080 + 10 ** 10)
json.dump(res, open(os.path.join(HERE, 'a160_err.json'), 'w'), indent=1)
for k, v in res['grids'].items(): print(k, {a: (f'{b:.4e}' if isinstance(b, float) else b) for a, b in v.items()})
print('M', res['M_C1plus'], 'vs A147', res['M_C1_A147'])

