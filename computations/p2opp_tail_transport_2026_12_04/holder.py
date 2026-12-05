"""(A-iii) Hölder-localised tail constants (high-precision mpmath quadrature; NUMERIC-HP, not interval).
End term:  <g_x, Y g_x> <= lam0^6 * int |g_x|^2 m <= lam0^6 * ||g||_{2p}^2 * ||m||_q   (1/p+1/q=1), vs B2: lam0^6 * tau_S * ||m||_inf.
Internal K: ||m^1/2 P^perp K m^1/2|| <= ||a_S||_s ||m||_q, 1/s = 1-1/q (Young + Hölder), vs B2: ||m||_inf w^{c(S+1)}.
g = a_S = prod_a k(th_a) - prod_a k_S(th_a) (4 links; x-independent norms).  ||m||_q^q = sum_t a_t(q)^4 chi_t(b0)chi_t(b1)/(t+1)^4 (ring
reduction by class-function convolution; centre twist b0=b1=exp(i pi/2 sigma3)), a_t(q) = int f^q chi_t."""
import mpmath as mp, json
mp.mp.dps = 40; w = mp.mpf(779) / 1000; SM = 30
NQ = 720; TH = [2 * mp.pi * (i + mp.mpf(1) / 2) / NQ for i in range(NQ)]   # periodic trapezoid: exact for trig polys of degree < NQ
c = lambda s: s * (s + 2)
def chi(s, th): return mp.sin((s + 1) * th) / mp.sin(th) if mp.sin(th) != 0 else mp.mpf(s + 1)
def k(th, lo=0, hi=SM): return mp.fsum((s + 1) * w ** c(s) * chi(s, th) for s in range(lo, hi + 1))
SIN2 = [mp.sin(t) ** 2 for t in TH]
haar = lambda F: mp.fsum(F(t) * s2 for t, s2 in zip(TH, SIN2)) / NQ * 2
out = {}
# ||m||_q
t1 = t0 = mp.pi / 2
def mq(q):
    tot = 0
    for t in range(0, 24):
        ct = chi(t, t0) * chi(t, t1)
        if abs(ct) < 1e-30: continue
        at = haar(lambda th: k(th) ** q * chi(t, th)); tot += at ** 4 * ct / (t + 1) ** 4
    return tot ** (1 / mp.mpf(q))
minf = k(mp.mpf(0)) ** 4
out['m_inf'] = float(minf)
MQ = {}
for q in (1, mp.mpf(4) / 3, mp.mpf(3) / 2, 2, 3, 4): out[f'm_q={float(q):.4g}'] = float(mq(q)); print('||m||_q', float(q), out[f'm_q={float(q):.4g}'], flush=True)
# single-link integrals I(j,l) = int k^j k_S^l
for S in (2, 3, 4, 5):          # S=6 loses all digits to cancellation at dps 40
    I = {}; KV = [k(t) for t in TH]; KS = [k(t, 0, S) for t in TH]
    for j in range(0, 9):
        for l in range(0, 9 - j): I[j, l] = mp.fsum(a ** j * b ** l * s2 for a, b, s2 in zip(KV, KS, SIN2)) / NQ * 2
    def gnorm(r):          # int (A-B)^r over 4 links, r even
        return mp.fsum(mp.binomial(r, i) * (-1) ** i * I[r - i, i] ** 4 for i in range(r + 1))
    tau = gnorm(2); g4 = gnorm(4); g6 = gnorm(6); g8 = gnorm(8)
    mi = minf; wc = w ** c(S + 1)
    d = dict(tau=float(tau), g4=float(g4), g6=float(g6), g8=float(g8))
    # end: quantity under sqrt, relative to B2 (tau*m_inf)
    for p, gp in ((2, g4), (3, g6), (4, g8)):
        q = mp.mpf(p) / (p - 1); val = gp ** (mp.mpf(1) / p) * mq(q)
        d[f'end_p={p}'] = float(val); d[f'end_gain_p={p}'] = float(tau * mi / val)
    d['end_B2'] = float(tau * mi)
    # internal: ||a||_s ||m||_q, s=2 (q=2), s=4 (q=4/3)
    d['int_B2'] = float(mi * wc); d['int_s2'] = float(mp.sqrt(tau) * mq(2)); d['int_s4'] = float(g4 ** mp.mpf(0.25) * mq(mp.mpf(4) / 3))
    out[f'S={S}'] = d; print(S, d, flush=True)
json.dump(out, open('holder.json', 'w'), indent=1)
