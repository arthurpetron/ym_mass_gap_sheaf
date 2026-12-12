"""A95 final assembly: certified global b00 exact-L_psi curvature bound S00 (exact sup_psi op-norm bound on |k|_1 <= KEX, PV-Frobenius on KEX < |k|_1 <= 32, ||W||^2 Frobenius on |k|_1 > 32). U(1)-false, rigorous* (float)."""
import sys, os, json, math
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); A95 = '/tmp/ym35/a95'; N = 304; WN2 = 4.111428885058031
rec = {}
for l in open(A95 + '/sweep_t1.jsonl'):
    d = json.loads(l); rec[tuple(d['k'])] = d
def rep(k): a, b = sorted((abs(k[0]), abs(k[1])), reverse=True); return (a, b)
MODES = [tuple(x) for x in json.load(open(A95 + '/modes.json'))['modes']]
Pk = np.load('/tmp/ym35/a94/Pk.npy'); sk = np.sqrt(Pk); ks = (np.arange(N) + N // 2) % N - N // 2; K0, K1 = np.meshgrid(ks, ks, indexing='ij'); L1 = np.abs(K0) + np.abs(K1)
def cval(k, mode):
    d = rec[rep(k)]
    if mode == 'op' and 'c_op' in d: return d['c_op'], 'op'
    return d['cF'], 'F'
out = dict(label='orbit invariance of c_k verified numerically (<=1e-15 rel on two full D4 orbits); sums rigorous* (float); U(1)-false; ||W||^2=4.1114 (A64)', n_rep_op=sum('c_op' in d for d in rec.values()), n_rep_F=sum('c_op' not in d for d in rec.values()))
KEX = max(max(abs(a) + abs(b) for (a, b), d in rec.items() if 'c_op' in d), 0); out['KEX'] = KEX
sh = {}
for K in (8, 12, 16, 20, 24, 28, 32):
    s00 = s11 = s01 = s0 = 0.0; nop = nF = 0
    for k in MODES:
        if abs(k[0]) + abs(k[1]) > K: continue
        c, t = cval(k, 'op'); s00 += k[0] ** 2 * c; s11 += k[1] ** 2 * c; s01 += abs(k[0] * k[1]) * c; s0 += c
    sh[K] = dict(S00=s00, S11=s11, S01=s01, S0=s0)
out['partial_sums_exact_head'] = sh
# full head: op on <= KEX, F on KEX < |k| <= 32
H00 = H11 = H01 = H0 = 0.0; frobF = 0.0
for k in MODES:
    c, t = cval(k, 'op'); H00 += k[0] ** 2 * c; H11 += k[1] ** 2 * c; H01 += abs(k[0] * k[1]) * c; H0 += c
    if t == 'F': frobF += k[0] ** 2 * c
sel = L1 > 32; R00 = WN2 * float((K0.astype(float) ** 2 * sk)[sel].sum()); R11 = WN2 * float((K1.astype(float) ** 2 * sk)[sel].sum()); R01 = WN2 * float((np.abs(K0 * K1).astype(float) * sk)[sel].sum()); R0 = WN2 * float(sk[sel].sum())
TRUNC2 = 4.002e-4 * WN2; TRUNC0 = 1.732e-8 * WN2; TAIL2 = 8.668e-5; TAIL0 = 6.966e-9
out.update(head_S00=H00, head_S11=H11, head_S01=H01, head_S0=H0, of_which_PVfrob_shell_S00=frobF, rem_gt32_S00=R00, rem_gt32_S11=R11, rem_gt32_S01=R01, rem_gt32_S0=R0,
           trunc_S00=TRUNC2, strip_tail_S00=TAIL2, S00_cert=H00 + R00 + TRUNC2 + TAIL2, S11_cert=H11 + R11 + TRUNC2 + TAIL2, S01_cert=H01 + R01 + TRUNC2 * 0 + TAIL2,
           sup_LZ00_cert=H0 + R0 + TRUNC0 + TAIL0, S00_F_A94b=22.36, A74_local_S=1.5309e-3, sup_LZ_A94b_frob=9.199)
S = out['S00_cert']; out['ratio_vs_A94b'] = 22.36 / S; out['ratio_vs_A74_local'] = S / 1.5309e-3
out['hsub_for_chord_4e-7'] = math.sqrt(4 * 4e-7 / S); out['chord_hsub_0.023'] = 0.023 ** 2 * S / 4; out['chord_hsub_0.032'] = 0.032 ** 2 * S / 4
out['dominant_terms'] = dict(head=H00 / S, rem_gt32=R00 / S, trunc=TRUNC2 / S, strip=TAIL2 / S)
top = sorted(rec.values(), key=lambda d: -(d['k'][0] ** 2) * d.get('c_op', d['cF']))[:6]; out['top_modes_rep'] = [dict(k=d['k'], c=d.get('c_op', d['cF']), cF=d['cF']) for d in top]
ratio = [d['c_op'] / d['cF'] for d in rec.values() if 'c_op' in d]; out['op_over_cF_min_max'] = [min(ratio), max(ratio)]
json.dump(out, open(os.path.join(HERE, 'a95_final.json'), 'w'), indent=1); print(json.dumps(out, indent=1))
