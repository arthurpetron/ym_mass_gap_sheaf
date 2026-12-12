"""A96 stage 0: pure arithmetic on A95 sweep records: (a) cF/fro and c_op/fro ratios, (b) global S3 (3rd-derivative) head sums, (c) tile bound. U(1)-false, rigorous* (float)."""
import json, math, os, sys
import numpy as np
A95 = '/tmp/ym35/a95'; N = 304; WN2 = 4.111428885058031
rec = {}
for l in open(A95 + '/sweep_t1.jsonl'):
    d = json.loads(l); rec[tuple(d['k'])] = d
def rep(k): a, b = sorted((abs(k[0]), abs(k[1])), reverse=True); return (a, b)
def has_op(d): return 'c_op' in d
MODES = [tuple(x) for x in json.load(open(A95 + '/modes.json'))['modes']]
out = {}
rF = np.array([d['cF'] / d['fro_Zk'] for d in rec.values()]); rO = np.array([d['c_op'] / d['fro_Zk'] for d in rec.values() if has_op(d)])
out['n_records'] = len(rec); out['cF_over_fro_min_max'] = [float(rF.min()), float(rF.max())]; out['cop_over_fro_min_max'] = [float(rO.min()), float(rO.max())]
out['WN2'] = WN2; out['cF_over_fro_le_WN2_all'] = bool((rF <= WN2).all()); out['WN2_over_max_cF_ratio'] = WN2 / float(rF.max()); out['WN2_over_max_cop_ratio'] = WN2 / float(rO.max())
Pk = np.load('/tmp/ym35/a94/Pk.npy'); sk = np.sqrt(Pk); ks = (np.arange(N) + N // 2) % N - N // 2; K0, K1 = np.meshgrid(ks, ks, indexing='ij'); L1 = np.abs(K0) + np.abs(K1)
def c_of(k): d = rec[rep(k)]; return d['c_op'] if has_op(d) else d['cF']
# fro-ratio check on cF-only vs fro: also the truncation/tail constants in Frobenius units (before W^2)
TR = 4.002e-4; TAIL = 8.668e-5
out['trunc_with_WN2'] = TR * WN2; out['trunc_with_ratio_max_cF'] = TR * float(rF.max()); out['trunc_with_ratio_max_cop'] = TR * float(rO.max())
# S3 head sums (pair-convention of A95: sum over all modes k in MODES with c_k)
S3 = {}
for K in (8, 12, 16, 20, 24, 32):
    s0 = s1 = s2 = 0.0
    for k in MODES:
        if abs(k[0]) + abs(k[1]) > K: continue
        c = c_of(k); s0 += abs(k[0]) ** 3 * c; s1 += k[0] ** 2 * abs(k[1]) * c; s2 += k[0] ** 2 * c
    S3[K] = dict(S3_d0=s0, S3_d1=s1, S2=s2)
out['S3_head'] = S3
# shell tails of d0^2 sums from c_k for K<|k|<=32
shell = {}
for K in (8, 12, 16, 20, 24):
    shell[K] = sum(k[0] ** 2 * c_of(k) for k in MODES if K < abs(k[0]) + abs(k[1]) <= 32)
out['shell_K_to_32_S00'] = shell
sel = L1 > 32; R00 = WN2 * float((K0.astype(float) ** 2 * sk)[sel].sum()); out['rem_gt32_S00'] = R00
out['uniform_rest_K'] = {K: shell[K] + R00 + TR * WN2 + TAIL for K in shell}
json.dump(out, open('/tmp/ym35/a96/a96_arith.json', 'w'), indent=1); print(json.dumps(out, indent=1))
