"""A97 stage 3 (a97_tile.py): A96 tile bound with the CERTIFIED C_F (a97_cf.json) replacing ||W||^2 = 4.1114 in rem(>32), T94 truncation and strip (shell(16,32] is exact c_op, unchanged).  U(1)-false, rigorous* (float64).
NOTE (A97 Goal 1): all numbers here are for the b00 block ONLY; the full L_psi Z (all 145 blocks, A74 definition) is smaller at dm (c_op 1.0467e-3 vs 5.391e-3 b00-only) because the non-b00 blocks interfere destructively."""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__)); A = '/tmp/ym35/a96/'
t96 = json.load(open(A + 'a96_tile.json')); cf = json.load(open(os.path.join(HERE, 'a97_cf.json'))); CFc = cf['C_F_cert']; WN2 = 4.111428885058031
shell, rem, trunc, strip = t96['shell16_32'], t96['rem_gt32'], t96['trunc'], t96['strip']; lip = t96['lip_per_r']
rest_old = t96['rest_proved']; rest_new = shell + (rem + trunc + strip) * CFc / WN2
def hsub(c, rest, target=4e-7):
    lo, hi = 1e-4, 1.0
    for _ in range(80):
        h = 0.5 * (lo + hi); S = c + lip * h / 2 + rest
        if h * h * S / 4 <= target: lo = h
        else: hi = h
    return lo
cx = t96['coherent_cop']; tab = {}
for k in ['V_00', 'V_pi0', 'I1', 'E0', 'Ea', 'dm', 'mid']:
    c = cx[k]; tab[k] = dict(c_op=c, hsub_A96_proved=hsub(c, rest_old), hsub_A97_certCF=hsub(c, rest_new), chord_at_0p023=0.023 ** 2 / 4 * (c + lip * 0.0115 + rest_new), chord_at_0p032=0.032 ** 2 / 4 * (c + lip * 0.016 + rest_new))
cmax = max(cx[k] for k in tab)
# global (mode-wise, A95) S00 recomputed with certified C_F: head 0.027225 (unchanged), trunc/rem/strip scaled
head = 0.0272252; S00_old = 0.029213; S00_new = head + shell * 0 + (rem + trunc + strip) * CFc / WN2; S00_new_alt = 0.027225 + 4.002e-4 * CFc + (2.561e-4 / WN2) * CFc + 8.668e-5 * CFc / WN2
out = dict(C_F_cert=CFc, rest_old=rest_old, rest_new=rest_new, rest_gain=rest_old / rest_new, trunc_new=4.002e-4 * CFc, rem_new=rem * CFc / WN2, strip_new=strip * CFc / WN2, shell=shell, tile=tab, max_probe_cop=cmax,
           hsub_at_max_probe_old=hsub(cmax, rest_old), hsub_at_max_probe_new=hsub(cmax, rest_new), floor_h_old=math.sqrt(4 * 4e-7 / rest_old), floor_h_new=math.sqrt(4 * 4e-7 / rest_new),
           S00_modewise_old=S00_old, S00_modewise_new=S00_new_alt, A74_local_S=1.5309e-3)
json.dump(out, open(os.path.join(HERE, 'a97_tile.json'), 'w'), indent=1); print(json.dumps(out, indent=1))
