"""A96 stage 4: certified tile bound S(B) = c_op(H00^{<=16}(x_B)) [coherent, exact, max over d0^2/d1^2 via swap] + r (S3_d0 + S3_d1)^{<=16} [Lipschitz, proved] + shell(16,32] + rem(>32) + T94 trunc + strip; chord (h^2/4) S. U(1)-false, rigorous* (float)."""
import json, math
A = '/tmp/ym35/a96/'; ar = json.load(open(A + 'a96_arith.json')); ev = json.load(open(A + 'a96_eval.json')); ev2 = json.load(open(A + 'a96_eval2.json'))
WN2 = ar['WN2']; CF = 0.0543  # numeric C_F (NOT proved)
S3 = ar['S3_head']['16']; lip = S3['S3_d0'] + S3['S3_d1']   # per unit r (sup-norm half-width)
shell = ar['shell_K_to_32_S00']['16']; rem = ar['rem_gt32_S00']; trunc = 4.002e-4 * WN2; strip = 8.668e-5
rest_proved = shell + rem + trunc + strip; sc = CF / WN2; rest_cond = shell + (rem + trunc + strip) * sc
out = dict(S3_d0_16=S3['S3_d0'], S3_d1_16=S3['S3_d1'], lip_per_r=lip, shell16_32=shell, rem_gt32=rem, trunc=trunc, strip=strip, rest_proved=rest_proved, rest_if_CF=rest_cond, CF_numeric=CF)
pairs = {'V_pi0': ('Vpi0', 'Ssw_Vpi0'), 'I1': ('I1', 'Ssw_I1'), 'E0': ('E0', 'Ssw_E0'), 'Ea': ('Ea', 'Ssw_Ea'), 'mid': ('mid', 'Ssw_mid')}
cx = {'V_00': ev['V00']['c_op'], 'dm': ev['dm']['c_op']}
for k, (a, b) in pairs.items(): cx[k] = max(ev[a]['c_op'], ev2[b]['c_op']); cx[k + '_d0'] = ev[a]['c_op']; cx[k + '_d1(swap)'] = ev2[b]['c_op']
out['coherent_cop'] = cx
def hsub(c, rest, target=4e-7):
    lo, hi = 1e-4, 1.0
    for _ in range(80):
        h = 0.5 * (lo + hi); S = c + lip * h / 2 + rest
        if h * h * S / 4 <= target: lo = h
        else: hi = h
    return lo
tab = {}
for k in ['V_00', 'V_pi0', 'I1', 'E0', 'Ea', 'dm', 'mid']:
    c = cx[k]; tab[k] = dict(c_op=c, hsub_proved=hsub(c, rest_proved), hsub_if_CF=hsub(c, rest_cond), S_at_0p023=c + lip * 0.0115 + rest_proved, chord_at_0p023=0.023 ** 2 / 4 * (c + lip * 0.0115 + rest_proved), S_at_0p032=c + lip * 0.016 + rest_proved, chord_at_0p032=0.032 ** 2 / 4 * (c + lip * 0.016 + rest_proved))
out['tile'] = tab; cmax = max(cx[k] for k in ['V_00', 'V_pi0', 'I1', 'E0', 'Ea', 'dm', 'mid'])
out['max_probe_cop'] = cmax; out['hsub_global_proved_at_max_probe'] = hsub(cmax, rest_proved); out['hsub_global_if_CF'] = hsub(cmax, rest_cond)
out['floor_h_proved'] = math.sqrt(4 * 4e-7 / rest_proved); out['floor_h_if_CF'] = math.sqrt(4 * 4e-7 / rest_cond)
json.dump(out, open(A + 'a96_tile.json', 'w'), indent=1); print(json.dumps(out, indent=1))
