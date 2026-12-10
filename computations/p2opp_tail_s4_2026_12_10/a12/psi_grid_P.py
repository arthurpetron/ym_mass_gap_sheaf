"""A12 item 4: psi-slice counts from Lemma P (h-level single-link transport, e >= 0, k_S > 0):
|log(1+h_e(x')) - log(1+h_e(x))| <= 4 L_S r  when x, x' differ in link 0 by geodesic distance r.
Slices certified at h_e <= c_k cover psi-radius r = log((1+c_t)/(1+c_k)) / (4 L_S); h is even about psi = 0 and psi = pi/2 (reduction lemma),
so N = 1 + ceil((pi/2 - r) / (2 r)) slices cover [0, pi/2].  L_S from rig_Lk.json (arb upper bounds, rounded up at 4 decimals).
Arithmetic in float with r rounded DOWN at 6 decimals (rigorous arithmetic on proved constants)."""
import json, math, os
H = os.path.dirname(os.path.abspath(__file__)); J = json.load(open(os.path.join(H, 'rig_Lk.json')))
Ls = {'S=4': math.ceil(J['S=4']['L_upper'] * 1e4) / 1e4, 'full': math.ceil(J['full']['L_upper'] * 1e4) / 1e4}
ct = 0.91491; out = dict(c_t=ct, L=Ls, rows=[])
for lab, L in Ls.items():
    for ck in (0.60, 0.62, 0.65, 0.70, 0.715, 0.75, 0.80, 0.85):
        r = math.floor(1e6 * math.log((1 + ct) / (1 + ck)) / (4 * L)) / 1e6; N = 1 + math.ceil((math.pi / 2 - r) / (2 * r))
        out['rows'].append(dict(kernel=lab, c_k=ck, r_psi=r, slices=N)); print(out['rows'][-1])
json.dump(out, open(os.path.join(H, 'psi_grid_P.json'), 'w'), indent=1)
