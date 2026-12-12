"""A86 copy (paths only). A84 Goal 2c (a85_fourier.py): eta = 0.20 global Fourier grid for the b00 part on T^2 from the CERTIFIED leaf-wide sup M00 (a86_tube_certify.json).
Tail formula = a76/a77/a79/a80 four_N (proved: Cauchy/Fourier-coefficient decay e^{-eta|k|} on the polystrip T^2 x [-eta, eta]^2, second-derivative weights k^2);
grid points reduced by the proved 16-fold symmetry (N^2/16); SEC_PT = 2482.54/202 s per sample point (A76 timing; numeric runtime).
CAVEAT: the A84 certified sup covers only the tiles of Delta_2D finished in A84 (see pct_Delta); b00 only (other blocks: a85_blocks.json, numeric)."""
import os, json, math
HERE = os.path.dirname(os.path.abspath(__file__))
SEC_PT = 2482.54 / 202
def four_N(eta, M, TAIL):
    for N in range(16, 400000, 16):
        K = N // 2; e = math.exp(-eta); A_all = (1 + e) / (1 - e); A_out = 2 * e ** (K + 1) / (1 - e)
        B_out = 2 * sum(k * k * e ** k for k in range(K + 1, K + 6000)); B_in = 2 * sum(k * k * e ** k for k in range(1, K + 1))
        if 2 * M * (B_out * A_all + B_in * A_out) <= TAIL: return N
C = json.load(open(os.path.join(HERE, 'a86_tube_certify.json'))); V = json.load(open(os.path.join(HERE, 'a86_global_tube_verify.json')))
supc = C['sup_M00_leafwide_cert']; Ms = [('cert_sup_M00', supc), ('median_leafwide_cert', C['median_M00_leafwide_cert']), ('max_centres', C['max_M00_centres']), ('M3.4', 3.4), ('M50', 50.0)]
rows = []
for lab, M in Ms:
    for tail in (2e-4, 1e-4):
        N = four_N(0.2, M, tail); rows.append(dict(M_label=lab, M=M, tail=tail, N0=N, N1=N, points_T2=N * N, points_Delta=N * N / 16, hours=N * N / 16 * SEC_PT / 3600))
out = dict(label='tail formula proved; certified sup M00 rigorous* (float) on pct_Delta of Delta_2D only; runtimes numeric; U(1)-false; ||W||^2=4.1114 (A64)', U1='U(1)-false', eta=0.2,
           pct_Delta=V['pct_Delta'], tiles_done=V['tiles_done'], sup_M00_cert=supc, rows=rows)
json.dump(out, open(os.path.join(HERE, 'a86_fourier.json'), 'w'), indent=1)
for r in rows: print('FOUR', json.dumps(r))
