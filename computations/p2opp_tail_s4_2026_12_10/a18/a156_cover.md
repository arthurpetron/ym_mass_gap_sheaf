# A156 cover map: what the P2opp slice certificate needs over the whole domain, and what is done (2026-12-16, 15:50 PT; results appended 17:55 PT)

Sources read: P2OPP-TAIL-TRANSPORT-2026-12-04.md (SUMMARY; A27, A45 sec. 4, A53, A54 sec. 1, A56, A61-A75, A77, A85-A90, A93-A117, A118-A154 headers and status paragraphs), P2OPP-SLICE-AND-TAIL-2026-12-02.md (head), PLAN-BASE-IF-P2OPP-2026-12-01.md sec. 0, a18/ scripts and json (a110-a155). Read-only; no computation for this section.

## 0. What the slice certificate needs (statement as used since A41)
Model: P2opp ring, S = 2 / SP = 4 (n = 2744 K-real), w = 0.779, c0 = 0.715. For EVERY twist (t0, t1) and pinned-link parameter psi: lambda_min(G'(t0, t1, psi) + L) > 0 for some L in V-perp (equivalently, the G'_smooth = |T|^7 kernel object, A143).
Domain after the PROVED symmetries (A27 swap, A54 sec. 1, A56, A77 16-fold torus group, A112/A113 period pi in psi, A114 Theorem R psi -> pi - psi, Theorem J on t1 = 0 mod pi):
  Delta* = {0 <= t1 <= t0, t0 + t1 <= pi} (area pi^2/4 = 2.4674) x psi in a fundamental interval of length pi/2 ([pi/2, pi] in the transported frame).
  On t1 = 0 (and the edges A54 collapses onto it) psi drops out (Theorem J); in the interior psi is a genuine third variable (A28/A31, A111: a psi = pi/2 witness fails at psi = pi/2 +- pi/16).
"Blocks" (charge blocks b, 145 of them; b00 = Perron block) are not a separate parameter: they are the block decomposition of T(t). The b00 / 144 non-b00 / tube-cover work (A77-A93, A120-A123) is SUPPORTING data (analyticity strips, Perron isolation, Fourier tails) for the cell certificates, not domain pieces.
NOT part of this domain cover but still blocking the use of the result: the S <= 4 truncation tail and the T0 per-plaquette compression gap (SUMMARY (A), still open; no rigorous route at S = 4).

## 1. Cover pieces and status (tag; addendum that settled it)
| # | piece | status | settled by |
|---|---|---|---|
| E | edge t1 = 0, t0 in [0, pi], all psi (Theorem J), 16 intervals I_0..I_15 | rigorous* (float64; unenclosed LAPACK, no arb) -- min surplus 7.04e-7 at I_12 | A44-A53 (A108 itemised) |
| E' | edges t1 = pi, t0 = 0, t0 = pi | proved to collapse onto E (zero cost) | A54 |
| C1 | 3D cell [3pi/4, 3pi/4 + pi/64] x [0, pi/64] x all psi (5 layers) | **rigorous (verified binary64 + arb) modulo conventions (a)-(d)**; surpluses L1 1.2697e-7 .. L4 2.1823e-8 | A140-A154 |
| C2 | 2D cell [3pi/4, 3pi/4 + pi/64] x [pi/64, pi/32] at psi = pi/2 ONLY | rigorous* (float64), surplus +9.16e-8 (hard-cut G', not G'_poly); psi not covered | A111 |
| B1 | first 3D cell at (3pi/4, pi/64) chord (A113) / 1D psi-chords | rigorous* (float64) partial, superseded by C1 | A112-A115 |
| P1 | p1 = (pi/4, pi/4) full psi-fibre (32/32) + neighbourhoods, macro-square/cube [pi/4, pi/4 + 0.04]^2 x [0, pi/2] (LB 8.27e-7) | rigorous* (float64) | A60, A66-A75 |
| P2 | p2 = (pi/2, pi/4) psi-fibre | rigorous* (float64) partial (nodes; A63) | A58, A62, A63 |
| P4 | apex p4 = (pi/2, pi/2) psi-fibre 32/32 + neighbourhoods | rigorous* (float64) | A65, A67 |
| S1 | supporting: global 2D T_ex lower bound + Perron gap on 100% of Delta, eta_2D <= 1.77e-9 | rigorous* (float64) | A62, A64 |
| S2 | supporting: global eta = 0.20 complex-tube cover of Delta_2D (100%, 2234/2234 continuity pairs), sup M00 = 306.34 | rigorous* (float64) | A83-A86 |
| S3 | supporting: 144/144 non-b00 blocks on the worst V_pi0 leaves incl. leaves 268 and 212 (**closed**: 268 A89, 212 A90, 28 boxes) | rigorous* (float64) | A87-A90 |
| S4 | supporting: N = 304 b00 Fourier grid 5929/5929, S00 bounds | rigorous* (float64) | A93-A95 |
| S5 | supporting for C1: Perron isolation, 145-block sign condition, M(pi/24), REST, corner LMIs, smooth >= poly, delta_acc, (f) | rigorous (arb) | A147-A154 |
| O1 | **interior Delta* x psi minus C1, P1/P4 neighbourhoods**: ~99.9% of the volume | **open** (no certificate; only sampled node/fibre values) | -- |
| O2 | ridge strip t1 <= pi/16 near t0 in [3pi/4, 15pi/16] (smallest margins; C1-type cells needed) | open except C1 | -- |
| O3 | arb upgrade of E, P1, P4, S1-S4 (all rigorous* float64) | open | -- |
| O4 | S <= 4 truncation tail, T0 compression gap (off-domain, blocks the physical use) | open, all three routes fail at S = 4 | SUMMARY (A) |
So the slice certificate is **NOT** covered apart from C1. Measured by volume of Delta* x psi, certified = C1 ((pi/64)^2 x full psi = 0.098% of the area) + the p1/p4 neighbourhoods (rigorous* float, ~0.1%); the theorem is far from proved.

## 2. Cell budget (A108 sec. 3-4, numeric; A110 2D Schur lemma now proved)
Corner counts for a uniform 2D cover: 2,401 (B = 2.46e-6) .. 11,881 (B = 4e-7); with the Schur shrink 841-3,249 (conjectural lever, A108). Each interior corner additionally needs psi-dependent witnesses (A111): C1 used 6 corners x 5 layers. C1's full chain (corners + 3.5 h accumulator + A138-A155 certificates) was ~30-40 serial hours of compute spread over A110-A155. At that cost a cover is 10^4-10^5 h: **infeasible without (i) automating the per-cell chain and (ii) larger cells away from the ridge.**

## 3. Ranking of the open pieces
| rank | piece | blocks slice thm? | margin (surplus / error) | compute | note |
|---|---|---|---|---|---|
| 1 | **C1+ = [3pi/4 + pi/64, 3pi/4 + pi/32] x [0, pi/64] x all psi** (t0-neighbour of C1 on the ridge strip) | yes (O2) | expected >= C1 (min surplus/err ~1%): edge node rises from 2.47e-6 (E0) toward 3.33e-6 (13pi/16); I_12 edge surplus 7.04e-7 covers it in 1D | corners ~1 h (all transported Gt for '21' and G_20 cached; 7 new witnesses); accumulator 3.5 h **needs ~46 GB scratch, 36 GB free**; A138-A155 chain ~4-6 h once re-parametrised | best margin per hour among blocking pieces; 3 of the C1 corner files ('100', '11|j') are reused |
| 2 | C2 3D (t1-neighbour) | yes | worse: psi = pi/2 2D surplus 9.16e-8 (C1 2D: 2.23e-7) | corners need 10 new psi-witnesses | likely needs psi-split |
| 3 | automation: C1 chain parametrised by cell (t*, delta) | enabler | -- | engineering (~1 day) | required for any cover |
| 4 | O3 arb upgrades (E, P1, P4, S1-S4) | yes (every rigorous* piece) | large (E: 7e-7 vs EIG/rounding ~1e-15 .. 1e-9) | moderate per piece | do after the cell pipeline exists |
| 5 | bulk interior far field | yes | unknown: no pointwise lambda_min away from E0/p1/p4 (A108 sec. 2) | 10^2-10^3 h | needs a larger-cell method |
| 6 | O4 tail | yes for physics | no rigorous route | -- | separate math problem |

## 4. Plan for the piece taken: C1+ (rank 1)
Corner set (as A117/A151 for C1, shifted by pi/64 in t0): '100' (edge, psi-free, witness /tmp/ym35/a115/n10s, reuse), '200' (edge, NEW witness on /tmp/ym35/a111/G_20.bin), '11|j' (reuse a110/n11, a113/n11p, a115/m{j}), '21|j' j in {0,1,2,4,6,8} (NEW witnesses on a113/G21.bin, a113/Gt21_+0.196350.bin, a115/Gt21_*.bin).
Stage 1 (now, ~1 h, serial run18): 7 ADMM witnesses with a110_node.py (unchanged), warm-started from the neighbouring C1 witnesses; outputs a156_node_*.json, witnesses in /tmp/ym35/a156/n*/L.bin. Result: corner lambda_min at all 6 corners x 5 layers (rigorous* float64 by full eigvalsh, as A117). Go/no-go: min corner lambda_min of C1+ vs C1 (5.46e-7).
Stage 2: A117-type per-layer 3D cell test for C1+ (a117_cell re-parametrised by t0 shift) -> numeric/rigorous* surplus per layer. Go/no-go for the full certificate.
Stage 3: new 9-psi accumulator at t* = (3pi/4 + 3pi/128, pi/128) (a130 source, centre from env), then the A136-A155 chain. Blocked on disk: needs ~46 GB (acc 29.7 GB + pass1 transients); 36 GB free. Freeing the stale /tmp/ym35/a122 (17 GB, A122 1D-DFT scratch) or running the accumulator in two slab passes with slab-separable read-outs would unblock it; deleting a122 needs darthur's OK.

## 5. Stage 1-2 results (C1+, 2026-12-16 15:54-17:51 PT) -- see Addendum 155
Stage 1 (+1b refinement, a110_node.py unchanged, 300 s + up to 4 x 600 s continuation): corner lambda_min(G' + L) (full eigvalsh, rigorous* float64):
'200' 3.440e-7 (stalled from round 2 on), '21|0' 3.168e-7 (stalled), '21|1' 5.662e-7, '21|2' 7.092e-7, '21|4' 1.199e-6, '21|6' 1.693e-6, '21|8' 1.978e-6. C1 for comparison: '100' 8.491e-7, '000' 1.244e-6, '11|0..8' 5.46e-7 .. 2.06e-6.
Stage 2 (a156_cell.py, C1 numeric t0/t1 stand-ins; certified psi-majorant from F11 and the new F21, alias tail 1.05e-17): per-layer surplus (best back-off 0.95):
L1 +6.31e-9, L2 +3.86e-8, L3 -4.02e-7, L4 -4.18e-7, L5 -4.31e-7 (C1 same model: 2.23e-7, 3.52e-7, 7.25e-8, 7.03e-8, 7.51e-8).
Diagnosis: the curvature terms E_PP/E_PQ/E_QQ of C1+ equal C1's to 1-4%; the loss is entirely m: m = 0.95 x min corner lambda_min = 3.0-3.3e-7 (C1: 5.2-8.1e-7), set by the edge corner '200' (and '21|0' in L1). A layer closes in this model iff m >~ 7.5e-7 (L3-L5): this needs a stronger '200' witness (>= ~8.5e-7; the edge node value there is expected ~2.5-3e-6 by interpolating the A41 nodes 2.47e-6 / 3.33e-6) and '21|2' (7.09e-7 -> >= 8.5e-7). With the current witnesses, splitting C1+ in psi and t1 (whatif_half_both) closes all five layers: 1.63e-7, 1.90e-7, 8.80e-8, 8.62e-8, 7.00e-8.
Go/no-go: L1-L2 GO; L3-L5 NO-GO as is (witness-limited, not curvature-limited). Stage 3 should not start before a stronger '200'/'21|2' witness (longer A41-style ascent or warm start from a fresh E0/13pi/16 edge-node family) or the 2 x 2 split is chosen.
