"""8-step Birkhoff diameter Delta(B_8) of P2opp blocks (PW s<=2) for MC-typical twist/steering trajectories and spiky
alternations, vs the corrected target Delta <= 6.30 (R1W-IFTOY §1).  Reuses ladder_wt kstep_birkhoff.py (kernel on 60x60
sampled configurations; the max log cross-ratio over samples is a LOWER estimate of the true Delta).  NUMERIC, U(1)-true."""
import numpy as np, sys, os, json, time
H = '/workspace/ladder_wt/scripts/pinned_half_2026_11_30/base/p2opp'; sys.path[:0] = [H]
import kstep_birkhoff as KB
from two_step_birkhoff import logcr_max
X = KB.points(60); Y = KB.points(60)
D = np.loadtxt('results/face_jump/L6.txt'); rng = np.random.default_rng(8)
trajs = {'static (pi/2,pi/2) [reference 2.813]': [((np.pi / 2, np.pi / 2), None)] * 7,
         'alt (0,0)/(0,pi)': [(((0, 0) if u % 2 else (0, np.pi)), None) for u in range(7)],
         'alt (0,pi)/(pi,0)': [(((np.pi, 0) if u % 2 else (0, np.pi)), None) for u in range(7)]}
for m in range(4):
    rows = D[rng.choice(len(D), 7)]; tr = []
    for r in rows:
        side = 'L' if rng.random() < 0.5 else 'R'; chi = r[3] if side == 'L' else r[6]
        tr.append(((float(r[1]), float(r[4])), ([float(chi), 0, 0], side)))
    trajs[f'MC-typical #{m} (iid MC classes + steering)'] = tr
out = {}
for nm, tr in trajs.items():
    t = time.time(); B = KB.kernel(tr, X, Y)
    if B.min() <= 0: print(f'{nm}: kernel not positive (min {B.min():.2e}) -- truncation artefact, skipped', flush=True); continue
    Dl, _ = logcr_max(np.log(B)); out[nm] = float(Dl)
    print(f'k=8 {nm:45s}: sampled Delta >= {Dl:.3f} (target <= 6.30; tau = {np.tanh(Dl/4):.4f}, rate/step <= {-np.log(np.tanh(Dl/4))/8:.4f})  ({time.time()-t:.0f}s)', flush=True)
    json.dump(dict(label='NUMERIC (sampled lower estimate of Delta)', tag='U(1)-true', target=6.30, Delta=out), open('results/birkhoff8_mc.json', 'w'), indent=1)
KB.res('end')
