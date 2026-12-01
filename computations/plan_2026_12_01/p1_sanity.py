"""sanity: P1 half-cube (ladder_wt half_cube.py, N4) static full gap at theta = pi, S = 2; expected 1.69139."""
import sys; sys.path.insert(0, '/workspace/ladder_wt/scripts/pinned_half_2026_11_30')
import numpy as np, json, half_cube as HC
ev, lab, _ = HC.spectrum(2, np.pi, k=4); g = float(-np.log(ev[1] / ev[0])); print(f'P1 S=2 theta=pi: full gap {g:.5f} (expected 1.69139)', flush=True)
json.dump(dict(label='NUMERIC', P1_gap_theta_pi_S2=g), open('results/p1_sanity.json', 'w')); HC.log_res('end')
