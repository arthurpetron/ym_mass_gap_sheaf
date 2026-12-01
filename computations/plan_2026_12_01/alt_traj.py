"""PLAN 2026-12-01, test T-P2c: L2 proxy sigma2/sigma1 of k-step P2opp propagators for alternating twists not in the round-4
greedy alphabet (which lacked (0,pi)).  Same model/proxy as ladder_wt p2opp_traj.py (PW s<=2). NUMERIC, U(1)-true structure."""
import numpy as np, sys, os
L = '/workspace/ladder_wt/scripts/pinned_half_2026_11_30/base'
sys.path[:0] = [os.path.join(L, 'p2opp'), L]
import p2opp_traj as T
from p2opp_net import res
H, PI = np.pi / 2, np.pi
cases = {
 'alt (0,0)/(0,pi)': lambda k: [(((0, 0) if u % 2 else (0, PI)), '-') for u in range(k)],
 'alt (0,0)/(pi,0)': lambda k: [(((0, 0) if u % 2 else (PI, 0)), '-') for u in range(k)],
 'cycle (0,0),(0,pi),(pi,pi),(pi,0)': lambda k: [([(0, 0), (0, PI), (PI, PI), (PI, 0)][u % 4], '-') for u in range(k)],
 'alt (0,pi)/(pi/2,pi/2)': lambda k: [(((H, H) if u % 2 else (0, PI)), '-') for u in range(k)],
 'alt (0,0)/(0,pi) + steer Rx': lambda k: [(((0, 0) if u % 2 else (0, PI)), 'Rx') for u in range(k)],
 'alt (0,pi)/(pi/2,pi/2) steer Rx/Lx': lambda k: [(((H, H) if u % 2 else (0, PI)), 'Rx' if u % 2 else 'Lx') for u in range(k)],
}
for k in (2, 4, 8):
    for nm, f in cases.items(): T.rep(nm, f(k))
    res(f'k={k}')
