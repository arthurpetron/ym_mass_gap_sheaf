#!/bin/bash
# A38 part 2 (after the p = 3 resume; one heavy job at a time): P_V-suppression anatomy of dG'/dt0 at (pi/4, 0)
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
while pgrep -f "joint38.py" > /dev/null; do sleep 3; done
./run18.sh deriv38 deriv38.py
echo CHAIN38B_DONE
