#!/bin/bash
# A37 part 4 (after chain37c): rebuild texb at (pi/4, 0) in /tmp/ym35/tq37, rerun deriv37.py, then L'(t0) data of the best p = 3 family.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
while pgrep -f "chain37c.sh" > /dev/null; do sleep 3; done
mkdir -p /tmp/ym35/tq37; A18DATA=/tmp/ym35/tq37 TA=-0.7853981633974483 TB=-1.5707963267948966 ./run18.sh texb37q texb22.py 4
H37=1e-4 ./run18.sh deriv37 deriv37.py
NT37=9 ./run18.sh lip37 lip37.py
echo CHAIN37D_DONE
