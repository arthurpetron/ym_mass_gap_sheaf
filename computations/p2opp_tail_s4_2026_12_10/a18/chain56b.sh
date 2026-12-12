#!/bin/bash
# A56 part 2 (serial, gated on chain56): texb22 build at p11 = (pi/4, pi/2) (scratch /tmp/ym35/a56/p11, NOT committed), then off-diagonal check of the swap operator X.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
while pgrep -f "chain56.sh|a56_solve" > /dev/null; do sleep 3; done
mkdir -p /tmp/ym35/a56/p11; A18DATA=/tmp/ym35/a56/p11 TA=-0.7853981633974483 TB=0 ./run18.sh texb56_p11 texb22.py 4; tail -1 logs/texb56_p11.res
./run18.sh symX56 a56_symX.py; tail -2 logs/symX56.out; tail -1 logs/symX56.res
echo CHAIN56B_DONE $(date +%T)
