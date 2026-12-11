#!/bin/bash
# A39 part 1 (strictly serial, one heavy job at a time): p = 3 primal worst-twist ascent from the A38 best witness, then p = 4 warm-started from it (L_3 = 0)
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
while pgrep -f "joint3|deriv3|texb22|texd37" > /dev/null; do sleep 3; done
SRC=/tmp/ym35/p3 DUAL=1 ./run18.sh joint39_p3 joint39.py 3 ${B3:-330} && SRC=/tmp/ym35/a39p3 ./run18.sh joint39_p4 joint39.py 4 ${B4:-200}
echo CHAIN39A_DONE
