#!/bin/bash
# A40 part 1 (strictly serial, one heavy job at a time): certified G'(k pi/8, 0) for the 5 missing nodes k = 1, 3, 5, 6, 7 of the uniform 9-node t1 = 0 grid
# texb22 (T_ex blocks) -> build25 (K-real build, c = 0.715, cut + tau) -> mkG40 (Gp(pi/2)); all scratch in /tmp/ym35/grid8 (NOT committed)
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; D=/tmp/ym35/grid8; mkdir -p $D
while pgrep -f "joint3|joint4|deriv3|deriv4|texb22|build25|eval40" > /dev/null; do sleep 3; done
H=-1.5707963267948966
for k in 1 3 5 6 7; do
  TA=$(python3 -c "import math;print($k*math.pi/8-math.pi/2)"); mkdir -p $D/t$k $D/k$k
  A18DATA=$D/t$k TA=$TA TB=$H ./run18.sh texb40_k$k texb22.py 4 || exit 1
  TA=$TA TB=$H TEXB=$D/t$k OUT25=$D/k$k TAG=g8k$k ./run18.sh build40_k$k build25.py 0.715 || exit 1
  DATA25=$D/k$k BTAG=g8k$k ./run18.sh mkG40_k$k mkG40.py $D/G$k.bin || exit 1
done
echo CHAIN40A_DONE
