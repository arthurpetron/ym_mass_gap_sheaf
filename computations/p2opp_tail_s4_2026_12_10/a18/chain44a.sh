#!/bin/bash
# A44 part 1 (strictly serial, one heavy job at a time): certified G'(j pi/16, 0) for the 3 remaining odd midpoints j = 11, 13, 15 on [5pi/8, pi]
# identical pipeline to chain42a.sh: texb22 (T_ex blocks) -> build25 (K-real build, c = 0.715, cut + tau) -> mkG40; scratch in /tmp/ym35/grid16 (NOT committed)
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; D=/tmp/ym35/grid16; mkdir -p $D
H=-1.5707963267948966
for j in ${JS:-11 13 15}; do
  while pgrep -f "venv2/bin/python3" > /dev/null; do sleep 3; done
  TA=$(python3 -c "import math;print($j*math.pi/16-math.pi/2)"); mkdir -p $D/t$j $D/k$j
  A18DATA=$D/t$j TA=$TA TB=$H ./run18.sh texb44_j$j texb22.py 4 || exit 1
  TA=$TA TB=$H TEXB=$D/t$j OUT25=$D/k$j TAG=g16j$j ./run18.sh build44_j$j build25.py 0.715 || exit 1
  DATA25=$D/k$j BTAG=g16j$j ./run18.sh mkG44_j$j mkG40.py $D/G$j.bin || exit 1
done
echo CHAIN44A_DONE
