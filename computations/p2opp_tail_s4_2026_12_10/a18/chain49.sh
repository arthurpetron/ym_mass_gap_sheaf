#!/bin/bash
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
for J in 1 2; do
 S=$(python3 -c "import math;print((2*$J+1)*math.pi/32)")
 ./run18.sh st1_49_c$J st1_49.py $S c$J
 ./run18.sh pb49_c$J pb49.py $S 0.10308350894591508 32 16 c$J
 ./run18.sh pc49_c$J pc49.py c$J $J 0.09817477042468103 0.25
done
echo CHAIN_DONE > logs/chain49.done
