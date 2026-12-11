#!/bin/bash
# A50: st1_49 diagnostics at centres j=3..15, then pb49 -> pc49 on I_3..I_9 (strictly serial); Z*.bin scratch removed after each verified pc49.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
for J in 3 4 5 6 7 8 9 10 11 12 13 14 15; do
 S=$(python3 -c "import math;print((2*$J+1)*math.pi/32)")
 ./run18.sh st1_49_c$J st1_49.py $S c$J
done
echo ST1_DONE > logs/chain50_st1.done
for J in 3 4 5 6 7 8 9; do
 S=$(python3 -c "import math;print((2*$J+1)*math.pi/32)")
 ./run18.sh pb49_c$J pb49.py $S 0.10308350894591508 32 16 c$J
 ./run18.sh pc49_c$J pc49.py c$J $J 0.09817477042468103 0.25
 if python3 -c "import json,sys;d=json.load(open('pc49_c$J.json'));sys.exit(0 if 'surplus' in d else 1)"; then rm -f /tmp/ym35/a49/c$J/Z*.bin; echo "c$J cleaned $(date +%T)" >> logs/chain50.clean; fi
done
echo CHAIN_DONE > logs/chain50.done
