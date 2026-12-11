#!/bin/bash
# A44 part 2 (strictly serial): node44.py midpoint ascents j = 11, 13, 15 (warm start = average of the A41 neighbours k = (j-1)/2, (j+1)/2)
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
for j in ${JS:-11 13 15}; do
  while pgrep -f "venv2/bin/python3" > /dev/null; do sleep 3; done
  K=${K:-48} ./run18.sh node44_j$j node44.py $j ${BUD:-210} || { echo FAIL $j; exit 1; }
done
echo CHAIN44B_DONE
