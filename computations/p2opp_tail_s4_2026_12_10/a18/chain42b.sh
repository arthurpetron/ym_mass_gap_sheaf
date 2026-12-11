#!/bin/bash
# A42 part 2 (strictly serial): node42.py midpoint ascents j = 1, 3, 5, 7, 9 (warm start = average of the A41 neighbours), then mesh42.py
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
for j in ${JS:-1 3 5 7 9}; do
  while pgrep -f "node4|mesh4|joint4|deriv4|texb22|build25|mkG40|eval40|chain42a" > /dev/null; do sleep 3; done
  K=${K:-48} ./run18.sh node42_j$j node42.py $j ${BUD:-150} || { echo FAIL $j; exit 1; }
done
while pgrep -f "node42.py" > /dev/null; do sleep 3; done
./run18.sh mesh42 mesh42.py || exit 1
echo CHAIN42B_DONE
