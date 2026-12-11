#!/bin/bash
# A41 (strictly serial): decoupled single-node ascents k = ORDER, one run18.sh job at a time; each waits until no other heavy job runs
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
for k in ${ORDER:-0 1 2 3 4 5 6 7 8}; do
  while pgrep -f "node41.py|mesh41.py|joint4|deriv4|eval4|build25" > /dev/null; do sleep 3; done
  case $k in 5|6|7) B=${BUDH:-240};; *) B=${BUD:-150};; esac
  K=${K:-48} ./run18.sh node41_k$k node41.py $k $B || { echo FAIL $k; exit 1; } || { echo FAIL $k; exit 1; }
done
while pgrep -f "node41.py" > /dev/null; do sleep 3; done
./run18.sh mesh41 mesh41.py
echo CHAIN41_DONE
