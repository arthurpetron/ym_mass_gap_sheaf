#!/bin/bash
# A39 part 2 (after chain39a; strictly serial): texb at (pi/4 +- 2e-4, 0), then deriv39.py
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
while pgrep -f "chain39a.sh|joint39.py" > /dev/null; do sleep 3; done
H=-1.5707963267948966; Q=-0.7853981633974483; mkdir -p /tmp/ym35/tp39 /tmp/ym35/tm39
A18DATA=/tmp/ym35/tp39 TA=-0.7851981633974483 TB=$H ./run18.sh texb39p texb22.py 4 && \
A18DATA=/tmp/ym35/tm39 TA=-0.7855981633974483 TB=$H ./run18.sh texb39m texb22.py 4 && \
./run18.sh deriv39 deriv39.py
echo CHAIN39B_DONE
