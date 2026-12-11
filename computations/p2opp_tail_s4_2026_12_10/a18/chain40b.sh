#!/bin/bash
# A40 part 2 (after chain40a; strictly serial): out-of-sample evaluation of the A39 p = 3 witness at all 9 nodes (+ node second differences),
# then the p = 3 primal worst-twist ascent across all 9 nodes warm-started from it (joint40.py)
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
while ! grep -q CHAIN40A_DONE chain40a.out; do sleep 5; done
while pgrep -f "joint3|joint4|deriv3|deriv4|texb22|build25|mkG40|eval40" > /dev/null; do sleep 3; done
GLMIN=1 D2=1 ./run18.sh eval40_a39p3 eval40.py /tmp/ym35/a39p3 3 a39p3 && \
SRC=/tmp/ym35/a39p3 R0=${R0:-8e-6} ./run18.sh joint40_p3 joint40.py 3 ${B3:-600}
echo CHAIN40B_DONE
