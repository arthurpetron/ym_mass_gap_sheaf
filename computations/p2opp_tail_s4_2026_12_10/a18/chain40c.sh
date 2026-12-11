#!/bin/bash
# A40 part 3 (after chain40b; strictly serial): p = 4 across all 9 nodes warm-started from the A40 p = 3 best (L_3 = 0), then deriv40.py
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
while pgrep -f "chain40b.sh|joint40.py|eval40.py" > /dev/null; do sleep 3; done
SRC=/tmp/ym35/a40p3 R0=${R0:-1.6e-5} ./run18.sh joint40_p4 joint40.py 4 ${B4:-900} && ./run18.sh deriv40 deriv40.py
echo CHAIN40C_DONE
