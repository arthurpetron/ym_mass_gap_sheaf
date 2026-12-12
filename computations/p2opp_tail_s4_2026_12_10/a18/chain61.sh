#!/bin/bash
# A61 serial chain (after a61_harm.py): verify pts, verify edge, bounds.  run18.sh: 1 GiB AS, 1 thread, nice 19, python -P.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
while pgrep -f "python3 -P a61_harm.py" > /dev/null; do sleep 5; done
MODE=pts ./run18.sh a61_vpts a61_verify.py; MODE=edge ./run18.sh a61_vedge a61_verify.py; ./run18.sh a61_bounds a61_bounds.py; echo CHAIN61_DONE $(date +%T) >> logs/a61_bounds.res
