#!/bin/bash
# A43 (strictly serial, one heavy job at a time; prep43.py was run first, alone): schur43 g8 -> schur43 g16 -> smooth43 (j = 1 3 9)
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
w() { while pgrep -f "venv2/bin/python3" > /dev/null; do sleep 3; done; }
w; ./run18.sh schur43_g8 schur43.py 8 || { echo FAIL g8; exit 1; }
w; ./run18.sh schur43_g16 schur43.py 16 || { echo FAIL g16; exit 1; }
w; ./run18.sh smooth43 smooth43.py 1 3 9 || { echo FAIL smooth; exit 1; }
echo CHAIN43_DONE
