#!/bin/bash
# A37 part 3: Fourier-decay diagnostic, after chain37b
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
while pgrep -f "chain37b.sh" > /dev/null; do sleep 5; done
./run18.sh fourier37 fourier37.py
echo CHAIN37C_DONE
