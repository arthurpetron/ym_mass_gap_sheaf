#!/bin/bash
# A81 Thrust 1 (strictly serial, after chain81a): 4D complex-tube cover pilot next to V_pi0 at eta = 0.20.  Scratch /tmp/ym35/a81 (Astack.bin removed at end).
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
while pgrep -f "chain81a|build25|texb22|a60_" > /dev/null; do sleep 5; done
echo "== tube pilot $(date +%T) $(grep MemAvailable /proc/meminfo)"
OUT81=/tmp/ym35/a81 WALLCAP=${WALLCAP:-700} NMAX=24 ./run18.sh a81_tube a81_tube_pilot.py; tail -1 logs/a81_tube.res
echo CHAIN81B_DONE $(date +%T) $(grep MemAvailable /proc/meminfo)
