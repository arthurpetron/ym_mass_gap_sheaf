#!/bin/bash
# A79 Thrust 1 (serial, after chain79a.sh): a79_rigorous_cert.py.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
while pgrep -f "chain79a.sh|a60_admm|a60_fiber|build25|texb22" > /dev/null; do sleep 5; done
echo "== rig $(date +%T) $(grep MemAvailable /proc/meminfo)"
OUT79=/tmp/ym35/a79 ./run18.sh a79_rig a79_rigorous_cert.py; tail -1 logs/a79_rig.res
echo CHAIN79B_DONE $(date +%T) $(grep MemAvailable /proc/meminfo)
