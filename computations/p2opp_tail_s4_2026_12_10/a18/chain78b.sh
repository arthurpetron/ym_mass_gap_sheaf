#!/bin/bash
# A78 Thrust 1 (serial, after chain78.sh): a78_sharp_cert.py.  Scratch /tmp/ym35/a78.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
while pgrep -f "chain78.sh|a60_admm|a60_fiber" > /dev/null; do sleep 5; done
echo "== sharp $(date +%T) $(grep MemAvailable /proc/meminfo)"
OUT78=/tmp/ym35/a78 ./run18.sh a78_sharp a78_sharp_cert.py; tail -1 logs/a78_sharp.res
echo CHAIN78B_DONE $(date +%T) $(grep MemAvailable /proc/meminfo)
