#!/bin/bash
# A82 Thrust 2 (strictly serial, after chain82a): resumable global eta=0.20 tube cover (WALLCAP set from the remaining session budget), then verifier.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
while pgrep -f "chain82a|build25|texb22|a60_" > /dev/null; do sleep 5; done
END=${END82:-$(date -d 06:13 +%s)}; WC=$(( END - $(date +%s) )); [ $WC -lt 120 ] && WC=120
echo "== global tube $(date +%T) WALLCAP=$WC $(grep MemAvailable /proc/meminfo)"
OUT82=/tmp/ym35/a82 WALLCAP=$WC NMAX=24 ./run18.sh a82_tube a82_global_tube.py; tail -1 logs/a82_tube.res; grep -E "TILE_DONE|RUN_DONE|WALLCAP" logs/a82_tube.out
echo "== verify $(date +%T) $(grep MemAvailable /proc/meminfo)"
./run18.sh a82_verify a82_tube_verify.py; tail -1 logs/a82_verify.res; grep VERIFY logs/a82_verify.out | cut -c1-1500
echo CHAIN82B_DONE $(date +%T) $(grep MemAvailable /proc/meminfo)
