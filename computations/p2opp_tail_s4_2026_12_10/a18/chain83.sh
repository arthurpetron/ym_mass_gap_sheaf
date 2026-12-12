#!/bin/bash
# A83 (strictly serial): resume global eta=0.20 tube cover from A82 checkpoint (copied to /tmp/ym35/a83), then verifier, then certifier.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
echo "== tube $(date +%T) $(grep MemAvailable /proc/meminfo)"
OUT82=/tmp/ym35/a83 WALLCAP=${WC83:-1680} NMAX=24 ./run18.sh a83_tube a83_global_tube.py; tail -1 logs/a83_tube.res; grep -E "TILE_DONE|RUN_DONE|WALLCAP" logs/a83_tube.out
echo TUBE_DONE $(date +%T)
