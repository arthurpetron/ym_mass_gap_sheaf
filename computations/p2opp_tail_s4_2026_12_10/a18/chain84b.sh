#!/bin/bash
# A84 (strictly serial, after chain84.sh): block inventory.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
while pgrep -f "chain84.sh|a84_global_tube|a84_tube_" > /dev/null; do sleep 5; done
echo "== blocks $(date +%T) $(grep MemAvailable /proc/meminfo)"
./run18.sh a84_blocks a84_blocks.py; tail -1 logs/a84_blocks.res; grep -E "PT|TOP|Error|error|BLOCKS_DONE" logs/a84_blocks.out | cut -c1-2500
echo CHAIN84B_DONE $(date +%T) $(grep MemAvailable /proc/meminfo)
