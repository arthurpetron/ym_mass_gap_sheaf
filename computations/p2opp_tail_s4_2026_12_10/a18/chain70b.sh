#!/bin/bash
# A70 (strictly serial, after chain70a): U_X verification at the G' level, then the R=16 m' fiber with conjugated m witnesses on the fresh m' build.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a70

echo "== symX $(date +%T) $(grep MemAvailable /proc/meminfo)"
./run18.sh symX70 a70_symX_G.py; tail -1 logs/symX70.res; grep -v '^wit' logs/symX70.out | cut -c1-400
FP="0:$S/wmp_0.bin 0.0625:$S/wmp_0.0625.bin 0.125:$S/wmp_0.125.bin 0.1875:$S/wmp_0.1875.bin 0.25:$S/wmp_0.25.bin 0.375:$S/wmp_0.375.bin 0.5:$S/wmp_0.5.bin"
echo "== fiber mp R16 $(date +%T)"
DATA25=$S/k_mp BTAG=a70mp ./run18.sh fiber70_mp_R16 a60_fiber.py $S/fib_mp_R16 16 $FP; tail -1 logs/fiber70_mp_R16.res; grep FIBER logs/fiber70_mp_R16.out
echo CHAIN70B_DONE $(date +%T)
