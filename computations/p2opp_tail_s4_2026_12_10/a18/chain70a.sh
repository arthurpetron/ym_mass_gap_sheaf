#!/bin/bash
# A70 builds (strictly serial): m' = (pi/4, pi/4+0.02) texb22 + build25; p11 = (pi/4, pi/2) build25 from A56 texb. Scratch /tmp/ym35/a70 (NOT committed).
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a70; mkdir -p $S
echo "== start $(date +%T) $(grep MemAvailable /proc/meminfo)"
mkdir -p $S/tx_mp; A18DATA=$S/tx_mp TA=-0.7853981633974483 TB=-0.7653981633974483 ./run18.sh texb70_mp texb22.py 4; tail -1 logs/texb70_mp.res
TA=-0.7853981633974483 TB=-0.7653981633974483 TEXB=$S/tx_mp OUT25=$S/k_mp TAG=a70mp ./run18.sh build70_mp build25.py 0.715; tail -1 logs/build70_mp.res; rm -rf $S/tx_mp
TA=-0.7853981633974483 TB=0.0 TEXB=/tmp/ym35/a56/p11 OUT25=$S/k_p11 TAG=a70p11 ./run18.sh build70_p11 build25.py 0.715; tail -1 logs/build70_p11.res
rm -f $S/k_mp/S*.bin $S/k_p11/S*.bin
echo CHAIN70A_DONE $(date +%T)
