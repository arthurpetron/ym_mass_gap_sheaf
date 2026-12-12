#!/bin/bash
# A65 Goal 2 (strictly serial, after chain65.sh): trig-polynomial L(psi) interpolation of the certified witnesses at p4, p2, p1 (variants trig2, minD2), R=8.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a65
while pgrep -f "chain65.sh|a60_admm|a59_recheck|a60_fiber" > /dev/null; do sleep 3; done
set -- $(grep FIBERNODES $S/chain65.log | head -1); q0=$2; q1=$3; q2=$4; q3=$5; q4=$6
P4="0:$q0/L.bin 0.125:$q1/L.bin 0.25:$q2/L.bin 0.375:$q3/L.bin 0.5:$q4/L.bin"
P2_5="0:/tmp/ym35/a63/p2_0/L.bin 0.125:/tmp/ym35/a63/p2_1/L.bin 0.25:/tmp/ym35/a63/p2_2/L.bin 0.375:/tmp/ym35/a62/p2_3/L.bin 0.5:/tmp/ym35/a58/p2/L.bin"
P2_6="$P2_5 0.0625:/tmp/ym35/a63/p2_m1/L.bin"
P1_5="0:/tmp/ym35/a60/p1_0/L.bin 0.125:/tmp/ym35/a60/p1_1/L.bin 0.25:/tmp/ym35/a59/p1_2/L.bin 0.375:/tmp/ym35/a59/p1_3/L.bin 0.5:/tmp/ym35/a59/p1_4/L.bin"
P1_7="$P1_5 0.0625:/tmp/ym35/a60/p1_m1/L.bin 0.1875:/tmp/ym35/a60/p1_m3/L.bin"
run(){ DATA25=/tmp/ym35/a55/k$1 BTAG=a55$1 ./run18.sh trig65_$1_$2 a65_trig.py $S/trig_$1_$2 8 $2 $3; tail -1 logs/trig65_$1_$2.res; grep -E "BOUNDS|TRIG" logs/trig65_$1_$2.out; }
run p4 trig2 "$P4"; run p4 minD2 "$P4"
run p2 trig2 "$P2_5"; run p2 minD2 "$P2_6"
run p1 trig2 "$P1_5"; run p1 minD2 "$P1_7"
echo CHAIN65B_DONE $(date +%T)
