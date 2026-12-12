#!/bin/bash
# A65c (strictly serial; replaces the tail of chain65.sh, whose psi=0 warm-start copy was dropped by an editing slip so psi=0 never ran, and whose
# pi/4, 3pi/8 polish was stopped for time): psi=0 at p4 warm from the certified A65 psi=pi/8 witness q1_2; 5-node p.l. fiber; then Goal-2 trig runs.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a65; A=/tmp/ym35/a64
while pgrep -f "a60_admm|a59_recheck|a60_fiber|a65_trig" > /dev/null; do sleep 2; done
export CHK=4 ADAPT=0 K0=900
lm(){ python3 -c "import json;print(json.load(open('$1/recheck.json'))['lmin'])" 2>/dev/null || echo -1; }
ge(){ python3 -c "import sys;sys.exit(0 if float('$1')>=float('$2') else 1)"; }
node(){ local T=$1 PS=$2 W=$3 TG=$4 MP=$5 IT=$6 BU=$7 SL=$8 bw=$3 bl=-1; local p
  for p in $(seq 1 $MP); do local O=$S/$T"_"$p
    DATA25=/tmp/ym35/a55/kp4 BTAG=a55p4 STOPLB=$SL WARMZ=$bw/Zs.bin PSI=$PS ./run18.sh admm65_$T"_"$p a60_admm.py run $O $bw/L.bin 3e-4 $IT $BU 1.6; grep BEST logs/admm65_$T"_"$p.out; tail -1 logs/admm65_$T"_"$p.res
    DATA25=/tmp/ym35/a55/kp4 BTAG=a55p4 PSI=$PS ./run18.sh rchk65_$T"_"$p a59_recheck.py $O/L.bin $O/recheck.json; tail -1 logs/rchk65_$T"_"$p.res; grep -E '"lmin"|PV_L' $O/recheck.json
    l=$(lm $O); echo "NODE $T pass $p lmin=$l (prev best $bl)"; if ge $l $bl; then bw=$O; bl=$l; fi
    if ge $bl $TG; then break; fi
  done; echo "BESTNODE $T $bw $bl"; eval "BEST_$T=$bw"; }
node q0 0.0 $S/q1_2 1.0e-6 3 40 240 1.3e-6
Q2=$A/p4b_2; [ -s $S/q2_1/recheck.json ] && ge $(lm $S/q2_1) $(lm $A/p4b_2) && Q2=$S/q2_1
P4="0:$BEST_q0/L.bin 0.125:$S/q1_2/L.bin 0.25:$Q2/L.bin 0.375:$A/p4b_3/L.bin 0.5:$A/p4c_4/L.bin"; echo "FIBERNODES $P4"
DATA25=/tmp/ym35/a55/kp4 BTAG=a55p4 ./run18.sh fiber65_p4 a60_fiber.py $S/fib_p4 8 $P4; tail -1 logs/fiber65_p4.res; grep -E "BOUNDS|FIBER" logs/fiber65_p4.out
P2_5="0:/tmp/ym35/a63/p2_0/L.bin 0.125:/tmp/ym35/a63/p2_1/L.bin 0.25:/tmp/ym35/a63/p2_2/L.bin 0.375:/tmp/ym35/a62/p2_3/L.bin 0.5:/tmp/ym35/a58/p2/L.bin"
P1_5="0:/tmp/ym35/a60/p1_0/L.bin 0.125:/tmp/ym35/a60/p1_1/L.bin 0.25:/tmp/ym35/a59/p1_2/L.bin 0.375:/tmp/ym35/a59/p1_3/L.bin 0.5:/tmp/ym35/a59/p1_4/L.bin"
run(){ DATA25=/tmp/ym35/a55/k$1 BTAG=a55$1 ./run18.sh trig65_$1_$2 a65_trig.py $S/trig_$1_$2 8 $2 $3; tail -1 logs/trig65_$1_$2.res; grep -E "BOUNDS|TRIG" logs/trig65_$1_$2.out; }
run p4 trig2 "$P4"; run p4 minD2 "$P4"; run p2 trig2 "$P2_5"; run p1 trig2 "$P1_5"
echo CHAIN65C_DONE $(date +%T)
