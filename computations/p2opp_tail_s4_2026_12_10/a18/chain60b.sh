#!/bin/bash
# A60b (strictly serial, after chain60.sh): midpoint nodes at p1, warm-started from the average of neighbouring witnesses (L and dual Z), then 7-node p.l. fiber.
# usage: chain60b.sh "m1 m3"   (m1 = pi/16 between nodes 0, pi/8;  m3 = 3pi/16 between pi/8, pi/4)
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a60; A=/tmp/ym35/a59
while pgrep -f "a5[0-9]_|a60_admm|a60_fiber|chain60.sh|build25|texb22|pb49|pc49" > /dev/null; do sleep 3; done
export CHK=4 ADAPT=0 K0=900 STOPLB=${STOPLB:-2.0e-6}; RHO=${RHO:-3e-4}; PY=/workspace/ym_tmgap_2026-11-15/venv2/bin/python3
FN="0:$S/p1_0/L.bin 0.125:$S/p1_1/L.bin 0.25:$A/p1_2/L.bin 0.375:$A/p1_3/L.bin 0.5:$A/p1_4/L.bin"
for m in $1; do
  case $m in m1) PS=0.19634954084936207; U=0.0625; La=$S/p1_0; Lb=$S/p1_1;; m3) PS=0.5890486225480862; U=0.1875; La=$S/p1_1; Lb=$A/p1_2;; esac
  mkdir -p $S/w_$m; $PY -P a60_avg.py $La/L.bin $Lb/L.bin $S/w_$m/L.bin; $PY -P a60_avg.py $La/Zs.bin $Lb/Zs.bin $S/w_$m/Zs.bin
  WARMZ=$S/w_$m/Zs.bin DATA25=/tmp/ym35/a55/kp1 BTAG=a55p1 PSI=$PS ./run18.sh admm60_p1_$m a60_admm.py run $S/p1_$m $S/w_$m/L.bin $RHO 60 ${BUD:-300} 1.6; tail -1 logs/admm60_p1_$m.res; grep BEST logs/admm60_p1_$m.out
  DATA25=/tmp/ym35/a55/kp1 BTAG=a55p1 PSI=$PS ./run18.sh rchk60_p1_$m a59_recheck.py $S/p1_$m/L.bin $S/p1_$m/recheck.json; tail -1 logs/rchk60_p1_$m.res; echo
  FN="$FN $U:$S/p1_$m/L.bin"
done
DATA25=/tmp/ym35/a55/kp1 BTAG=a55p1 ./run18.sh fiber60b_p1 a60_fiber.py $S/fib_p1b 8 $FN; tail -1 logs/fiber60b_p1.res; grep FIBER logs/fiber60b_p1.out
echo CHAIN60B_DONE $(date +%T)
