#!/bin/bash
# A63 (strictly serial): p2=(pi/2,pi/4) psi = pi/4, pi/8, 0 chained warm (L+Zs) at fixed rho=3e-4, STOPLB=2e-6; independent rechecks; 5-node p.l. fiber at p2 (R=8).
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a63
while pgrep -f "a60_admm|a59_recheck|a60_fiber|a63_strip" > /dev/null; do sleep 2; done
export CHK=4 ADAPT=0 K0=900 STOPLB=2.0e-6; prev=/tmp/ym35/a62/p2_2
for spec in 2:0.7853981633974483:40:270 1:0.39269908169872414:60:390 0:0.0:72:450; do IFS=: read k PS IT BU <<< "$spec"
  WARMZ=$prev/Zs.bin DATA25=/tmp/ym35/a55/kp2 BTAG=a55p2 PSI=$PS ./run18.sh admm63_p2_$k a60_admm.py run $S/p2_$k $prev/L.bin 3e-4 $IT $BU 1.6; grep BEST logs/admm63_p2_$k.out; tail -1 logs/admm63_p2_$k.res
  DATA25=/tmp/ym35/a55/kp2 BTAG=a55p2 PSI=$PS ./run18.sh rchk63_p2_$k a59_recheck.py $S/p2_$k/L.bin $S/p2_$k/recheck.json; tail -1 logs/rchk63_p2_$k.res; cat $S/p2_$k/recheck.json; echo; prev=$S/p2_$k
done
DATA25=/tmp/ym35/a55/kp2 BTAG=a55p2 ./run18.sh fiber63_p2 a60_fiber.py $S/fib_p2 8 0:$S/p2_0/L.bin 0.125:$S/p2_1/L.bin 0.25:$S/p2_2/L.bin 0.375:/tmp/ym35/a62/p2_3/L.bin 0.5:/tmp/ym35/a58/p2/L.bin; tail -1 logs/fiber63_p2.res; grep FIBER logs/fiber63_p2.out
echo CHAIN63_DONE $(date +%T)
