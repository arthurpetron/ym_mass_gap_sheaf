#!/bin/bash
# A62b (strictly serial): p2 psi = pi/4, pi/8, 0 chained warm (L+Zs) at fixed rho=3e-4, rechecks, then 5-node p.l. fiber at p2.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a62
while pgrep -f "a62_vertices|a60_admm|a59_recheck|chain62.sh" > /dev/null; do sleep 3; done
export CHK=4 ADAPT=0 K0=900 STOPLB=1.5e-6; prev=$S/p2_3
for spec in 2:0.7853981633974483 1:0.39269908169872414 0:0.0; do k=${spec%%:*}; PS=${spec#*:}
  WARMZ=$prev/Zs.bin DATA25=/tmp/ym35/a55/kp2 BTAG=a55p2 PSI=$PS ./run18.sh admm62_p2_$k a60_admm.py run $S/p2_$k $prev/L.bin 3e-4 40 120 1.6; grep BEST logs/admm62_p2_$k.out
  DATA25=/tmp/ym35/a55/kp2 BTAG=a55p2 PSI=$PS ./run18.sh rchk62_p2_$k a59_recheck.py $S/p2_$k/L.bin $S/p2_$k/recheck.json; tail -1 logs/rchk62_p2_$k.res; prev=$S/p2_$k
done
DATA25=/tmp/ym35/a55/kp2 BTAG=a55p2 ./run18.sh fiber62_p2 a60_fiber.py $S/fib_p2 8 0:$S/p2_0/L.bin 0.125:$S/p2_1/L.bin 0.25:$S/p2_2/L.bin 0.375:$S/p2_3/L.bin 0.5:/tmp/ym35/a58/p2/L.bin; tail -1 logs/fiber62_p2.res; grep FIBER logs/fiber62_p2.out
echo CHAIN62B_DONE $(date +%T)
