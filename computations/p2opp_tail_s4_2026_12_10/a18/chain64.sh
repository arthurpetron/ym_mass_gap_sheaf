#!/bin/bash
# A64 (strictly serial): apex p4=(pi/2,pi/2) psi = pi/2, 3pi/8, pi/4, pi/8, 0 at fixed rho=3e-4, warm from the p2 witnesses at the same psi (L+Zs; P_V is point-independent),
# STOPLB=2e-6; independent rechecks (old A57 P_V route + full eigvalsh); 5-node p.l. fiber at p4 (R=8, 32 cells).
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a64; mkdir -p $S
while pgrep -f "a60_admm|a59_recheck|a60_fiber|chain63" > /dev/null; do sleep 2; done
export CHK=4 ADAPT=0 K0=900 STOPLB=2.0e-6
for spec in 4:1.5707963267948966:/tmp/ym35/a58/p2:30:200 3:1.1780972450961724:/tmp/ym35/a62/p2_3:30:200 2:0.7853981633974483:/tmp/ym35/a63/p2_2:30:200 1:0.39269908169872414:/tmp/ym35/a63/p2_1:30:200 0:0.0:/tmp/ym35/a63/p2_0:30:200; do IFS=: read k PS W IT BU <<< "$spec"
  WARMZ=$W/Zs.bin DATA25=/tmp/ym35/a55/kp4 BTAG=a55p4 PSI=$PS ./run18.sh admm64_p4_$k a60_admm.py run $S/p4_$k $W/L.bin 3e-4 $IT $BU 1.6; grep BEST logs/admm64_p4_$k.out; tail -1 logs/admm64_p4_$k.res
  DATA25=/tmp/ym35/a55/kp4 BTAG=a55p4 PSI=$PS ./run18.sh rchk64_p4_$k a59_recheck.py $S/p4_$k/L.bin $S/p4_$k/recheck.json; tail -1 logs/rchk64_p4_$k.res; grep -E '"lmin"|PV_L' $S/p4_$k/recheck.json
done
DATA25=/tmp/ym35/a55/kp4 BTAG=a55p4 ./run18.sh fiber64_p4 a60_fiber.py $S/fib_p4 8 0:$S/p4_0/L.bin 0.125:$S/p4_1/L.bin 0.25:$S/p4_2/L.bin 0.375:$S/p4_3/L.bin 0.5:$S/p4_4/L.bin; tail -1 logs/fiber64_p4.res; grep -E "BOUNDS|FIBER" logs/fiber64_p4.out
echo CHAIN64_DONE $(date +%T)
