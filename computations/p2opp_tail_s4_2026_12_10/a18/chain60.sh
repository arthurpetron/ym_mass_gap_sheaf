#!/bin/bash
# A60 (strictly serial): finish p1=(pi/4,pi/4) nodes psi = pi/8, 0 (warm L AND warm dual Z from A59, fixed rho), recheck, then p.l. fiber.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a60; A=/tmp/ym35/a59; mkdir -p $S
while pgrep -f "a5[0-9]_|a60_|build25|texb22|pb49|pc49" > /dev/null; do sleep 3; done
export CHK=4 ADAPT=0 K0=900 STOPLB=${STOPLB:-2.5e-6}
RHO=${RHO:-3e-4}
P=(0 0.39269908169872414 0.7853981633974483 1.1780972450961724 1.5707963267948966)
run() { # tag psi_idx warmL warmZ iters budget
  WARMZ=$4 DATA25=/tmp/ym35/a55/kp1 BTAG=a55p1 PSI=${P[$2]} ./run18.sh admm60_$1 a60_admm.py run $S/$1 $3 $RHO $5 $6 1.6; tail -1 logs/admm60_$1.res; grep BEST logs/admm60_$1.out
  DATA25=/tmp/ym35/a55/kp1 BTAG=a55p1 PSI=${P[$2]} ./run18.sh rchk60_$1 a59_recheck.py $S/$1/L.bin $S/$1/recheck.json; tail -1 logs/rchk60_$1.res; echo; }
run p1_1 1 $A/p1_1/L.bin $A/p1_1/Zs.bin 60 330
run p1_0 0 $A/p1_0/L.bin $A/p1_0/Zs.bin 80 450
DATA25=/tmp/ym35/a55/kp1 BTAG=a55p1 ./run18.sh fiber60_p1 a60_fiber.py $S/fib_p1 8 0:$S/p1_0/L.bin 0.125:$S/p1_1/L.bin 0.25:$A/p1_2/L.bin 0.375:$A/p1_3/L.bin 0.5:$A/p1_4/L.bin; tail -1 logs/fiber60_p1.res; grep FIBER logs/fiber60_p1.out
echo CHAIN60_DONE $(date +%T)
