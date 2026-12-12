#!/bin/bash
# A64b (strictly serial): after the A64 first pass reaches psi=pi/8, stop chain64 (psi=0 deferred) and run a second fixed-rho pass at psi = pi/4, 3pi/8, pi/2 at the apex p4, each warm from its own A64 L+Zs; rechecks.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a64
while [ ! -s $S/p4_1/recheck.json ]; do sleep 2; done; pkill -f chain64.sh; sleep 1; pkill -f "admm64_p4_0"; while pgrep -f "a60_admm|a59_recheck|a60_fiber" > /dev/null; do sleep 2; done
export CHK=4 ADAPT=0 K0=900 STOPLB=1.5e-6
for spec in 2:0.7853981633974483 3:1.1780972450961724 4:1.5707963267948966; do IFS=: read k PS <<< "$spec"; W=$S/p4_$k
  WARMZ=$W/Zs.bin DATA25=/tmp/ym35/a55/kp4 BTAG=a55p4 PSI=$PS ./run18.sh admm64b_p4_$k a60_admm.py run $S/p4b_$k $W/L.bin 3e-4 40 150 1.6; grep BEST logs/admm64b_p4_$k.out; tail -1 logs/admm64b_p4_$k.res
  DATA25=/tmp/ym35/a55/kp4 BTAG=a55p4 PSI=$PS ./run18.sh rchk64b_p4_$k a59_recheck.py $S/p4b_$k/L.bin $S/p4b_$k/recheck.json; grep -E '"lmin"|PV_L' $S/p4b_$k/recheck.json
done
# fiber deferred (time budget)
echo CHAIN64B_DONE $(date +%T)
