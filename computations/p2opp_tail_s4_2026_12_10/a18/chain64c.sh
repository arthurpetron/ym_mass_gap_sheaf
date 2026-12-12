#!/bin/bash
# A64c (strictly serial): third fixed-rho pass at the apex p4, psi = pi/2, warm from A64b p4b_4 (L+Zs); recheck.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a64
while pgrep -f "a60_admm|a59_recheck|a60_fiber|chain64b" > /dev/null; do sleep 2; done
export CHK=4 ADAPT=0 K0=900 STOPLB=1.0e-6; W=$S/p4b_4; PS=1.5707963267948966
WARMZ=$W/Zs.bin DATA25=/tmp/ym35/a55/kp4 BTAG=a55p4 PSI=$PS ./run18.sh admm64c_p4_4 a60_admm.py run $S/p4c_4 $W/L.bin 3e-4 30 110 1.6; grep BEST logs/admm64c_p4_4.out; tail -1 logs/admm64c_p4_4.res
DATA25=/tmp/ym35/a55/kp4 BTAG=a55p4 PSI=$PS ./run18.sh rchk64c_p4_4 a59_recheck.py $S/p4c_4/L.bin $S/p4c_4/recheck.json; grep -E '"lmin"|PV_L' $S/p4c_4/recheck.json
echo CHAIN64C_DONE $(date +%T)
