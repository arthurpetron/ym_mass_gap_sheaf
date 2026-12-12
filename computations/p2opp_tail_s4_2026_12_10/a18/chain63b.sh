#!/bin/bash
# A63b (strictly serial): midpoint node psi = pi/16 at p2 (cells 2-5 failed in the 5-node fiber), warm from p2_1 (L+Zs); recheck; 6-node fiber.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a63
while pgrep -f "a60_admm|a59_recheck|a60_fiber|chain63.sh" > /dev/null; do sleep 2; done
export CHK=4 ADAPT=0 K0=900 STOPLB=1.5e-6
WARMZ=$S/p2_1/Zs.bin DATA25=/tmp/ym35/a55/kp2 BTAG=a55p2 PSI=0.19634954084936207 ./run18.sh admm63_p2_m1 a60_admm.py run $S/p2_m1 $S/p2_1/L.bin 3e-4 40 210 1.6; grep BEST logs/admm63_p2_m1.out
DATA25=/tmp/ym35/a55/kp2 BTAG=a55p2 PSI=0.19634954084936207 ./run18.sh rchk63_p2_m1 a59_recheck.py $S/p2_m1/L.bin $S/p2_m1/recheck.json; cat $S/p2_m1/recheck.json; echo
DATA25=/tmp/ym35/a55/kp2 BTAG=a55p2 ./run18.sh fiber63b_p2 a60_fiber.py $S/fib_p2b 8 0:$S/p2_0/L.bin 0.0625:$S/p2_m1/L.bin 0.125:$S/p2_1/L.bin 0.25:$S/p2_2/L.bin 0.375:/tmp/ym35/a62/p2_3/L.bin 0.5:/tmp/ym35/a58/p2/L.bin; grep FIBER logs/fiber63b_p2.out
echo CHAIN63B_DONE $(date +%T)
