#!/bin/bash
# A81 (strictly serial): larger 4D tube box next to V_pi0 ([pi-0.32,pi]x[0,0.32]x[0,0.2]x[-0.2,0.2]), then E0 psi=pi/2 node (warm from V_pi0 A77 node).
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a81; S7=/tmp/ym35/a77
while pgrep -f "chain81b|build25|texb22|a60_|a81_tube" > /dev/null; do sleep 5; done
echo "== tube big $(date +%T) $(grep MemAvailable /proc/meminfo)"
ROOT81='[[2.821592653589793,3.141592653589793],[0.0,0.32],[0.0,0.2],[-0.2,0.2]]' TAG81=_big OUT81=$S WALLCAP=330 NMAX=24 ./run18.sh a81_tube_big a81_tube_pilot.py; tail -1 logs/a81_tube_big.res
export CHK=4 ADAPT=1 K0=900 STOPLB=2.2e-6; PI=3.141592653589793
echo "== admm E0 q4 $(date +%T) $(grep MemAvailable /proc/meminfo)"
PSI=$(python3 -c "print(repr(0.5*$PI))") WARMZ=$S7/n_V_q4/Zs.bin DATA25=$S/k_E0 BTAG=a81E0 ./run18.sh admm81_E0_q4 a60_admm.py run $S/n_E0_q4 $S7/n_V_q4/L.bin 3e-4 400 330 1.6
tail -1 logs/admm81_E0_q4.res; grep BEST logs/admm81_E0_q4.out | tail -1 | cut -c1-240
echo CHAIN81C_DONE $(date +%T) $(grep MemAvailable /proc/meminfo)
# (appended, run separately as chain81d) E0 psi=pi/16 continuation from E0 q0, 150 s budget:
# PSI=0.0625*pi WARMZ=$S/n_E0_q0/Zs.bin DATA25=$S/k_E0 BTAG=a81E0 ./run18.sh admm81_E0_q1 a60_admm.py run $S/n_E0_q1 $S/n_E0_q0/L.bin 3e-4 400 150 1.6
