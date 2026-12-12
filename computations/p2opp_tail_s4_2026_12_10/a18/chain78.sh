#!/bin/bash
# A78 (strictly serial): V_pi0=(pi,0) remaining 5 psi-nodes of the 7-node witness set (adaptive-rho ADMM, ADAPT=1, continuation warm start
# L+Z from the nearest solved V_pi0 node), then full R=16 (64/64) fiber.  Scratch /tmp/ym35/a78 (NOT committed).
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a78; S6=/tmp/ym35/a76; S7=/tmp/ym35/a77; mkdir -p $S
while pgrep -f "a7[0-9]_|build25|texb22" > /dev/null; do sleep 5; done
export CHK=4 ADAPT=1 K0=900 STOPLB=2.2e-6; RHO=3e-4; PI=3.141592653589793
node() { # name psi_over_pi warmdir budget
  PSI=$(python3 -c "print(repr($2*$PI))") WARMZ=$3/Zs.bin DATA25=$S6/k_V BTAG=a76V ./run18.sh admm78_V_$1 a60_admm.py run $S/n_V_$1 $3/L.bin $RHO 400 $4 1.6
  echo "node $1 psi/pi=$2 warm=$3"; tail -1 logs/admm78_V_$1.res; grep BEST logs/admm78_V_$1.out | tail -1 | cut -c1-240; }
echo "== admm $(date +%T) $(grep MemAvailable /proc/meminfo)"
node q1 0.0625 $S7/n_V_q0 270
node q2 0.125 $S/n_V_q1 270
node q3 0.1875 $S/n_V_q2 270
node q6 0.375 $S7/n_V_q4 270
node q5 0.25 $S/n_V_q6 270
echo "== fiber R16 $(date +%T) $(grep MemAvailable /proc/meminfo)"
FN="0:$S7/n_V_q0/L.bin 0.0625:$S/n_V_q1/L.bin 0.125:$S/n_V_q2/L.bin 0.1875:$S/n_V_q3/L.bin 0.25:$S/n_V_q5/L.bin 0.375:$S/n_V_q6/L.bin 0.5:$S7/n_V_q4/L.bin"
DATA25=$S6/k_V BTAG=a76V ./run18.sh fiber78_V a60_fiber.py $S/fib_V_R16 16 $FN; tail -1 logs/fiber78_V.res; grep FIBER logs/fiber78_V.out | cut -c1-400
echo CHAIN78A_DONE $(date +%T) $(grep MemAvailable /proc/meminfo)
