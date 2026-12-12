#!/bin/bash
# A82 Thrust 1 (strictly serial): finish E0 = (3pi/4, 0): 4 remaining interior psi-nodes (adaptive-rho ADMM, ADAPT=1, warm-started from
# adjacent solved E0 nodes of A81), full R=16 (64/64) fiber; then E0_near = (3pi/4, 0.03) pure reuse (ZERO ADMM). Scratch /tmp/ym35/a82 (NOT committed).
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S1=/tmp/ym35/a81; S=/tmp/ym35/a82; mkdir -p $S/w_E0
while pgrep -f "a7[0-9]_|a8[0-9]_|build25|texb22|a60_" > /dev/null; do sleep 5; done
export CHK=4 ADAPT=1 K0=900 STOPLB=2.2e-6; RHO=3e-4; PI=3.141592653589793
bld() { mkdir -p $S/tx_$1; A18DATA=$S/tx_$1 TA=$2 TB=$3 ./run18.sh texb82_$1 texb22.py 4; tail -1 logs/texb82_$1.res
  TA=$2 TB=$3 TEXB=$S/tx_$1 OUT25=$S/k_$1 TAG=a82$1 ./run18.sh build82_$1 build25.py 0.715; tail -1 logs/build82_$1.res; rm -rf $S/tx_$1; }
node() { # name psi_over_pi warmdir budget
  PSI=$(python3 -c "print(repr($2*$PI))") WARMZ=$3/Zs.bin DATA25=$S1/k_E0 BTAG=a81E0 ./run18.sh admm82_E0_$1 a60_admm.py run $S/n_E0_$1 $3/L.bin $RHO 400 $4 1.6
  echo "node $1 psi/pi=$2 warm=$3"; tail -1 logs/admm82_E0_$1.res; grep BEST logs/admm82_E0_$1.out | tail -1 | cut -c1-240; }
echo "== admm $(date +%T) $(grep MemAvailable /proc/meminfo)"
node q2 0.125 $S1/n_E0_q1 180
node q3 0.1875 $S/n_E0_q2 180
node q6 0.375 $S1/n_E0_q4 180
node q5 0.25 $S/n_E0_q6 180
FN="0:$S1/n_E0_q0/L.bin 0.0625:$S1/n_E0_q1/L.bin 0.125:$S/n_E0_q2/L.bin 0.1875:$S/n_E0_q3/L.bin 0.25:$S/n_E0_q5/L.bin 0.375:$S/n_E0_q6/L.bin 0.5:$S1/n_E0_q4/L.bin"
echo "== fiber E0 R16 $(date +%T) $(grep MemAvailable /proc/meminfo)"
DATA25=$S1/k_E0 BTAG=a81E0 ./run18.sh fiber82_E0 a60_fiber.py $S/fib_E0 16 $FN; tail -1 logs/fiber82_E0.res; grep FIBER logs/fiber82_E0.out | cut -c1-600
echo "== build E0n $(date +%T) $(grep MemAvailable /proc/meminfo)"; bld E0n 0.7853981633974483 -1.5407963267948966
DATA25=$S/k_E0n BTAG=a82E0n ./run18.sh fiber82_E0n a60_fiber.py $S/fib_E0n 16 $FN; tail -1 logs/fiber82_E0n.res; grep FIBER logs/fiber82_E0n.out | cut -c1-600
echo CHAIN82A_DONE $(date +%T) $(grep MemAvailable /proc/meminfo)
