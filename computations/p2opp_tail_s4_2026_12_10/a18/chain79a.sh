#!/bin/bash
# A79 Thrust 2 (strictly serial): (1) I1=(pi/2,pi/4) remaining 5 psi-nodes (adaptive-rho ADMM, ADAPT=1, continuation warm start L+Z from the
# nearest solved I1 node, STOPLB=2.2e-6), then full R=16 (64/64) fiber at I1.  (2) witness-reuse reach test: k-data at V_near=(pi-0.04, 0.02)
# and R=16 fiber with V_pi0's 7 A77/A78 node witnesses, ZERO ADMM iterations (fallback (pi-0.02, 0.01) if negative).  Scratch /tmp/ym35/a79 (NOT committed).
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a79; S6=/tmp/ym35/a76; S7=/tmp/ym35/a77; S8=/tmp/ym35/a78; mkdir -p $S
while pgrep -f "a7[0-9]_|build25|texb22|a60_" > /dev/null; do sleep 5; done
export CHK=4 ADAPT=1 K0=900 STOPLB=2.2e-6; RHO=3e-4; PI=3.141592653589793
node() { # name psi_over_pi warmdir budget
  PSI=$(python3 -c "print(repr($2*$PI))") WARMZ=$3/Zs.bin DATA25=$S6/k_I1 BTAG=a76I1 ./run18.sh admm79_I1_$1 a60_admm.py run $S/n_I1_$1 $3/L.bin $RHO 400 $4 1.6
  echo "node $1 psi/pi=$2 warm=$3"; tail -1 logs/admm79_I1_$1.res; grep BEST logs/admm79_I1_$1.out | tail -1 | cut -c1-240; }
echo "== admm I1 $(date +%T) $(grep MemAvailable /proc/meminfo)"
node q1 0.0625 $S7/n_I1_q0 270
node q2 0.125 $S/n_I1_q1 270
node q3 0.1875 $S/n_I1_q2 270
node q6 0.375 $S6/n_I1_q4 270
node q5 0.25 $S/n_I1_q6 270
echo "== fiber R16 I1 $(date +%T) $(grep MemAvailable /proc/meminfo)"
FN="0:$S7/n_I1_q0/L.bin 0.0625:$S/n_I1_q1/L.bin 0.125:$S/n_I1_q2/L.bin 0.1875:$S/n_I1_q3/L.bin 0.25:$S/n_I1_q5/L.bin 0.375:$S/n_I1_q6/L.bin 0.5:$S6/n_I1_q4/L.bin"
DATA25=$S6/k_I1 BTAG=a76I1 ./run18.sh fiber79_I1 a60_fiber.py $S/fib_I1_R16 16 $FN; tail -1 logs/fiber79_I1.res; grep FIBER logs/fiber79_I1.out | cut -c1-400
# ---- witness reuse at V_near (t0 = pi/2 + TA, t1 = pi/2 + TB)
FNV="0:$S7/n_V_q0/L.bin 0.0625:$S8/n_V_q1/L.bin 0.125:$S8/n_V_q2/L.bin 0.1875:$S8/n_V_q3/L.bin 0.25:$S8/n_V_q5/L.bin 0.375:$S8/n_V_q6/L.bin 0.5:$S7/n_V_q4/L.bin"
bld() { mkdir -p $S/tx_$1; A18DATA=$S/tx_$1 TA=$2 TB=$3 ./run18.sh texb79_$1 texb22.py 4; tail -1 logs/texb79_$1.res
  TA=$2 TB=$3 TEXB=$S/tx_$1 OUT25=$S/k_$1 TAG=a79$1 ./run18.sh build79_$1 build25.py 0.715; tail -1 logs/build79_$1.res; rm -rf $S/tx_$1; }
reuse() { # tag TA TB
  echo "== build $1 $(date +%T) $(grep MemAvailable /proc/meminfo)"; bld $1 $2 $3
  echo "== fiber reuse $1 $(date +%T)"
  DATA25=$S/k_$1 BTAG=a79$1 ./run18.sh fiber79_$1 a60_fiber.py $S/fib_$1 16 $FNV; tail -1 logs/fiber79_$1.res; grep FIBER logs/fiber79_$1.out | cut -c1-600; }
reuse Vn04 1.5307963267948966 -1.5507963267948966
LB=$(grep FIBER logs/fiber79_Vn04.out | python3 -c "import sys,json; print(json.loads(sys.stdin.read().split('FIBER',1)[1])['fiber_LB'])")
echo "Vn04 fiber_LB=$LB"
if python3 -c "import sys; sys.exit(0 if $LB > 0 else 1)"; then echo "Vn04 positive"; else rm -rf $S/k_Vn04; reuse Vn02 1.5507963267948966 -1.5607963267948966; fi
echo CHAIN79A_DONE $(date +%T) $(grep MemAvailable /proc/meminfo)
