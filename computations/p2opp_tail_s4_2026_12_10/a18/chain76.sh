#!/bin/bash
# A76 (strictly serial): k-data at distant Delta_2D points I1=(pi/2,pi/4) and V_pi0=(pi,0) (texb22 + build25 c=0.715, same path as A67/A68 k_de);
# R=16 fibers with e's 7-node witnesses (A75) unchanged (witness-transfer test); warm-start ADMM at psi=0 and psi=pi/2; refiber with the re-solved nodes.
# Scratch /tmp/ym35/a76 (NOT committed). t0 = pi/2 + TA, t1 = pi/2 + TB.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a76; A=/tmp/ym35/a59; S8=/tmp/ym35/a68; S9=/tmp/ym35/a69; S5=/tmp/ym35/a75; mkdir -p $S
while pgrep -f "a6[0-9]_|a7[0-9]_|build25|texb22" > /dev/null; do sleep 5; done
bld() { mkdir -p $S/tx_$1; A18DATA=$S/tx_$1 TA=$2 TB=$3 ./run18.sh texb76_$1 texb22.py 4; tail -1 logs/texb76_$1.res
  TA=$2 TB=$3 TEXB=$S/tx_$1 OUT25=$S/k_$1 TAG=a76$1 ./run18.sh build76_$1 build25.py 0.715; tail -1 logs/build76_$1.res; rm -rf $S/tx_$1; }
FN_E="0:$S5/n_e_0/L.bin 0.0625:$S8/n_e_qm1/L.bin 0.125:$S9/n_e_q1/L.bin 0.1875:$S9/n_e_qm3/L.bin 0.25:$S9/n_e_q2/L.bin 0.375:$A/p1_3/L.bin 0.5:$A/p1_4/L.bin"
export CHK=4 ADAPT=0 K0=900 STOPLB=2.0e-6; RHO=3e-4
node() { # pt name psi warmdir
  WARMZ=$4/Zs.bin DATA25=$S/k_$1 BTAG=a76$1 PSI=$3 ./run18.sh admm76_$1_$2 a60_admm.py run $S/n_$1_$2 $4/L.bin $RHO 40 110 1.6; tail -1 logs/admm76_$1_$2.res; grep BEST logs/admm76_$1_$2.out | tail -1 | cut -c1-220; }
for spec in I1:0:-0.7853981633974483 V:1.5707963267948966:-1.5707963267948966; do IFS=: read p ta tb <<< "$spec"
  echo "== build $p $(date +%T) $(grep MemAvailable /proc/meminfo)"; bld $p $ta $tb
  echo "== fiber e-witness $p $(date +%T)"
  DATA25=$S/k_$p BTAG=a76$p ./run18.sh fiber76_${p}_ew a60_fiber.py $S/fib_${p}_ew 16 $FN_E; tail -1 logs/fiber76_${p}_ew.res; grep FIBER logs/fiber76_${p}_ew.out
  echo "== admm $p $(date +%T) $(grep MemAvailable /proc/meminfo)"
  node $p q4 1.5707963267948966 $A/p1_4
  node $p q0 0 $S5/n_e_0
  echo "== refiber $p $(date +%T)"
  FN2="0:$S/n_${p}_q0/L.bin 0.0625:$S8/n_e_qm1/L.bin 0.125:$S9/n_e_q1/L.bin 0.1875:$S9/n_e_qm3/L.bin 0.25:$S9/n_e_q2/L.bin 0.375:$A/p1_3/L.bin 0.5:$S/n_${p}_q4/L.bin"
  DATA25=$S/k_$p BTAG=a76$p ./run18.sh fiber76_${p}_rs a60_fiber.py $S/fib_${p}_rs 16 $FN2; tail -1 logs/fiber76_${p}_rs.res; grep FIBER logs/fiber76_${p}_rs.out
done
echo CHAIN76_DONE $(date +%T) $(grep MemAvailable /proc/meminfo)
