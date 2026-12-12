#!/bin/bash
# A68b (strictly serial, replaces the tail of chain68.sh after the diagonal Cauchy-FFT): p1 witnesses fail near psi=0 at m (fiber -6.2e-7, grid psi=0 lmin -1.30e-7),
# so re-solve psi = 0 and pi/16 at m and e by fixed-rho ADMM warm-started from the A60 p1 witness (L and dual Z), independent recheck, then 7-node fibers;
# then the diagonal Cauchy-FFT at p1 along u=(1,1) (chain68.sh was stopped before reaching it), then the diagonal endpoint p1 + 0.04(1,1) at psi = pi/2 (+ midpoint if time).
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a68; A=/tmp/ym35/a59; A6=/tmp/ym35/a60; K7=/tmp/ym35/a67
while pgrep -f "a68_cauchy_dir|a60_fiber|build25|texb22" > /dev/null; do sleep 3; done
export CHK=4 ADAPT=0 K0=900 STOPLB=${STOPLB:-1.0e-6}; RHO=3e-4
node() { # x(m|e) name psi warmdir
  WARMZ=$4/Zs.bin DATA25=$K7/k_${1}0.04 BTAG=a67${1}0.04 PSI=$3 ./run18.sh admm68_$1_$2 a60_admm.py run $S/n_$1_$2 $4/L.bin $RHO 40 ${BUD:-150} 1.6; tail -1 logs/admm68_$1_$2.res; grep BEST logs/admm68_$1_$2.out | tail -1 | cut -c1-200
  DATA25=$K7/k_${1}0.04 BTAG=a67${1}0.04 PSI=$3 ./run18.sh rchk68_$1_$2 a59_recheck.py $S/n_$1_$2/L.bin $S/n_$1_$2/recheck.json; grep -o '"lmin": [^,]*\|"PV_L_fro_oldroute": [^,]*' $S/n_$1_$2/recheck.json; }
for x in m e; do
  echo "== $x nodes $(date +%T) $(grep MemAvailable /proc/meminfo)"
  node $x q0 0 $A6/p1_0; node $x qm1 0.19634954084936207 $A6/p1_m1
  FN="0:$S/n_${x}_q0/L.bin 0.0625:$S/n_${x}_qm1/L.bin 0.125:$A6/p1_1/L.bin 0.1875:$A6/p1_m3/L.bin 0.25:$A/p1_2/L.bin 0.375:$A/p1_3/L.bin 0.5:$A/p1_4/L.bin"
  DATA25=$K7/k_${x}0.04 BTAG=a67${x}0.04 ./run18.sh fiber68b_$x a60_fiber.py $S/fibb_$x 8 $FN; tail -1 logs/fiber68b_$x.res; grep FIBER logs/fiber68b_$x.out
done
echo "== cauchy diag $(date +%T)"
./run18.sh a68_diag a68_cauchy_dir.py p1diag 0.7853981633974483 0.7853981633974483 24 5 0.85 0.35 /tmp/ym35/a55/kp1 a55p1 1,1; tail -1 logs/a68_diag.res; grep DONE logs/a68_diag.out | cut -c1-600
export STOPLB=2.0e-6; PSI=1.5707963267948966
bld() { mkdir -p $S/tx_$1; A18DATA=$S/tx_$1 TA=$2 TB=$2 ./run18.sh texb68_$1 texb22.py 4; tail -1 logs/texb68_$1.res
  TA=$2 TB=$2 TEXB=$S/tx_$1 OUT25=$S/k_$1 TAG=a68$1 ./run18.sh build68_$1 build25.py 0.715; tail -1 logs/build68_$1.res; rm -rf $S/tx_$1; }
echo "== diag end $(date +%T) $(grep MemAvailable /proc/meminfo)"
bld de -0.7453981633974483
DATA25=$S/k_de BTAG=a68de PSI=$PSI ./run18.sh rchk68_de_Lp1 a59_recheck.py $A/p1_4/L.bin $S/rchk_de_Lp1.json; grep -o '"lmin": [^,]*' $S/rchk_de_Lp1.json
T0=$(date +%s.%N); WARMZ=$A/p1_4/Zs.bin DATA25=$S/k_de BTAG=a68de PSI=$PSI ./run18.sh admm68_de a60_admm.py run $S/a_de $A/p1_4/L.bin $RHO 60 120 1.6; tail -1 logs/admm68_de.res; echo "admm_wall_s $(python3 -c "print($(date +%s.%N)-$T0)")"
DATA25=$S/k_de BTAG=a68de PSI=$PSI ./run18.sh rchk68_de a59_recheck.py $S/a_de/L.bin $S/rchk_de.json; grep -o '"lmin": [^,]*\|"PV_L_fro_oldroute": [^,]*' $S/rchk_de.json
echo "== diag mid $(date +%T)"
bld dm -0.7653981633974483
DATA25=$S/k_dm BTAG=a68dm PSI=$PSI ./run18.sh rchk68_dm_Lp1 a59_recheck.py $A/p1_4/L.bin $S/rchk_dm_Lp1.json; grep -o '"lmin": [^,]*' $S/rchk_dm_Lp1.json
echo CHAIN68B_DONE $(date +%T)
