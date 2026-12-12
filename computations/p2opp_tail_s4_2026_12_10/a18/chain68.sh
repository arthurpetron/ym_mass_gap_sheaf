#!/bin/bash
# A68 (strictly serial): (1) full-psi fibers at m = p1+0.02e0, e = p1+0.04e0 with the A60 p1 7-node witnesses UNCHANGED (R=8, 32 cells);
# (2) diagonal Cauchy-FFT at p1 along u=(1,1); (3) diagonal segment [p1, p1+0.04(1,1)] at psi=pi/2 (texb22 TA=TB=-pi/4+h; t_i = pi/2 + T_i);
# (4) R=16 refined fibers at p1, m, e (64 cells).  Scratch /tmp/ym35/a68 (NOT committed).
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a68; A=/tmp/ym35/a59; A6=/tmp/ym35/a60; K7=/tmp/ym35/a67; mkdir -p $S
while pgrep -f "a6[0-7]_|build25|texb22|pb49|pc49" > /dev/null; do sleep 5; done
FN="0:$A6/p1_0/L.bin 0.0625:$A6/p1_m1/L.bin 0.125:$A6/p1_1/L.bin 0.1875:$A6/p1_m3/L.bin 0.25:$A/p1_2/L.bin 0.375:$A/p1_3/L.bin 0.5:$A/p1_4/L.bin"
echo "== fibers R8 $(date +%T) $(grep MemAvailable /proc/meminfo)"
for x in m e; do DATA25=$K7/k_${x}0.04 BTAG=a67${x}0.04 ./run18.sh fiber68_${x} a60_fiber.py $S/fib_${x} 8 $FN; tail -1 logs/fiber68_${x}.res; grep FIBER logs/fiber68_${x}.out; done
echo "== cauchy diag $(date +%T)"
./run18.sh a68_diag a68_cauchy_dir.py p1diag 0.7853981633974483 0.7853981633974483 24 5 0.85 0.35 /tmp/ym35/a55/kp1 a55p1 1,1; tail -1 logs/a68_diag.res; grep DONE logs/a68_diag.out | cut -c1-600
export CHK=4 ADAPT=0 K0=900 STOPLB=2.0e-6; RHO=3e-4; PSI=1.5707963267948966
bld() { mkdir -p $S/tx_$1; A18DATA=$S/tx_$1 TA=$2 TB=$2 ./run18.sh texb68_$1 texb22.py 4; tail -1 logs/texb68_$1.res
  TA=$2 TB=$2 TEXB=$S/tx_$1 OUT25=$S/k_$1 TAG=a68$1 ./run18.sh build68_$1 build25.py 0.715; tail -1 logs/build68_$1.res; rm -rf $S/tx_$1; }
echo "== diag end $(date +%T) $(grep MemAvailable /proc/meminfo)"
bld de -0.7453981633974483
DATA25=$S/k_de BTAG=a68de PSI=$PSI ./run18.sh rchk68_de_Lp1 a59_recheck.py $A/p1_4/L.bin $S/rchk_de_Lp1.json; grep -o '"lmin": [^,]*' $S/rchk_de_Lp1.json
T0=$(date +%s.%N); WARMZ=$A/p1_4/Zs.bin DATA25=$S/k_de BTAG=a68de PSI=$PSI ./run18.sh admm68_de a60_admm.py run $S/a_de $A/p1_4/L.bin $RHO 60 120 1.6; tail -1 logs/admm68_de.res; grep BEST logs/admm68_de.out; echo "admm_wall_s $(python3 -c "print($(date +%s.%N)-$T0)")"
DATA25=$S/k_de BTAG=a68de PSI=$PSI ./run18.sh rchk68_de a59_recheck.py $S/a_de/L.bin $S/rchk_de.json; grep -o '"lmin": [^,]*\|"PV_L_fro_oldroute": [^,]*' $S/rchk_de.json
bld dm -0.7653981633974483
./run18.sh lmid68 a67_lmid.py $A/p1_4/L.bin $S/a_de/L.bin $S/Lmid_d.bin; cat logs/lmid68.out
DATA25=$S/k_dm BTAG=a68dm PSI=$PSI ./run18.sh rchk68_dm a59_recheck.py $S/Lmid_d.bin $S/rchk_dm.json; grep -o '"lmin": [^,]*' $S/rchk_dm.json
DATA25=$S/k_dm BTAG=a68dm PSI=$PSI ./run18.sh rchk68_dm_Lp1 a59_recheck.py $A/p1_4/L.bin $S/rchk_dm_Lp1.json; grep -o '"lmin": [^,]*' $S/rchk_dm_Lp1.json
echo "== fibers R16 $(date +%T)"
for x in p1:/tmp/ym35/a55/kp1:a55p1 m:$K7/k_m0.04:a67m0.04 e:$K7/k_e0.04:a67e0.04; do IFS=: read t dd bt <<< "$x"
  DATA25=$dd BTAG=$bt ./run18.sh fiber68r16_$t a60_fiber.py $S/fib16_$t 16 $FN; tail -1 logs/fiber68r16_$t.res; grep FIBER logs/fiber68r16_$t.out; done
echo CHAIN68_DONE $(date +%T)
