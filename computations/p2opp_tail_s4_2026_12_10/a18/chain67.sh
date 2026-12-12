#!/bin/bash
# A67 Goal 2 (strictly serial, gated on the p4 Cauchy-FFT): interior t-step test at psi = pi/2 from p1 = (pi/4, pi/4) along e0.
# For h in H: texb22 + build25 (c = 0.715) at p1 + h e0 and at p1 + (h/2) e0; recheck of the A59 p1 witness at the endpoint (no re-solve);
# fixed-rho ADMM at the endpoint warm-started from A59 p1_4 L.bin + Zs.bin; independent recheck; L_mid = (L(p1) + L(end))/2 recheck at the midpoint.
# Scratch /tmp/ym35/a67 (NOT committed).
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a67; A=/tmp/ym35/a59/p1_4; mkdir -p $S
while pgrep -f "a66_cauchy1d|a6[0-6]_|build25|texb22|pb49|pc49" > /dev/null; do sleep 5; done
export CHK=4 ADAPT=0 K0=900 STOPLB=${STOPLB:-2.0e-6}; RHO=3e-4; PSI=1.5707963267948966; Q=-0.7853981633974483
bld() { # tag TA TB
  A18DATA=$S/tx_$1 TA=$2 TB=$3 ./run18.sh texb67_$1 texb22.py 4; tail -1 logs/texb67_$1.res
  TA=$2 TB=$3 TEXB=$S/tx_$1 OUT25=$S/k_$1 TAG=a67$1 ./run18.sh build67_$1 build25.py 0.715; tail -1 logs/build67_$1.res; rm -rf $S/tx_$1; }
for h in ${H:-0.04 0.08}; do
  E=e$h; M=m$h; TE=$(python3 -c "print($Q+$h)"); TM=$(python3 -c "print($Q+$h/2)")
  echo "== h=$h $(date +%T) $(grep MemAvailable /proc/meminfo)"
  mkdir -p $S/tx_$E $S/tx_$M; bld $E $TE $Q
  DATA25=$S/k_$E BTAG=a67$E PSI=$PSI ./run18.sh rchk67_${E}_Lp1 a59_recheck.py $A/L.bin $S/rchk_${E}_Lp1.json; grep -o '"lmin": [^,]*' $S/rchk_${E}_Lp1.json
  T0=$(date +%s.%N)
  WARMZ=$A/Zs.bin DATA25=$S/k_$E BTAG=a67$E PSI=$PSI ./run18.sh admm67_$E a60_admm.py run $S/a_$E $A/L.bin $RHO 60 120 1.6; tail -1 logs/admm67_$E.res; grep BEST logs/admm67_$E.out
  echo "admm_wall_s $(python3 -c "print($(date +%s.%N)-$T0)")"
  DATA25=$S/k_$E BTAG=a67$E PSI=$PSI ./run18.sh rchk67_$E a59_recheck.py $S/a_$E/L.bin $S/rchk_$E.json; grep -o '"lmin": [^,]*\|"PV_L_fro_oldroute": [^,]*' $S/rchk_$E.json
  bld $M $TM $Q
  ./run18.sh lmid67_$h a67_lmid.py $A/L.bin $S/a_$E/L.bin $S/Lmid_$h.bin; cat logs/lmid67_$h.out
  DATA25=$S/k_$M BTAG=a67$M PSI=$PSI ./run18.sh rchk67_$M a59_recheck.py $S/Lmid_$h.bin $S/rchk_$M.json; grep -o '"lmin": [^,]*\|"PV_L_fro_oldroute": [^,]*' $S/rchk_$M.json
  DATA25=$S/k_$M BTAG=a67$M PSI=$PSI ./run18.sh rchk67_${M}_Lp1 a59_recheck.py $A/L.bin $S/rchk_${M}_Lp1.json; grep -o '"lmin": [^,]*' $S/rchk_${M}_Lp1.json
done
echo CHAIN67_DONE $(date +%T)
