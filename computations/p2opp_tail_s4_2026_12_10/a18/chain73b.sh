#!/bin/bash
# A73 Goal 2+3 (strictly serial, slim): after the de R=16 fiber (e witnesses), re-solve only psi-nodes with node lmin < 1.3e-6 at p1, dm, de
# (warm-start ADMM, CHK=4 ADAPT=0 K0=900 STOPLB=2e-6, BUD=110 s; the R=16 fiber re-evaluates lmin along psi with the witnesses, so it is the certificate),
# refiber R=16; then the Cauchy-FFT block-loop benchmark.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a73; A=/tmp/ym35/a59; A6=/tmp/ym35/a60; S8=/tmp/ym35/a68; S9=/tmp/ym35/a69
while pgrep -f "a60_fiber|a60_admm|a59_recheck" > /dev/null; do sleep 3; done
tail -1 logs/fiber73_de_R16_ewit.res; grep FIBER logs/fiber73_de_R16_ewit.out
export CHK=4 ADAPT=0 K0=900 STOPLB=2.0e-6; RHO=3e-4
node() { if [ -f $S/n_$3/L.bin ] && grep -q "exit=0" logs/admm73_$3.res 2>/dev/null; then echo "reuse $3"; grep BEST logs/admm73_$3.out | tail -1 | cut -c1-160; return; fi; WARMZ=$5/Zs.bin DATA25=$1 BTAG=$2 PSI=$4 ./run18.sh admm73_$3 a60_admm.py run $S/n_$3 $5/L.bin $RHO 40 110 1.6; tail -1 logs/admm73_$3.res; grep BEST logs/admm73_$3.out | tail -1 | cut -c1-160; }
fib() { d=$1; b=$2; nm=$3; R=$4; shift 4; DATA25=$d BTAG=$b ./run18.sh fiber73_$nm a60_fiber.py $S/fib_$nm $R "$@"; tail -1 logs/fiber73_$nm.res; grep FIBER logs/fiber73_$nm.out; }
PS=(0 0.19634954084936207 0.39269908169872414 0.5890486225480862 0.7853981633974483 1.1780972450961724 1.5707963267948966)
PU=(0 0.0625 0.125 0.1875 0.25 0.375 0.5)
need() { python3 -c "
import json; f=json.load(open('$1')); g=[0,8,16,24,32,48,64]; l=f['lmin_pl']; print(' '.join(str(j) for j in range(7) if l[g[j]]<1.3e-6))"; }
corner() { nm=$1; dd=$2; bt=$3; fj=$4; shift 4; WD=("$@"); NEED=$(need $fj); echo "== $nm nodes to re-solve: [$NEED] $(date +%T) $(grep MemAvailable /proc/meminfo)"
  FD=""; for j in 0 1 2 3 4 5 6; do
    if [[ " $NEED " == *" $j "* ]]; then w=${WD[$j]}; [ $j = 0 ] && [ -n "$W0" ] && w=$W0; node $dd $bt ${nm}_$j ${PS[$j]} $w; FD="$FD ${PU[$j]}:$S/n_${nm}_$j/L.bin"; else FD="$FD ${PU[$j]}:${WD[$j]}/L.bin"; fi; done
  fib $dd $bt ${nm}_R16 16 $FD; }
WE=($S8/n_e_q0 $S8/n_e_qm1 $S9/n_e_q1 $S9/n_e_qm3 $S9/n_e_q2 $A/p1_3 $A/p1_4)
WM=($S8/n_m_q0 $S8/n_m_qm1 $A6/p1_1 $A6/p1_m3 $A/p1_2 $A/p1_3 $A/p1_4)
WP=($A6/p1_0 $A6/p1_m1 $A6/p1_1 $A6/p1_m3 $A/p1_2 $A/p1_3 $A/p1_4)
W0=$S8/n_m_q0 corner p1 /tmp/ym35/a55/kp1 a55p1 a69_fiber_p1_R16.json "${WP[@]}"
W0= corner dm $S8/k_dm a68dm a69_fiber_dm_R16_mwit.json "${WM[@]}"
echo "== fft bench $(date +%T) $(grep MemAvailable /proc/meminfo)"
./run18.sh a73_fast a73_cauchy2d_fast.py 14 11 0.0105 19,28,31; tail -1 logs/a73_fast.res; grep -E "BLK|T7|DONE" logs/a73_fast.out | cut -c1-400
W0= corner de $S8/k_de a68de $S/fib_de_R16_ewit/fiber.json "${WE[@]}"
echo CHAIN73B_DONE $(date +%T)
