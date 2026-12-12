#!/bin/bash
# A77 (strictly serial): longer adaptive-rho ADMM continuations (ADAPT=1, warm L+Z from the A76 nodes) at I1 psi=0 and V_pi0 psi=pi/2, psi=0;
# then a77_complex_strip.py (b00 complexified spectrum / Riesz projector / strip sizing).  Scratch /tmp/ym35/a77 (NOT committed).
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a77; S6=/tmp/ym35/a76; mkdir -p $S
export CHK=4 ADAPT=1 K0=900; RHO=3e-4
node() { # pt name psi budget
  WARMZ=$S6/n_$1_$2/Zs.bin DATA25=$S6/k_$1 BTAG=a76$1 PSI=$3 ./run18.sh admm77_$1_$2 a60_admm.py run $S/n_$1_$2 $S6/n_$1_$2/L.bin $RHO 400 $4 1.6
  tail -1 logs/admm77_$1_$2.res; grep BEST logs/admm77_$1_$2.out | tail -1 | cut -c1-240; }
echo "== admm $(date +%T) $(grep MemAvailable /proc/meminfo)"
node I1 q0 0 230
node V q4 1.5707963267948966 290
node V q0 0 290
echo "== strip $(date +%T) $(grep MemAvailable /proc/meminfo)"
while [ ! -f a77_complex_strip.py ]; do sleep 5; done
./run18.sh a77_strip a77_complex_strip.py; tail -1 logs/a77_strip.res
echo CHAIN77_DONE $(date +%T) $(grep MemAvailable /proc/meminfo)
