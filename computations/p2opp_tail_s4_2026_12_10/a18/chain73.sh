#!/bin/bash
# A73 Goal 2 (strictly serial): R=16 fiber at de with e's witnesses; then for each corner (p1, dm, e, de) re-solve the psi-nodes that limit the
# R=16 fiber (node lmin < 1.7e-6 or adjacent to a cell with LB < 1.15e-6), warm-start ADMM (CHK=4 ADAPT=0 K0=900 STOPLB=2e-6), independent recheck, refiber R=16.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a73; A=/tmp/ym35/a59; A6=/tmp/ym35/a60; S8=/tmp/ym35/a68; S9=/tmp/ym35/a69; mkdir -p $S
while pgrep -f "a6[0-9]_|a7[0-2]_|build25|texb22" > /dev/null; do sleep 5; done
export CHK=4 ADAPT=0 K0=900 STOPLB=2.0e-6; RHO=3e-4
node() { # dataDir btag name psi warmdir
  WARMZ=$5/Zs.bin DATA25=$1 BTAG=$2 PSI=$4 ./run18.sh admm73_$3 a60_admm.py run $S/n_$3 $5/L.bin $RHO 40 ${BUD:-200} 1.6; tail -1 logs/admm73_$3.res; grep BEST logs/admm73_$3.out | tail -1 | cut -c1-160
  DATA25=$1 BTAG=$2 PSI=$4 ./run18.sh rchk73_$3 a59_recheck.py $S/n_$3/L.bin $S/n_$3/recheck.json; grep -o '"lmin": [^,]*\|"PV_L_fro_oldroute": [^,]*' $S/n_$3/recheck.json; }
fib() { d=$1; b=$2; nm=$3; R=$4; shift 4; DATA25=$d BTAG=$b ./run18.sh fiber73_$nm a60_fiber.py $S/fib_$nm $R "$@"; tail -1 logs/fiber73_$nm.res; grep FIBER logs/fiber73_$nm.out; }
PS=(0 0.19634954084936207 0.39269908169872414 0.5890486225480862 0.7853981633974483 1.1780972450961724 1.5707963267948966)
PU=(0 0.0625 0.125 0.1875 0.25 0.375 0.5)
need() { python3 -c "
import json; f=json.load(open('$1')); g=[0,8,16,24,32,48,64]; l=f['lmin_pl']; c=f['cell_LB_pl']; s=set(j for j in range(7) if l[g[j]]<1.7e-6)
for i,v in enumerate(c):
    if v<1.15e-6:
        j=max(k for k in range(6) if g[k]<=i); s.update([j,j+1])
print(' '.join(str(x) for x in sorted(s)))"; }
corner() { # name dataDir btag fiberjson warmdirs(7)
  nm=$1; dd=$2; bt=$3; fj=$4; shift 4; WD=("$@"); NEED=$(need $fj); echo "== $nm nodes to re-solve: [$NEED] $(date +%T) $(grep MemAvailable /proc/meminfo)"
  FD=""; for j in 0 1 2 3 4 5 6; do
    if [[ " $NEED " == *" $j "* ]]; then w=${WD[$j]}; [ $j = 0 ] && [ -n "$W0" ] && w=$W0; node $dd $bt ${nm}_$j ${PS[$j]} $w; FD="$FD ${PU[$j]}:$S/n_${nm}_$j/L.bin"; else FD="$FD ${PU[$j]}:${WD[$j]}/L.bin"; fi; done
  fib $dd $bt ${nm}_R16 16 $FD; }
WE=($S8/n_e_q0 $S8/n_e_qm1 $S9/n_e_q1 $S9/n_e_qm3 $S9/n_e_q2 $A/p1_3 $A/p1_4)
WM=($S8/n_m_q0 $S8/n_m_qm1 $A6/p1_1 $A6/p1_m3 $A/p1_2 $A/p1_3 $A/p1_4)
WP=($A6/p1_0 $A6/p1_m1 $A6/p1_1 $A6/p1_m3 $A/p1_2 $A/p1_3 $A/p1_4)
FE=""; for j in 0 1 2 3 4 5 6; do FE="$FE ${PU[$j]}:${WE[$j]}/L.bin"; done
echo "== de fiber (e witnesses) $(date +%T) $(grep MemAvailable /proc/meminfo)"
fib $S8/k_de a68de de_R16_ewit 16 $FE
W0=$S8/n_m_q0 corner p1 /tmp/ym35/a55/kp1 a55p1 a69_fiber_p1_R16.json "${WP[@]}"
W0= corner dm $S8/k_dm a68dm a69_fiber_dm_R16_mwit.json "${WM[@]}"
W0= corner e /tmp/ym35/a67/k_e0.04 a67e0.04 a69_fiber_e_R16.json "${WE[@]}"
W0= corner de $S8/k_de a68de $S/fib_de_R16_ewit/fiber.json "${WE[@]}"
echo CHAIN73_DONE $(date +%T)
