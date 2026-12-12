#!/bin/bash
# A69 (strictly serial): (1) re-solve e = p1+0.04e0 nodes psi = pi/8, 3pi/16, pi/4 (warm from A60/A59 p1 witnesses), independent recheck;
# (2) fibers at e (R=8, R=16), R=16 fibers at p1 and m; (3) dm = p1+0.02(1,1): R=16 fiber with m's 7-node witnesses, re-solve failing nodes, refiber.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a69; A=/tmp/ym35/a59; A6=/tmp/ym35/a60; K7=/tmp/ym35/a67; S8=/tmp/ym35/a68; mkdir -p $S
export CHK=4 ADAPT=0 K0=900 STOPLB=1.5e-6; RHO=3e-4
node() { # dataDir btag name psi warmdir
  WARMZ=$5/Zs.bin DATA25=$1 BTAG=$2 PSI=$4 ./run18.sh admm69_$3 a60_admm.py run $S/n_$3 $5/L.bin $RHO 40 ${BUD:-120} 1.6; tail -1 logs/admm69_$3.res; grep BEST logs/admm69_$3.out | tail -1 | cut -c1-160
  DATA25=$1 BTAG=$2 PSI=$4 ./run18.sh rchk69_$3 a59_recheck.py $S/n_$3/L.bin $S/n_$3/recheck.json; grep -o '"lmin": [^,]*\|"PV_L_fro_oldroute": [^,]*' $S/n_$3/recheck.json; }
fib() { # dataDir btag name R nodes...
  d=$1; b=$2; nm=$3; R=$4; shift 4; DATA25=$d BTAG=$b ./run18.sh fiber69_$nm a60_fiber.py $S/fib_$nm $R "$@"; tail -1 logs/fiber69_$nm.res; grep FIBER logs/fiber69_$nm.out; }
KE=$K7/k_e0.04; KM=$K7/k_m0.04; KD=$S8/k_dm
echo "== e nodes $(date +%T) $(grep MemAvailable /proc/meminfo)"
node $KE a67e0.04 e_q1 0.39269908169872414 $A6/p1_1
node $KE a67e0.04 e_qm3 0.5890486225480862 $A6/p1_m3
node $KE a67e0.04 e_q2 0.7853981633974483 $A/p1_2
FE="0:$S8/n_e_q0/L.bin 0.0625:$S8/n_e_qm1/L.bin 0.125:$S/n_e_q1/L.bin 0.1875:$S/n_e_qm3/L.bin 0.25:$S/n_e_q2/L.bin 0.375:$A/p1_3/L.bin 0.5:$A/p1_4/L.bin"
FM="0:$S8/n_m_q0/L.bin 0.0625:$S8/n_m_qm1/L.bin 0.125:$A6/p1_1/L.bin 0.1875:$A6/p1_m3/L.bin 0.25:$A/p1_2/L.bin 0.375:$A/p1_3/L.bin 0.5:$A/p1_4/L.bin"
FP="0:$A6/p1_0/L.bin 0.0625:$A6/p1_m1/L.bin 0.125:$A6/p1_1/L.bin 0.1875:$A6/p1_m3/L.bin 0.25:$A/p1_2/L.bin 0.375:$A/p1_3/L.bin 0.5:$A/p1_4/L.bin"
echo "== fibers $(date +%T)"
fib $KE a67e0.04 e_R8 8 $FE
fib $KE a67e0.04 e_R16 16 $FE
echo "== dm test $(date +%T)"
fib $KD a68dm dm_R16_mwit 16 $FM
fib /tmp/ym35/a55/kp1 a55p1 p1_R16 16 $FP
fib $KM a67m0.04 m_R16 16 $FM
echo "== dm nodes $(date +%T) $(grep MemAvailable /proc/meminfo)"
NEED=$(python3 -c "
import json; f=json.load(open('$S/fib_dm_R16_mwit/fiber.json')); g=[0,8,16,24,32,48,64]; s=set()
for c in f['fail_cells']:
    j=max(k for k in range(6) if g[k]<=c); s.update([j,j+1])
print(' '.join(str(x) for x in sorted(s)))")
echo "dm nodes to re-solve: $NEED"
PS=(0 0.19634954084936207 0.39269908169872414 0.5890486225480862 0.7853981633974483 1.1780972450961724 1.5707963267948966)
PU=(0 0.0625 0.125 0.1875 0.25 0.375 0.5)
WD=($S8/n_m_q0 $S8/n_m_qm1 $A6/p1_1 $A6/p1_m3 $A/p1_2 $A/p1_3 $A/p1_4)
FD=""; for j in 0 1 2 3 4 5 6; do
  if [[ " $NEED " == *" $j "* ]]; then node $KD a68dm dm_$j ${PS[$j]} ${WD[$j]}; FD="$FD ${PU[$j]}:$S/n_dm_$j/L.bin"; else FD="$FD ${PU[$j]}:${WD[$j]}/L.bin"; fi; done
[ -n "$NEED" ] && fib $KD a68dm dm_R16 16 $FD && fib $KD a68dm dm_R8 8 $FD
echo CHAIN69_DONE $(date +%T)
