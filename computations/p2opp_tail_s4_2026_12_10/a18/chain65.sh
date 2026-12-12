#!/bin/bash
# A65 (strictly serial): close the apex p4=(pi/2,pi/2) psi-fiber. Fixed rho=3e-4 ADMM passes, each warm from the best rechecked witness (L+Zs) so far;
# psi=pi/8 from A64 p4_1, psi=0 from the best p4 psi=pi/8 witness, polish psi=pi/4 (A64 p4b_2) and 3pi/8 (A64 p4b_3); every pass independently rechecked
# (old A57 P_V route + full eigvalsh); then 5-node p.l. fiber at p4 (R=8, h=pi/64, 32 cells).
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a65; A=/tmp/ym35/a64; mkdir -p $S
while pgrep -f "a60_admm|a59_recheck|a60_fiber|a65_" > /dev/null; do sleep 2; done
export CHK=4 ADAPT=0 K0=900 DATA25=/tmp/ym35/a55/kp4 BTAG=a55p4
lm(){ python3 -c "import json;print(json.load(open('$1/recheck.json'))['lmin'])"; }
ge(){ python3 -c "import sys;sys.exit(0 if float('$1')>=float('$2') else 1)"; }
# node TAG PSI WARMDIR TARGET MAXPASS IT BUD STOPLB -> sets BEST_<TAG>
node(){ local T=$1 PS=$2 W=$3 TG=$4 MP=$5 IT=$6 BU=$7 SL=$8 bw=$3 bl=$(lm $3 2>/dev/null || echo -1); local p
  for p in $(seq 1 $MP); do local O=$S/$T"_"$p
    STOPLB=$SL WARMZ=$bw/Zs.bin PSI=$PS ./run18.sh admm65_$T"_"$p a60_admm.py run $O $bw/L.bin 3e-4 $IT $BU 1.6; grep BEST logs/admm65_$T"_"$p.out; tail -1 logs/admm65_$T"_"$p.res
    PSI=$PS ./run18.sh rchk65_$T"_"$p a59_recheck.py $O/L.bin $O/recheck.json; tail -1 logs/rchk65_$T"_"$p.res; grep -E '"lmin"|PV_L' $O/recheck.json
    l=$(lm $O); echo "NODE $T pass $p lmin=$l (prev best $bl)"; if ge $l $bl; then bw=$O; bl=$l; fi
    if ge $bl $TG; then break; fi
  done; echo "BESTNODE $T $bw $bl"; eval "BEST_$T=$bw"; }
node q1 0.39269908169872414 $A/p4_1 1.2e-6 3 40 300 1.5e-6
node q0 0.0 $S/w0 1.0e-6 4 40 300 1.3e-6
node q2 0.7853981633974483 $A/p4b_2 1.0e-6 2 20 200 1.3e-6
node q3 1.1780972450961724 $A/p4b_3 1.0e-6 2 20 200 1.3e-6
echo "FIBERNODES $BEST_q0 $BEST_q1 $BEST_q2 $BEST_q3 $A/p4c_4"
./run18.sh fiber65_p4 a60_fiber.py $S/fib_p4 8 0:$BEST_q0/L.bin 0.125:$BEST_q1/L.bin 0.25:$BEST_q2/L.bin 0.375:$BEST_q3/L.bin 0.5:$A/p4c_4/L.bin; tail -1 logs/fiber65_p4.res; grep -E "BOUNDS|FIBER" logs/fiber65_p4.out
echo CHAIN65_DONE $(date +%T)
