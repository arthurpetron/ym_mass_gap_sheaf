#!/bin/bash
# A65d (strictly serial, after chain65c): the 5-node p4 fiber fails on cells 0-6 (psi in [0, 7pi/64]); add the midpoint node psi = pi/16 at p4,
# warm from the average of the certified psi=0 (q0_2) and psi=pi/8 (q1_2) witnesses (L and dual Zs), recheck, then the 6-node p.l. fiber.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a65; A=/tmp/ym35/a64; PY=/workspace/ym_tmgap_2026-11-15/venv2/bin/python3
while pgrep -f "chain65c.sh|a60_admm|a59_recheck|a60_fiber|a65_trig" > /dev/null; do sleep 2; done
export CHK=4 ADAPT=0 K0=900 DATA25=/tmp/ym35/a55/kp4 BTAG=a55p4; PS=0.19634954084936207
mkdir -p $S/wm1; $PY -P a60_avg.py $S/q0_2/L.bin $S/q1_2/L.bin $S/wm1/L.bin; $PY -P a60_avg.py $S/q0_2/Zs.bin $S/q1_2/Zs.bin $S/wm1/Zs.bin
STOPLB=1.2e-6 WARMZ=$S/wm1/Zs.bin PSI=$PS ./run18.sh admm65_qm1 a60_admm.py run $S/qm1 $S/wm1/L.bin 3e-4 40 270 1.6; grep BEST logs/admm65_qm1.out; tail -1 logs/admm65_qm1.res
PSI=$PS ./run18.sh rchk65_qm1 a59_recheck.py $S/qm1/L.bin $S/qm1/recheck.json; tail -1 logs/rchk65_qm1.res; grep -E '"lmin"|PV_L' $S/qm1/recheck.json
./run18.sh fiber65b_p4 a60_fiber.py $S/fib_p4b 8 0:$S/q0_2/L.bin 0.0625:$S/qm1/L.bin 0.125:$S/q1_2/L.bin 0.25:$S/q2_1/L.bin 0.375:$A/p4b_3/L.bin 0.5:$A/p4c_4/L.bin; tail -1 logs/fiber65b_p4.res; grep -E "FIBER" logs/fiber65b_p4.out
echo CHAIN65D_DONE $(date +%T)
