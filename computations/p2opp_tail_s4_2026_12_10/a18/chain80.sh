#!/bin/bash
# A80 (strictly serial): Thrust 2 (V_pi0 witness reuse: 1-node touch-up at (pi-0.04,0.02), pure reuse at (pi-0.03,0.015)) then Thrust 1 (a80_chol_cert.py).
# Scratch /tmp/ym35/a80 (NOT committed).
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a80; S7=/tmp/ym35/a77; S8=/tmp/ym35/a78; mkdir -p $S
while pgrep -f "a7[0-9]_|build25|texb22|a60_" > /dev/null; do sleep 5; done
export CHK=4 ADAPT=1 K0=900 STOPLB=2.2e-6; RHO=3e-4; PI=3.141592653589793
bld() { mkdir -p $S/tx_$1; A18DATA=$S/tx_$1 TA=$2 TB=$3 ./run18.sh texb80_$1 texb22.py 4; tail -1 logs/texb80_$1.res
  TA=$2 TB=$3 TEXB=$S/tx_$1 OUT25=$S/k_$1 TAG=a80$1 ./run18.sh build80_$1 build25.py 0.715; tail -1 logs/build80_$1.res; rm -rf $S/tx_$1; }
W0="0:$S7/n_V_q0/L.bin"; W1="0.0625:$S8/n_V_q1/L.bin"; W2="0.125:$S8/n_V_q2/L.bin"; W3="0.1875:$S8/n_V_q3/L.bin"; W5="0.25:$S8/n_V_q5/L.bin"; W6="0.375:$S8/n_V_q6/L.bin"; W4="0.5:$S7/n_V_q4/L.bin"
fib() { DATA25=$S/k_$1 BTAG=a80$1 ./run18.sh fiber80_$2 a60_fiber.py $S/fib_$2 16 ${@:3}; tail -1 logs/fiber80_$2.res; grep FIBER logs/fiber80_$2.out | cut -c1-600; }
echo "== build Vn04 $(date +%T) $(grep MemAvailable /proc/meminfo)"; bld Vn04 1.5307963267948966 -1.5507963267948966
echo "== touch-up Vn04 psi=pi/4 $(date +%T)"
PSI=$(python3 -c "print(repr(0.25*$PI))") WARMZ=$S8/n_V_q5/Zs.bin DATA25=$S/k_Vn04 BTAG=a80Vn04 ./run18.sh admm80_Vn04_q5 a60_admm.py run $S/n_Vn04_q5 $S8/n_V_q5/L.bin $RHO 400 200 1.6
tail -1 logs/admm80_Vn04_q5.res; grep BEST logs/admm80_Vn04_q5.out | tail -1 | cut -c1-240
fib Vn04 Vn04_t1 $W0 $W1 $W2 $W3 "0.25:$S/n_Vn04_q5/L.bin" $W6 $W4
FC=$(python3 -c "import json; print(' '.join(map(str,json.load(open('$S/fib_Vn04_t1/fiber.json'))['fail_cells'])))"); echo "fail_cells after 1 node: [$FC]"
if [ -n "$FC" ]; then
  echo "== touch-up Vn04 psi=3pi/16 $(date +%T)"
  PSI=$(python3 -c "print(repr(0.1875*$PI))") WARMZ=$S8/n_V_q3/Zs.bin DATA25=$S/k_Vn04 BTAG=a80Vn04 ./run18.sh admm80_Vn04_q3 a60_admm.py run $S/n_Vn04_q3 $S8/n_V_q3/L.bin $RHO 400 200 1.6
  tail -1 logs/admm80_Vn04_q3.res; grep BEST logs/admm80_Vn04_q3.out | tail -1 | cut -c1-240
  fib Vn04 Vn04_t2 $W0 $W1 $W2 "0.1875:$S/n_Vn04_q3/L.bin" "0.25:$S/n_Vn04_q5/L.bin" $W6 $W4
fi
rm -rf $S/k_Vn04
echo "== build Vn03 $(date +%T) $(grep MemAvailable /proc/meminfo)"; bld Vn03 1.5407963267948966 -1.5557963267948966
fib Vn03 Vn03 $W0 $W1 $W2 $W3 $W5 $W6 $W4
rm -rf $S/k_Vn03
echo "== chol cert $(date +%T) $(grep MemAvailable /proc/meminfo)"
OUT80=$S WALLCAP=840 ./run18.sh a80_chol a80_chol_cert.py; tail -1 logs/a80_chol.res
echo CHAIN80_DONE $(date +%T) $(grep MemAvailable /proc/meminfo)
