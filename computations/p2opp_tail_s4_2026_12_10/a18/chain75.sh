#!/bin/bash
# A75 (strictly serial): Goal 1 Delta_2D survey; Goal 3 e-corner lift (psi=0 node warm-start ADMM, refiber R=16; fallback extra node psi=pi/32 + node 1).
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a75; A=/tmp/ym35/a59; S8=/tmp/ym35/a68; S9=/tmp/ym35/a69
KE=/tmp/ym35/a67/k_e0.04; BE=a67e0.04
echo "== delta map $(date +%T) $(grep MemAvailable /proc/meminfo)"
DATA25=$S8/k_dm BTAG=a68dm ./run18.sh a75_dmap a75_delta_map.py; tail -1 logs/a75_dmap.res; grep SUMMARY logs/a75_dmap.out | cut -c1-600
export CHK=4 ADAPT=0 K0=900 STOPLB=2.0e-6; RHO=3e-4
node() { WARMZ=$3/Zs.bin DATA25=$KE BTAG=$BE PSI=$2 ./run18.sh admm75_$1 a60_admm.py run $S/n_$1 $3/L.bin $RHO 40 110 1.6; tail -1 logs/admm75_$1.res; grep BEST logs/admm75_$1.out | tail -1 | cut -c1-200; }
fib() { nm=$1; shift; DATA25=$KE BTAG=$BE ./run18.sh fiber75_$nm a60_fiber.py $S/fib_$nm 16 "$@"; tail -1 logs/fiber75_$nm.res; grep FIBER logs/fiber75_$nm.out; }
echo "== e node 0 $(date +%T) $(grep MemAvailable /proc/meminfo)"
node e_0 0 $S8/n_e_q0
REST="0.0625:$S8/n_e_qm1/L.bin 0.125:$S9/n_e_q1/L.bin 0.1875:$S9/n_e_qm3/L.bin 0.25:$S9/n_e_q2/L.bin 0.375:$A/p1_3/L.bin 0.5:$A/p1_4/L.bin"
fib e_R16 0:$S/n_e_0/L.bin $REST
LB=$(python3 -c "import json;print(json.load(open('$S/fib_e_R16/fiber.json'))['fiber_LB'])" 2>/dev/null || echo 0)
echo "e fiber LB $LB"
if python3 -c "import sys; sys.exit(0 if float('$LB') < 1.4e-6 else 1)"; then
  echo "== fallback: node psi=pi/32 and node 1 $(date +%T)"
  node e_h 0.09817477042468103 $S/n_e_0
  node e_1 0.19634954084936207 $S8/n_e_qm1
  REST2="0.125:$S9/n_e_q1/L.bin 0.1875:$S9/n_e_qm3/L.bin 0.25:$S9/n_e_q2/L.bin 0.375:$A/p1_3/L.bin 0.5:$A/p1_4/L.bin"
  fib e_R16b 0:$S/n_e_0/L.bin 0.03125:$S/n_e_h/L.bin 0.0625:$S/n_e_1/L.bin $REST2
fi
echo CHAIN75_DONE $(date +%T)
