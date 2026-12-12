#!/bin/bash
# A62 (strictly serial): after a62_vertices.py -> a62_cells.py (2D Perron gap + T_ex LB), then p2=(pi/2,pi/4) psi=3pi/8 ADMM (warm L+Zs from A58 p2) + recheck.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a62
while pgrep -f "a62_vertices|a60_admm|a59_recheck" > /dev/null; do sleep 3; done
./run18.sh a62_cells a62_cells.py; tail -1 logs/a62_cells.res
export CHK=4 ADAPT=0 K0=900 STOPLB=1.5e-6
WARMZ=/tmp/ym35/a58/p2/Zs.bin DATA25=/tmp/ym35/a55/kp2 BTAG=a55p2 PSI=1.1780972450961724 ./run18.sh admm62_p2_3 a60_admm.py run $S/p2_3 /tmp/ym35/a58/p2/L.bin 3e-4 60 240 1.6; tail -1 logs/admm62_p2_3.res; grep BEST logs/admm62_p2_3.out
DATA25=/tmp/ym35/a55/kp2 BTAG=a55p2 PSI=1.1780972450961724 ./run18.sh rchk62_p2_3 a59_recheck.py $S/p2_3/L.bin $S/p2_3/recheck.json; tail -1 logs/rchk62_p2_3.res
echo CHAIN62_DONE $(date +%T)
