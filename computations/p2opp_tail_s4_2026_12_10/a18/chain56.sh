#!/bin/bash
# A56 (strictly serial): longer single-psi K-real re-solves with the lean pool (Qp is the bottleneck: ~5 s per projected seed vs 1.3 s per K=32 eig).
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a56
while pgrep -f "a56_s|a55_|build25|texb22|pb49|pc49" > /dev/null; do sleep 3; done
export K=32 Q=1 NPAIR=0 NPOOL=24 MOM=0.6 R0=2e-6
DATA25=/tmp/ym35/a55/kp1 BTAG=a55p1 ./run18.sh solve56_p1_pi2 a56_solve.py 1.5707963267948966 ${B1:-390} $S/s_p1_pi2 f:$S/t_p1_pi2/L.bin; tail -1 logs/solve56_p1_pi2.res
DATA25=/tmp/ym35/a55/kp2 BTAG=a55p2 ./run18.sh solve56_p2_pi2 a56_solve.py 1.5707963267948966 ${B2:-300} $S/s_p2_pi2 f:/tmp/ym35/a55/s_p2_pi2/L.bin; tail -1 logs/solve56_p2_pi2.res
echo CHAIN56_DONE $(date +%T)
