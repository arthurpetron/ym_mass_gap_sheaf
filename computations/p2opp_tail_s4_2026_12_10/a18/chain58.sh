#!/bin/bash
# A58 (strictly serial): full-rank ADMM (L-form, exact P_V) at p1=(pi/4,pi/4), p2=(pi/2,pi/4), psi=pi/2, warm from A57 L.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a58
while pgrep -f "a5[0-7]_|build25|texb22|pb49|pc49" > /dev/null; do sleep 3; done
export CHK=10 ADAPT=1
DATA25=/tmp/ym35/a55/kp1 BTAG=a55p1 ./run18.sh admm58_p1 a58_admm.py run $S/p1 /tmp/ym35/a57/sb_p1/L.bin 1e-3 80 230 1.6; tail -1 logs/admm58_p1.res
DATA25=/tmp/ym35/a55/kp2 BTAG=a55p2 ./run18.sh admm58_p2 a58_admm.py run $S/p2 /tmp/ym35/a57/sb_p2/L.bin 1e-3 80 230 1.6; tail -1 logs/admm58_p2.res
echo CHAIN58_DONE $(date +%T)
