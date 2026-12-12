#!/bin/bash
# A57 (strictly serial): proximal spectral bundle with compressed P_V at p1=(pi/4,pi/4) and p2=(pi/2,pi/4), psi=pi/2, warm from A56.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a57
while pgrep -f "a56_s|a57_sb|build25|texb22|pb49|pc49" > /dev/null; do sleep 3; done
export KN=10 KP=4
DATA25=/tmp/ym35/a55/kp1 BTAG=a55p1 ./run18.sh sb57_p1 a57_sb.py 1.5707963267948966 ${B1:-420} $S/sb_p1 /tmp/ym35/a56/s_p1_pi2/L.bin; tail -1 logs/sb57_p1.res
DATA25=/tmp/ym35/a55/kp2 BTAG=a55p2 ./run18.sh sb57_p2 a57_sb.py 1.5707963267948966 ${B2:-420} $S/sb_p2 /tmp/ym35/a56/s_p2_pi2/L.bin; tail -1 logs/sb57_p2.res
echo CHAIN57_DONE $(date +%T)
