#!/bin/bash
# A37 part 2 (runs after the p = 3 ADMM job; one heavy job at a time): exact dT/dt0 build at (pi/4, 0), T at pi/4 +- h, then deriv37.py.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
while pgrep -f "joint37.py" > /dev/null; do sleep 5; done
H=-1.5707963267948966; Q=-0.7853981633974483; h=1e-4
mkdir -p /tmp/ym35/td37 /tmp/ym35/tp37 /tmp/ym35/tm37
A18DATA=/tmp/ym35/td37 TA=$Q TB=$H ./run18.sh texd37 texd37.py 4
A18DATA=/tmp/ym35/tp37 TA=$(python3 -c "print($Q+$h)") TB=$H ./run18.sh texb37p texb22.py 4
A18DATA=/tmp/ym35/tm37 TA=$(python3 -c "print($Q-$h)") TB=$H ./run18.sh texb37m texb22.py 4
H37=$h ./run18.sh deriv37 deriv37.py
echo CHAIN37B_DONE
