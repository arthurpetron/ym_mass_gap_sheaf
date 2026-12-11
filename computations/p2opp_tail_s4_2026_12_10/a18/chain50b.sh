#!/bin/bash
# A50 (revised after st1 diagnostics): R=0.25 violates D00(R) < g/2 for j>=6, so per-centre (N, R) chosen from the certified
# tail+alias budget (A50 rplan): j=3..5 N=32 R=0.25; j=6,7,8 N=40 R=0.235/0.225/0.210; j=9 N=48 R=0.200.  Strictly serial.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
while pgrep -f "run18.sh pb49_c3" >/dev/null; do sleep 5; done
run() { J=$1; N=$2; R=$3; SKIPPB=$4
 S=$(python3 -c "import math;print((2*$J+1)*math.pi/32)")
 [ -z "$SKIPPB" ] && ./run18.sh pb49_c$J pb49.py $S 0.10308350894591508 $N 16 c$J
 ./run18.sh pc49_c$J pc49.py c$J $J 0.09817477042468103 $R
 if python3 -c "import json,sys;d=json.load(open('pc49_c$J.json'));sys.exit(0 if 'surplus' in d else 1)"; then rm -f /tmp/ym35/a49/c$J/Z*.bin; echo "c$J cleaned $(date +%T)" >> logs/chain50.clean; fi
}
run 3 32 0.25 skip
run 4 32 0.25
run 5 32 0.25
run 6 40 0.235
run 7 40 0.225
run 8 40 0.210
run 9 48 0.200
echo CHAIN_DONE > logs/chain50.done
