#!/bin/bash
# A51: unconditional Cauchy-FFT Schur certification of I_10..I_12 (pc49 now reads schur44_g16.json / prep44 nodes for j>=10).
# Disc plan from A50 rtable: j=10 N=48 R=0.185; j=11 N=64 R=0.170; j=12 N=64 R=0.160.  Strictly serial; waits for chain50b.sh (pid file arg) to exit.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
WAITPID=$1; [ -n "$WAITPID" ] && while kill -0 $WAITPID 2>/dev/null; do sleep 15; done   # A51 rerun of I_11, I_12 after pb49 chunk fix
while pgrep -f "venv2/bin/python3 -P (pb49|pc49|st1_49)" >/dev/null; do sleep 15; done
echo "chain51 start $(date +%T) tmpfree=$(df -BG --output=avail /tmp | tail -1)" >> logs/chain51.log
run() { J=$1; N=$2; R=$3
 S=$(python3 -c "import math;print((2*$J+1)*math.pi/32)")
 ./run18.sh pb49_c$J pb49.py $S 0.10308350894591508 $N 16 c$J
 ./run18.sh pc49_c$J pc49.py c$J $J 0.09817477042468103 $R
 if python3 -c "import json,sys;d=json.load(open('pc49_c$J.json'));sys.exit(0 if 'surplus' in d else 1)"; then rm -f /tmp/ym35/a49/c$J/Z*.bin; echo "c$J cleaned $(date +%T) tmpfree=$(df -BG --output=avail /tmp | tail -1)" >> logs/chain51.log; else echo "c$J FAILED $(date +%T)" >> logs/chain51.log; fi
}
# run 10 48 0.185  (done 14:15, pc49_c10.json)
run 11 64 0.170
run 12 64 0.160
echo CHAIN51_DONE >> logs/chain51.log
