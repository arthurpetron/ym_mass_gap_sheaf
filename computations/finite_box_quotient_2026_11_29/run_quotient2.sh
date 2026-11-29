#!/bin/bash
# Supplement: sup over boundary classes at the largest blocks (Haar and identity bc). Sequential.
cd "$(dirname "$0")"
OUT=quotient_lower_output2.txt
: > $OUT
guard() { while ps -eo pcpu,args | awk '$1>50 && /python3/ && !/quotient_lower/ && !/awk/' | grep -q .; do sleep 30; done; }
run() { guard; echo "### $*" >> $OUT
  prlimit --as=1073741824 env OMP_NUM_THREADS=1 python3 -P quotient_lower.py "$@" >> $OUT 2>&1; }
for cfg in "5 5" "6 6"; do set -- $cfg; for g in su2 u1; do run $g $1 $2 haar 24 3 400; done; done
for g in su2 u1; do run $g 6 6 id 24 3 400; done
echo DONE >> $OUT
