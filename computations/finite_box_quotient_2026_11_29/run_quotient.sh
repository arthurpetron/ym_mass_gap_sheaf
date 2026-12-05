#!/bin/bash
# Sequential series (one heavy job at a time). Waits while another user python3 job uses CPU.
cd "$(dirname "$0")"
OUT=quotient_lower_output.txt
: > $OUT
guard() { while ps -eo pcpu,args | awk '$1>50 && /python3/ && !/quotient_lower/ && !/awk/' | grep -q .; do sleep 30; done; }
run() { guard; echo "### $*" >> $OUT
  prlimit --as=1073741824 env OMP_NUM_THREADS=1 python3 -P quotient_lower.py "$@" >> $OUT 2>&1; }
for cfg in "2 3 600" "3 3 600" "3 4 600" "4 4 600" "4 6 500" "5 5 400" "6 6 400"; do
  set -- $cfg
  for g in su2 u1; do run $g $1 $2 typ 24 1 $3; done
done
for bc in id haar; do for cfg in "3 4" "4 4"; do set -- $cfg
  for g in su2 u1; do run $g $1 $2 $bc 24 2 600; done; done; done
echo DONE >> $OUT
