#!/bin/bash
# Option-3 tail test: sequential, one heavy job at a time.
cd "$(dirname "$0")"
OUT=quotient_tail_output.txt
: > $OUT
for L in 6 7 8; do for g in su2 u1; do
  echo "### $g L=$L tau=6 typ nz=16 seed=5 nmeas=1000  start $(date +%T)" >> $OUT
  prlimit --as=1073741824 env OMP_NUM_THREADS=1 python3 -P quotient_tail.py $g $L 6 typ 16 5 1000 >> $OUT 2>&1
done; done
echo DONE >> $OUT
