#!/bin/bash
# sequential block series (one job at a time), limits per brief
export OMP_NUM_THREADS=1
cd "$(dirname "$0")"
out=block_ds_lower_output.txt; : > $out
for cfg in "0 1" "1 1" "1 2" "1 4" "2 1" "2 2" "2 4" "3 2"; do
  set -- $cfg
  for g in su2 u1; do for s in 1 2; do
    prlimit --as=1073741824 python3 -P block_ds_lower.py $g $1 $2 1.0108 6000 $s >> $out 2>&1
  done; done
done
echo DONE >> $out
