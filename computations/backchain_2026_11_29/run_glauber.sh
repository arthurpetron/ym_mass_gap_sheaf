#!/bin/bash
# Sequential (one heavy job at a time), 1 GiB address-space cap, single thread.
cd "$(dirname "$0")"
OUT=glauber_relax_output.txt; : > $OUT
run() {
  echo "## $(date '+%F %T %Z') free_MiB=$(free -m | awk '/Mem:/{print $7}') load=$(cut -d' ' -f1 /proc/loadavg) :: $*" >> $OUT
  OMP_NUM_THREADS=1 prlimit --as=1073741824 python3 -P glauber_relax.py "$@" >> $OUT 2>&1
}
run su2 0.779 4 200 3000 11
run u1 0.472729139 4 200 3000 12
run u1 0.60653066 4 200 3000 13
run su2 0.779 6 200 2000 21
run u1 0.472729139 6 200 2000 22
run u1 0.60653066 6 200 2000 23
run su2 0.779 8 150 1000 31
run u1 0.472729139 8 150 1000 32
run u1 0.60653066 8 150 1000 33
echo "## done $(date '+%F %T %Z')" >> $OUT
