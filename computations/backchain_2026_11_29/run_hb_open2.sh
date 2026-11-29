#!/bin/bash
# W1 queue, part 2 (time-limited replacement of the tail of run_hb_open.sh: L = 13 at 1500 units instead of 3000;
# matched U(1) only at L = 9).  Waits for the running u1 L=11 job; one job at a time; same limits.
cd "$(dirname "$0")"
OUT=glauber_hb_open_output.txt
while kill -0 478468 2>/dev/null; do sleep 10; done
echo "## run_hb_open.sh stopped after u1 L=11 (time budget); continuing with run_hb_open2.sh" >> $OUT
run() {
  echo "## $(date '+%F %T %Z') free_MiB=$(free -m | awk '/Mem:/{print $7}') load=$(cut -d' ' -f1 /proc/loadavg) nproc=$(nproc) :: $*" >> $OUT
  OMP_NUM_THREADS=1 prlimit --as=1073741824 --cpu=7200 python3 -P glauber_hb_open.py "$@" >> $OUT 2>&1
}
run su2 0.779 13 100 1500 121
run u1 0.60653066 13 100 1500 122
run u1 0.472729139 9 100 1500 103
echo "## done $(date '+%F %T %Z')" >> $OUT
