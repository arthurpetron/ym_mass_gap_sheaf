#!/bin/bash
# W1 queue: one job at a time, 1 GiB address space, 1 thread, python3 -P. Logs free RAM and load per job.
cd "$(dirname "$0")"
OUT=glauber_hb_open_output.txt; : > $OUT
run() {
  echo "## $(date '+%F %T %Z') free_MiB=$(free -m | awk '/Mem:/{print $7}') load=$(cut -d' ' -f1 /proc/loadavg) nproc=$(nproc) :: $*" >> $OUT
  OMP_NUM_THREADS=1 prlimit --as=1073741824 --cpu=7200 python3 -P glauber_hb_open.py "$@" >> $OUT 2>&1
}
run su2 0.779 9 200 4000 101
run u1 0.60653066 9 200 4000 102
run su2 0.779 11 200 4000 111
run u1 0.60653066 11 200 4000 112
run su2 0.779 13 150 3000 121
run u1 0.60653066 13 150 3000 122
run u1 0.472729139 9 200 3000 103
run u1 0.472729139 13 150 2000 123
echo "## done $(date '+%F %T %Z')" >> $OUT
