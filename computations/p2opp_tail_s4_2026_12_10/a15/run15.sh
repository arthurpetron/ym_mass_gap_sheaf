#!/bin/bash
# A15 detached runner: <=1 GiB, one CPU (taskset; HiGHS ignores OMP), nice 19; logs free memory/load every 30 s. Usage: run15.sh LOGNAME cmd...
cd "$(dirname "$0")"
LOG=$1; shift
( while true; do echo "$(date +%T) $(free -m | awk 'NR==2{print "avail_MiB="$7}') load=$(cut -d' ' -f1 /proc/loadavg)"; sleep 30; done ) >> res15.log 2>&1 &
MON=$!
ulimit -v 1048576
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
echo "$(date +%T) START $LOG: $*" >> res15.log
taskset -c 0 nice -19 "$@" > "$LOG" 2>&1
echo "$(date +%T) END $LOG rc=$?" >> res15.log
kill $MON
