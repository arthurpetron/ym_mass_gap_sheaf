#!/bin/bash
# A16 runner: <=1 GiB, one CPU, nice 19, OMP threads 1; logs free memory/load every 30 s. Usage: run16.sh LOGNAME cmd...
cd "$(dirname "$0")"
LOG=$1; shift
( while true; do echo "$(date +%T) $(free -m | awk 'NR==2{print "avail_MiB="$7}') load=$(cut -d' ' -f1 /proc/loadavg)"; sleep 30; done ) >> res16.log 2>&1 &
MON=$!
ulimit -v 1048576
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
echo "$(date +%T) START $LOG: $* $(free -m | awk 'NR==2{print "avail_MiB="$7}') load=$(cut -d' ' -f1 /proc/loadavg)" >> res16.log
T0=$(date +%s); taskset -c 0 nice -19 "$@" > "$LOG" 2>&1; RC=$?
echo "$(date +%T) END $LOG rc=$RC wall=$(( $(date +%s) - T0 ))s" >> res16.log
kill $MON
