#!/bin/bash
# A13 detached runner: <=1 GiB, one thread, nice 19; logs free memory/load every 60 s
cd "$(dirname "$0")"
PY=/workspace/ym_tmgap_2026-11-15/venv2/bin/python
( while true; do echo "$(date +%T) $(free -m | awk 'NR==2{print "avail_MiB="$7}') load=$(cut -d' ' -f1 /proc/loadavg)"; sleep 60; done ) >> res13.log 2>&1 &
MON=$!
ulimit -v 1048576
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
nice -19 $PY -P l2_config.py 6 dir > l2_config.log 2>&1
nice -19 $PY -P l2_config.py 6 rad > l2_config_rad.log 2>&1
kill $MON
echo done >> res13.log
