#!/bin/bash
# A14 detached runner: <=1 GiB, one thread, nice 19; logs free memory/load every 30 s
cd "$(dirname "$0")"
PY=/workspace/ym_tmgap_2026-11-15/venv2/bin/python3
( while true; do echo "$(date +%T) $(free -m | awk 'NR==2{print "avail_MiB="$7}') load=$(cut -d' ' -f1 /proc/loadavg)"; sleep 30; done ) >> res14.log 2>&1 &
MON=$!
ulimit -v 1048576
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 NA=200000
nice -19 $PY -P rig_L2dir.py 262144 8192 4096 2.665,2.67,2.675,2.68,2.69,2.70,2.76,2.77 bknots25.json rig_L2dir.json 2.76,2.77 > rig_L2dir.log 2>&1
nice -19 $PY -P beta_check.py > beta_check.log 2>&1
kill $MON
echo done >> res14.log
