#!/bin/bash
# A14 run 2 (twist directional constant) detached: <=1 GiB, one thread, nice 19; logs free memory/load every 30 s
cd "$(dirname "$0")"
PY=/workspace/ym_tmgap_2026-11-15/venv2/bin/python3
( while true; do echo "$(date +%T) $(free -m | awk 'NR==2{print "avail_MiB="$7}') load=$(cut -d' ' -f1 /proc/loadavg)"; sleep 30; done ) >> res14b.log 2>&1 &
MON=$!
ulimit -v 1048576
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 NA=200000
nice -19 $PY -P rig_L2dir.py 262144 8192 4096 2.57,2.58,2.59,2.60,2.61,2.62 bknots0.json rig_Leffdir.json 2.57,2.58,2.59,2.60,2.61,2.62 twist > rig_Leffdir.log 2>&1
kill $MON
echo done >> res14b.log
