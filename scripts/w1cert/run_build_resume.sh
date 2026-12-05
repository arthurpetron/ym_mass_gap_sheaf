#!/bin/bash
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONPATH=.
PY=/workspace/lhenv/bin/python
( while true; do echo "MON $(date +%H:%M:%S) avail=$(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo)MiB load=$(cut -d' ' -f1 /proc/loadavg)"; sleep 120; done ) >> monitor_$1_$2.log &
MP=$!
prlimit --as=1073741824 --cpu=7000 $PY -P build_matrix.py $1 $2 M_C$1_t$2 >> build_C$1_t$2.log 2>&1
echo "exit $?" >> build_C$1_t$2.log
kill $MP
