#!/bin/bash
export OMP_NUM_THREADS=1 PYTHONPATH=.
PY=/workspace/lhenv/bin/python
L="prlimit --as=1073741824 $PY -P z2_ladder.py"
( while true; do echo "MON $(date +%H:%M:%S) $(free -m|awk '/Mem/{print "avail="$7"MiB"}') load=$(cut -d' ' -f1 /proc/loadavg)"; sleep 60; done ) > monitor_z2.log &
MP=$!
{
$L 2 0.3,0.6,0.7,0.7613,0.85,1.0,1.5 1x1,2x2,3x3,4x4
$L 2 0.3,0.7613,1.0,1.5 1x2,1x3,1x4,1x6,1x8,1x12,1x16,2x3,2x4,2x6,2x8,3x4
$L 3 0.2,0.35,0.4407,0.5,0.7,1.0 1x1x1,1x1x2,1x1x3,1x1x4,1x2x2,1x1x5
} > z2_output.txt 2>&1
kill $MP
echo done >> z2_output.txt
