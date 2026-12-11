#!/bin/bash
# A54 serial chain: 5 texb22 builds (scratch /tmp/ym35/a54/p*, not committed) then a54_sym.py.  ulimit 1 GiB, 1 thread, nice 19.
set -u; cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1; PY=/workspace/ym_tmgap_2026-11-15/venv2/bin/python3; ulimit -v 1048576
PI=3.141592653589793
run() { p=$1; a=$2; b=$3; mkdir -p /tmp/ym35/a54/$p; echo "BUILD $p $(date +%T) memavail $(grep MemAvailable /proc/meminfo)";
  A18DATA=/tmp/ym35/a54/$p TA=$a TB=$b nice -n 19 $PY -P texb22.py 4 > /tmp/ym35/a54/$p.log 2>&1; echo "rc $? $(tail -c 300 /tmp/ym35/a54/$p.log | tr '\n' ' ')"; }
H=$(python3 -c "print($PI/2)")
run p6 $(python3 -c "print(3*$PI/16-$PI/2)") $H
run p2 0 $(python3 -c "print($PI/4-$PI/2)")
run p9 0 $(python3 -c "print(-$PI/4-$PI/2)")
run p1 $(python3 -c "print($PI/4-$PI/2)") $(python3 -c "print($PI/4-$PI/2)")
run p4 0 0
echo "SYM $(date +%T)"; nice -n 19 $PY -P a54_sym.py > /tmp/ym35/a54/sym.log 2>&1; echo "rc $?"; echo CHAIN54_DONE $(date +%T)
