#!/bin/bash
# usage: run11.sh NAME script.py args  -- 1 GiB AS, 1 thread, nice 19, python -P; logs/NAME.out, peak RSS sampled to logs/NAME.res
NAME=$1; shift; D=$(cd "$(dirname "$0")" && pwd); PY=/workspace/ym_tmgap_2026-11-15/venv2/bin/python3
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 P2OPP_MODEL=ex
cd $D; echo "start $(date -Is) load=$(cut -d' ' -f1-3 /proc/loadavg)" > logs/$NAME.res
nice -n 19 prlimit --as=1073741824 --cpu=3000 $PY -P "$@" > logs/$NAME.out 2>&1 & PID=$!
pk=0; while kill -0 $PID 2>/dev/null; do r=$(awk '/VmRSS/{print $2}' /proc/$PID/status 2>/dev/null); [ -n "$r" ] && [ $r -gt $pk ] && pk=$r; sleep 2; done
wait $PID; ec=$?; echo "exit=$ec end $(date -Is) peakRSS_KiB=$pk" >> logs/$NAME.res
