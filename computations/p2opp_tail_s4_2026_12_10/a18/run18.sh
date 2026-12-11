#!/bin/bash
# usage: run18.sh NAME script.py args -- 1 GiB AS (ulimit -v), 1 thread, nice 19, python -P (venv2), P2OPP_MODEL=ex;
# logs/NAME.out; logs/NAME.res: box MemAvailable / load / job RSS every 20 s, peak RSS at the end.
NAME=$1; shift; D=$(cd "$(dirname "$0")" && pwd); PY=/workspace/ym_tmgap_2026-11-15/venv2/bin/python3
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 P2OPP_MODEL=ex
cd $D; { echo "start $(date -Is) load=$(cut -d' ' -f1-3 /proc/loadavg)"; free -m | sed -n 2p; } > logs/$NAME.res
( ulimit -v 1048576; exec nice -n 19 $PY -P "$@" ) > logs/$NAME.out 2>&1 & PID=$!
pk=0; n=0; while kill -0 $PID 2>/dev/null; do r=$(awk '/VmRSS/{print $2}' /proc/$PID/status 2>/dev/null); [ -n "$r" ] && [ $r -gt $pk ] && pk=$r
 n=$((n+1)); if [ $((n % 10)) = 0 ]; then echo "$(date +%T) memavail_MiB=$(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo) load=$(cut -d' ' -f1 /proc/loadavg) rssKiB=$r" >> logs/$NAME.res; fi; sleep 2; done
wait $PID; ec=$?; echo "exit=$ec end $(date -Is) peakRSS_KiB=$pk memavail_MiB=$(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo)" >> logs/$NAME.res
