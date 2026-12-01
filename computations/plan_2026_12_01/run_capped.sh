#!/bin/bash
# usage: run_capped.sh NAME script.py [args...]   -- box limits: 1 GiB AS, 20 CPU-min, 1 thread, nice 19, python -P
# Logs: results/logs/NAME.{out,res}; sampler every 30 s; pauses job (SIGSTOP) if MemAvailable<25% or lake/lean running.
NAME=$1; shift
D=$(cd "$(dirname "$0")" && pwd); LOG=$D/results/logs
PY=/workspace/ym_tmgap_2026-11-15/venv2/bin/python3
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
{ echo "pre: $(date -Is) nproc=$(nproc) load=$(cut -d' ' -f1-3 /proc/loadavg)"; free -m; pgrep -af 'lake |lean ' || echo 'no lake/lean'; } > $LOG/$NAME.res
cd $D
if [[ "$1" == *.py ]]; then CMD=("$PY" -P "$@"); else CMD=("$@"); fi
nice -n 19 prlimit --as=1073741824 --cpu=1200 "${CMD[@]}" > $LOG/$NAME.out 2>&1 &
PID=$!
paused=0
while kill -0 $PID 2>/dev/null; do
  ma=$(awk '/MemAvailable/{a=$2}/MemTotal/{t=$2}END{printf "%.1f", 100*a/t}' /proc/meminfo)
  rss=$(awk '/VmRSS/{print $2}' /proc/$PID/status 2>/dev/null)
  lean=$(pgrep -f 'lake build|lean --|bin/lean ' | grep -v $$ | head -1)
  cpu=$(ps -o cputime= -p $PID 2>/dev/null)
  echo "$(date +%T) memavail%=$ma load=$(cut -d' ' -f1 /proc/loadavg) rssKB=$rss cpu=$cpu paused=$paused lean=${lean:-none}" >> $LOG/$NAME.res
  if [ $paused = 0 ] && { awk "BEGIN{exit !($ma<25)}" || [ -n "$lean" ]; }; then kill -STOP $PID; paused=1; echo "PAUSE $(date +%T)" >> $LOG/$NAME.res; fi
  if [ $paused = 1 ] && awk "BEGIN{exit !($ma>=25)}" && [ -z "$lean" ]; then kill -CONT $PID; paused=0; echo "RESUME $(date +%T)" >> $LOG/$NAME.res; fi
  sleep 30 & wait $!
done
wait $PID; echo "exit=$? end $(date -Is)" >> $LOG/$NAME.res
