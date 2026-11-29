#!/bin/bash
# Waits for the periodic queue to finish its L<=6 runs (periodic L=8 skipped: killed here),
# then runs the open-bc set sequentially (KH=12 Metropolis hits per kernel application, closer
# to a heat bath). One heavy job at a time.
cd "$(dirname "$0")"
while ! grep -q ":: su2 0.779 8 " glauber_relax_output.txt; do sleep 20; done
pkill -f run_glauber.sh; pkill -f "glauber_relax.py su2 0.779 8"
echo "## periodic L=8 runs skipped (time budget) $(date '+%F %T %Z')" >> glauber_relax_output.txt
OUT=glauber_relax_open_output.txt; : > $OUT
run() {
  echo "## $(date '+%F %T %Z') free_MiB=$(free -m | awk '/Mem:/{print $7}') load=$(cut -d' ' -f1 /proc/loadavg) :: $*" >> $OUT
  OMP_NUM_THREADS=1 prlimit --as=1073741824 python3 -P glauber_relax_open.py "$@" >> $OUT 2>&1
}
run su2 0.779 5 200 1500 41
run u1 0.472729139 5 200 1500 42
run su2 0.779 7 150 800 51
run u1 0.472729139 7 150 800 52
run su2 0.779 9 120 400 61
run u1 0.472729139 9 120 400 62
run u1 0.60653066 9 120 400 63
echo "## done $(date '+%F %T %Z')" >> $OUT
