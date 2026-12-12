#!/bin/bash
# A55 part 1 (strictly serial): K-real build25 (c = 0.715, exact psi-Fourier coefficients C0..C8, m <= 4) at the interior points of the
# minimal triangle, from the A54 texb22 builds: p4 = (pi/2, pi/2) apex, p2 = (pi/2, pi/4) interior, p1 = (pi/4, pi/4) diagonal.  Scratch /tmp/ym35/a55/k<p> (NOT committed).
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; D=/tmp/ym35/a55; mkdir -p $D
Q=-0.7853981633974483
for spec in "p4 0 0" "p2 0 $Q" "p1 $Q $Q"; do
  set -- $spec; while pgrep -f "texb22|build25|node4|pb49|pc49|a54_sym|a55_" > /dev/null; do sleep 3; done
  echo "BUILD $1 $(date +%T) $(grep MemAvailable /proc/meminfo)"
  TA=$2 TB=$3 TEXB=/tmp/ym35/a54/$1 OUT25=$D/k$1 TAG=a55$1 ./run18.sh build55_$1 build25.py 0.715 || exit 1
  tail -2 logs/build55_$1.res
done
echo CHAIN55A_DONE $(date +%T)
