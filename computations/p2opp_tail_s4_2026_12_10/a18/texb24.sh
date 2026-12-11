#!/bin/bash
# A24: twisted T_ex blocks at extra offsets (sequential, one heavy job at a time). data24/<tag>/ (NOT committed)
cd "$(dirname "$0")"; R=0.028166
for spec in "r1 $R $R" "r2 $(python3 -c "print(2*$R)") $(python3 -c "print(2*$R)")" "m4 $(python3 -c "print(-4*$R)") $(python3 -c "print(-4*$R)")"; do
  set -- $spec; mkdir -p data24/$1
  A18DATA=$PWD/data24/$1 TA=$2 TB=$3 ./run18.sh texb24_$1 texb22.py 4
done
echo done > logs/texb24.done
