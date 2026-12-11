#!/bin/bash
# A25: twisted T_ex blocks at OFF-DIAGONAL offsets (a1, a2) = (rho, 3 rho) and (-rho, -3 rho); data25/<tag>/ (NOT committed)
cd "$(dirname "$0")"; R=0.028166
for spec in "od $R $(python3 -c "print(3*$R)")" "odm $(python3 -c "print(-$R)") $(python3 -c "print(-3*$R)")"; do
  set -- $spec; mkdir -p data25/$1
  A18DATA=$PWD/data25/$1 TA=$2 TB=$3 ./run18.sh texb25_$1 texb22.py 4
done
echo done > logs/texb25.done
