#!/bin/bash
# A52: fresh st1_49 disc data at the 6 sub-centres s_j +- pi/64 (j=13,14,15), strictly serial after chain51.sh (no heavy job overlap).
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
while pgrep -f "chain51.sh" >/dev/null || pgrep -f "venv2/bin/python3 -P (pb49|pc49|st1_49)" >/dev/null; do sleep 15; done
echo "st1_52 start $(date +%T) tmpfree=$(df -BG --output=avail /tmp | tail -1)" >> logs/st1_52.log
for J in 13 14 15; do for SD in m p; do
 S=$(python3 -c "import math;print((2*$J+1)*math.pi/32 + (-1 if '$SD'=='m' else 1)*math.pi/64)")
 ./run18.sh st1_49_c$J$SD st1_49.py $S c$J$SD
 cp /tmp/ym35/a49/st1_c$J$SD.json st1_49_c$J$SD.json
 echo "c$J$SD s=$S done $(date +%T) $(tail -1 logs/st1_49_c$J$SD.res)" >> logs/st1_52.log
done; done
echo ST1_52_DONE >> logs/st1_52.log
