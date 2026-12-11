#!/bin/bash
# A53: unconditional Cauchy-FFT Schur certification of I_13..I_15 by 2 half-interval sub-discs each (d = pi/64, r = 1.05 d, per-sub-centre N, R from plan52.json),
# combined by pc53_sub.py (max of the two half-interval sup bounds per block).  Strictly serial: waits for chain51.sh / st1_52.sh and any pb49/pc49/st1_49 job.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18
while pgrep -f "chain51.sh|st1_52.sh" >/dev/null || pgrep -f "venv2/bin/python3 -P (pb49|pc49|st1_49)" >/dev/null; do sleep 15; done
echo "chain53 start $(date +%T) tmpfree=$(df -BG --output=avail /tmp | tail -1)" >> logs/chain53.log
for J in 13 14 15; do
 for SD in m p; do
  read S R N < <(python3 -c "import json;p=[x for x in json.load(open('plan52.json')) if x['tag']=='c$J$SD'][0];b=p['plans']['32'];print(repr(p['s']),b['R'],32)")
  ./run18.sh pb49_c$J$SD pb49.py $S 0.05154175447295754 $N 16 c$J$SD
  ./run18.sh pc49_c$J$SD pc49.py c$J$SD $J 0.04908738521234052 $R
  if python3 -c "import json,sys;d=json.load(open('pc49_c$J$SD.json'));sys.exit(0 if 'surplus' in d else 1)"; then rm -f /tmp/ym35/a49/c$J$SD/Z*.bin; echo "c$J$SD (N=$N R=$R) cleaned $(date +%T) tmpfree=$(df -BG --output=avail /tmp | tail -1)" >> logs/chain53.log; else echo "c$J$SD FAILED $(date +%T)" >> logs/chain53.log; fi
 done
 python3 pc53_sub.py $J >> logs/chain53.log 2>&1 || echo "pc53 c$J FAILED" >> logs/chain53.log
done
echo CHAIN53_DONE >> logs/chain53.log
