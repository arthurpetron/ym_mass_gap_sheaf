#!/bin/bash
# A55 part 2 (strictly serial, gated on chain55a): psi-scan of existing multipliers, then short single-psi K-real re-solves, then cross-psi evaluation.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a55
while pgrep -f "chain55a|build25" > /dev/null; do sleep 3; done
DATA25=$S/kp4 BTAG=a55p4 ./run18.sh eval55 a55_eval.py $PWD/a55_eval.json; tail -1 logs/eval55.res
W="c:w715_75,c:cb3_81_1335,c:a3_14865,f:/tmp/ym35/node41/k4/L.bin,f:/tmp/ym35/node41/k2/L.bin"
for spec in "p2 1.5707963267948966 s_p2_pi2" "p2 0.0 s_p2_0" "p1 1.5707963267948966 s_p1_pi2"; do
  set -- $spec; DATA25=$S/k$1 BTAG=a55$1 ./run18.sh solve55_$3 a55_solve.py $2 ${BUDGET:-170} $S/$3 $W; tail -1 logs/solve55_$3.res; tail -1 logs/solve55_$3.out
done
DATA25=$S/kp4 BTAG=a55p4 ./run18.sh cross55 a55_eval.py $PWD/a55_cross.json s_p2_pi2=$S/s_p2_pi2/L.bin s_p2_0=$S/s_p2_0/L.bin s_p1_pi2=$S/s_p1_pi2/L.bin; tail -1 logs/cross55.res
echo CHAIN55B_DONE $(date +%T)
