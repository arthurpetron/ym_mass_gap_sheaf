#!/bin/bash
# psi-march (link 0, S0=0, c=0.68): alternate warm full-space psi_admm and bidirectional psi_cover2.
# usage: psi_march.sh TAG HI0 WARM [BUDGET]   HI0 = current certified upper end of link-0 psi; WARM = previous psi_admm npz
# One heavy job at a time; each through run_capped.sh (1 GiB AS, <=20 CPU-min, nice 19). Stops on any failure or at pi/2.
TAG=$1; HI=$2; WARM=$3; B=${4:-450}
D=$(cd "$(dirname "$0")" && pwd); cd $D; R=results/k3/$TAG; ML=$R/psi_march.log
while awk "BEGIN{exit !($HI < 1.5707963)}"; do
  P=$(python3 -c "print(round(min($HI - 0.004, 1.5707963), 4))")
  echo "$(date -Is) step psi=$P from hi=$HI warm=$WARM" >> $ML
  ./run_capped.sh psi_admm_${TAG}_$P psi_admm.py $TAG $P $B $WARM
  J=$R/psi_admm_$P.json
  if ! python3 -c "import json,sys; sys.exit(0 if json.load(open('$J'))['certified'] else 1)" 2>/dev/null; then echo "$(date -Is) FAIL admm psi=$P" >> $ML; exit 1; fi
  ./run_capped.sh psi_cover2_${TAG}_$P psi_cover2.py $TAG $P $HI $R/psi_admm_$P.npz
  C=$R/psi_cover2_$P.json
  NEW=$(python3 -c "import json; j=json.load(open('$C')); print(j['interval'][1] if j['reached_low'] else 'X')" 2>/dev/null)
  if [ -z "$NEW" ] || [ "$NEW" = X ] || awk "BEGIN{exit !($NEW <= $HI)}"; then echo "$(date -Is) FAIL cover psi=$P new=$NEW" >> $ML; exit 1; fi
  echo "$(date -Is) OK psi=$P covered [$HI,$NEW]" >> $ML
  [ -n "$PREV" ] && rm -f $R/psi_C_$PREV.npy   # rebuildable; keep npz duals
  PREV=$P; HI=$NEW; WARM=$R/psi_admm_$P.npz
done
echo "$(date -Is) DONE hi=$HI" >> $ML
