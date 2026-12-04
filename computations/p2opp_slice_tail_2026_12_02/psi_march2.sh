#!/bin/bash
# psi-march v2 (link 0, c=0.68): psi_admm2 (best-dual tracking) at psi_k = hi + OFF (default 0.016), then psi_cover2 down to hi and up.
# On an ADMM or join failure, retry once at hi + 0.004 (warm from the same dual); stop if that fails too.
# usage: psi_march2.sh TAG HI0 WARM [BUDGET] [OFF]. Each job goes through run_capped.sh (1 GiB AS, <=20 CPU-min, nice 19), one at a time.
TAG=$1; HI=$2; WARM=$3; B=${4:-600}; OFF=${5:-0.016}
D=$(cd "$(dirname "$0")" && pwd); cd $D; R=results/k3/$TAG; ML=$R/psi_march.log
try() {  # $1 = psi; sets NEW on success
  local P=$1; NEW=""
  echo "$(date -Is) v2 step psi=$P from hi=$HI warm=$WARM budget=$B" >> $ML
  rm -f $R/psi_admm_$P.npz
  ./run_capped.sh psi_admm2_${TAG}_$P psi_admm2.py $TAG $P $B $WARM 4
  python3 -c "import json,sys; sys.exit(0 if json.load(open('$R/psi_admm_$P.json'))['certified'] else 1)" 2>/dev/null || { echo "$(date -Is) FAIL admm psi=$P" >> $ML; return 1; }
  ./run_capped.sh psi_cover2_${TAG}_$P psi_cover2.py $TAG $P $HI $R/psi_admm_$P.npz
  NEW=$(python3 -c "import json; j=json.load(open('$R/psi_cover2_$P.json')); print(j['interval'][1] if j['reached_low'] else 'X')" 2>/dev/null)
  if [ -z "$NEW" ] || [ "$NEW" = X ] || awk "BEGIN{exit !($NEW <= $HI)}"; then echo "$(date -Is) FAIL cover psi=$P new=$NEW" >> $ML; NEW=""; return 1; fi
  return 0
}
while awk "BEGIN{exit !($HI < 1.5707963)}"; do
  P=$(python3 -c "print(round(min($HI + $OFF, 1.5707963), 4))")
  if ! try $P; then
    P=$(python3 -c "print(round(min($HI + 0.004, 1.5707963), 4))"); try $P || { echo "$(date -Is) STOP at hi=$HI" >> $ML; exit 1; }
  fi
  echo "$(date -Is) OK psi=$P covered [$HI,$NEW]" >> $ML
  rm -f $R/psi_C_$P.npy
  HI=$NEW; WARM=$R/psi_admm_$P.npz
done
echo "$(date -Is) DONE hi=$HI" >> $ML
