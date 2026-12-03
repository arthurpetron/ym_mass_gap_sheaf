#!/bin/bash
# chained capped ADMM runs (each <=1100 CPU-s, checkpoint restart), verify when float estimate > 0
TAG=${1:-c9178}; N=${2:-6}
while pgrep -f "k3admm.py admm $TAG" >/dev/null; do sleep 20; done
for k in $(seq 1 $N); do
  ./run_capped.sh k3_${TAG}_chain$k k3admm.py admm $TAG 1100
  v=$(tail -n 1 results/k3/$TAG/admm_log.jsonl | python3 -c "import json,sys;print(json.load(sys.stdin).get('lmin_cert_float',-1))")
  echo "$(date +%T) chain $k lmin_cert_float=$v" >> results/k3/$TAG/chain.log
  if python3 -c "import sys;sys.exit(0 if float('$v')>0 else 1)"; then
    ./run_capped.sh k3_${TAG}_verify$k k3admm.py verify $TAG
    if python3 -c "import json,sys;sys.exit(0 if json.load(open('results/k3/$TAG/verify_admm.json'))['certified'] else 1)"; then echo CERTIFIED >> results/k3/$TAG/chain.log; break; fi
  fi
done
