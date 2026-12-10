#!/bin/bash
# Continue the margin pilot ADMM (k3admm.py admm TAG 1100 chunks, resumes from admm_ckpt.npz) until the float
# lmin_cert estimate is positive (max NMAX chunks), then rigorous* verify (k3admm.py verify TAG).
# env LMT = lmin_cert_float stop threshold (default 2e-7)
# usage: nohup ./pilot_cont.sh TAG NMAX WAITPID &
TAG=$1; NMAX=${2:-6}; WP=$3
while [ -n "$WP" ] && kill -0 $WP 2>/dev/null; do sleep 20; done
export P2OPP_MODEL=ex
cd /workspace/push_wt/computations/p2opp_slice_tail_2026_12_02
R=results/k3/$TAG
last() { python3 -c "import json; j=json.loads(open('$R/admm_log.jsonl').readlines()[-1]); print(j['lmin_cert_float'], j['mu_obj'], j['it'])"; }
for k in $(seq 1 $NMAX); do
  set -- $(last); LM=$1
  if awk "BEGIN{exit !($LM > ${LMT:-2e-7})}"; then break; fi
  ./run_capped.sh pilot_B_${TAG}_$k k3admm.py admm $TAG 1100
  echo "$(date -Is) cont $k lmin_cert_float/mu_obj/it= $(last) $(tail -n 1 results/logs/pilot_B_${TAG}_$k.res)" >> $R/pilot.log
done
./run_capped.sh pilot_V_$TAG k3admm.py verify $TAG
echo "$(date -Is) verify $(cat $R/verify_admm.json 2>/dev/null | head -c 600) $(tail -n 1 results/logs/pilot_V_$TAG.res)" >> $R/pilot.log
