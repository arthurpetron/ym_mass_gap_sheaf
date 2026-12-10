#!/bin/bash
# A12: ADMM chunks (k3admm.py admm TAG 1100 via run_capped.sh: 1 GiB, 1 thread, nice 19, -P) until lmin_cert_float > LMT, then verify.
# usage: cert_chain.sh TAG NMAX [WARMTAG]
TAG=$1; NMAX=$2; WARM=$3; export P2OPP_MODEL=ex
cd /workspace/push_wt/computations/p2opp_slice_tail_2026_12_02; R=results/k3/$TAG
[ -n "$WARM" ] && [ ! -f $R/admm_ckpt.npz ] && cp results/k3/$WARM/admm_ckpt.npz $R/admm_ckpt.npz
last() { python3 -c "import json; j=json.loads(open('$R/admm_log.jsonl').readlines()[-1]); print(j.get('lmin_cert_float',-1), j['mu_obj'], j['it'])" 2>/dev/null || echo -1 0 0; }
for k in $(seq 1 $NMAX); do
  ./run_capped.sh a12_${TAG}_$k k3admm.py admm $TAG 1100
  set -- $(last); echo "$(date -Is) chunk $k lmin_cert_float/mu_obj/it= $* $(grep -o 'rssKB=[0-9]*' results/logs/a12_${TAG}_$k.res | sort -t= -k2 -n | tail -1)" >> $R/a12.log
  if awk "BEGIN{exit !($1 > ${LMT:-1e-7})}"; then break; fi
done
./run_capped.sh a12_V_$TAG k3admm.py verify $TAG
echo "$(date -Is) verify $(python3 -c "import json;j=json.load(open('$R/verify_admm.json'));print({k:j[k] for k in ['c','it','lmin','eig_err','resid_F','g_lower','certified']})") $(grep -o 'rssKB=[0-9]*' results/logs/a12_V_$TAG.res | sort -t= -k2 -n | tail -1)" >> $R/a12.log
echo DONE >> $R/a12.log
