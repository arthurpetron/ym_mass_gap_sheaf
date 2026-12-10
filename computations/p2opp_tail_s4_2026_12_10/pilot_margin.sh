#!/bin/bash
# Margin pilot (Addendum 9): S=2 exact-compression (P2OPP_MODEL=ex) psi=0 slice certificate at c=C, fresh (cold) ADMM.
# usage: pilot_margin.sh TAG C NCHUNK   (runs in computations/p2opp_slice_tail_2026_12_02; each chunk <= 1100 CPU-s via run_capped.sh)
TAG=$1; C=$2; N=$3
export P2OPP_MODEL=ex
cd /workspace/push_wt/computations/p2opp_slice_tail_2026_12_02
R=results/k3/$TAG; mkdir -p $R; PY=/workspace/ym_tmgap_2026-11-15/venv2/bin/python3
[ -f $R/X.npz ] || ./run_capped.sh pilot_G_$TAG k3.py G 0 0 0 $TAG
[ -f $R/Vm.npz ] || ./run_capped.sh pilot_V_$TAG k3admm.py vbuild $TAG
$PY -c "
import numpy as np; L=np.load('results/k3/c9178/lin.npz'); np.savez('$R/lin.npz', cones=L['cones'], c=$C, n=L['n'], obj=np.zeros(1), trace=np.zeros(1))"
for k in $(seq 1 $N); do
  NM=pilot_A_${TAG}_$k
  ./run_capped.sh $NM k3admm.py admm $TAG 1100
  v=$(tail -n 1 $R/admm_log.jsonl | python3 -c "import json,sys;j=json.load(sys.stdin);print(j.get('lmin_cert_float',-1), j.get('mu_obj'), j.get('it'))")
  echo "$(date -Is) chunk $k lmin_cert_float/mu_obj/it= $v $(grep rssKB results/logs/$NM.res | tail -1)" >> $R/pilot.log
done
echo "$(date -Is) DONE" >> $R/pilot.log
