#!/bin/bash
# k3_mk.sh TAG S0 C WARMTAG : set up a tag sharing Vm/Gm, X from the S0 tag, lin with c=C, warm start from WARMTAG; then chain (<=3 runs)
T=$1; S0=$2; C=$3; W=$4; mkdir -p results/k3/$T
case $S0 in 0) XS=c9178;; *) XS=s${S0}c9178;; esac
ln -sf ../$XS/X.npz results/k3/$T/X.npz; for f in Vm.npz Gm.npz; do ln -sf ../c9178/$f results/k3/$T/$f; done
/workspace/ym_tmgap_2026-11-15/venv2/bin/python3 -c "
import numpy as np; L=np.load('results/k3/c9178/lin.npz'); np.savez('results/k3/$T/lin.npz', cones=L['cones'], c=$C, n=L['n'], obj=np.zeros(1), trace=np.zeros(1))"
[ -f results/k3/$T/admm_ckpt.npz ] || cp results/k3/$W/admm_ckpt.npz results/k3/$T/admm_ckpt.npz
./k3_chain.sh $T 3 > results/k3/$T/chain.out 2>&1
