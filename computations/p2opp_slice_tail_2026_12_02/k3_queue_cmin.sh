#!/bin/bash
# after P3 queue: centre twist, S0=0, c = 0.70 (warm from c80)
while pgrep -f k3_queue_P3.sh >/dev/null; do sleep 30; done
T=c70; mkdir -p results/k3/$T; for f in X.npz Vm.npz Gm.npz; do ln -sf ../c9178/$f results/k3/$T/$f; done
/workspace/ym_tmgap_2026-11-15/venv2/bin/python3 -c "
import numpy as np; L=np.load('results/k3/c9178/lin.npz'); np.savez('results/k3/$T/lin.npz', cones=L['cones'], c=0.70, n=L['n'], obj=np.zeros(1), trace=np.zeros(1))"
[ -f results/k3/$T/admm_ckpt.npz ] || cp results/k3/c80/admm_ckpt.npz results/k3/$T/admm_ckpt.npz
./k3_chain.sh $T 3 > results/k3/$T/chain.out 2>&1
