#!/bin/bash
# one heavy job at a time: for each slice-link choice S0, G (Kern) -> share Vm/Gm/lin (S0-independent) -> warm start from c9178 -> chain
for S0 in "$@"; do
  T=s${S0}c9178; mkdir -p results/k3/$T
  [ -f results/k3/$T/X.npz ] || ./run_capped.sh k3_G_$T k3.py G 0 0 $S0 $T
  for f in Vm.npz Gm.npz lin.npz; do ln -sf ../c9178/$f results/k3/$T/$f; done
  [ -f results/k3/$T/admm_ckpt.npz ] || cp results/k3/c9178/admm_ckpt.npz results/k3/$T/admm_ckpt.npz
  ./k3_chain.sh $T 5 > results/k3/$T/chain.out 2>&1
done
