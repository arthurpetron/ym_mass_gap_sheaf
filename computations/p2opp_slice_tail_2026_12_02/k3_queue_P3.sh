#!/bin/bash
# after the S0 queue: (i) centre twist at c=0.80 (warm from c9178); (ii) neighbouring twist (a,b)=(0.02,0) at c=0.80 (warm from c80)
while pgrep -f k3_queue_S0.sh >/dev/null; do sleep 30; done
[ -f results/k3/c80/admm_ckpt.npz ] || cp results/k3/c9178/admm_ckpt.npz results/k3/c80/admm_ckpt.npz
./k3_chain.sh c80 5 > results/k3/c80/chain.out 2>&1
T=t0.02_0c80; mkdir -p results/k3/$T
[ -f results/k3/$T/X.npz ] || ./run_capped.sh k3_G_$T k3.py G 0.02 0 0 $T
for f in Vm.npz Gm.npz; do ln -sf ../c9178/$f results/k3/$T/$f; done; cp results/k3/c80/lin.npz results/k3/$T/lin.npz
[ -f results/k3/$T/admm_ckpt.npz ] || cp results/k3/c80/admm_ckpt.npz results/k3/$T/admm_ckpt.npz
./k3_chain.sh $T 5 > results/k3/$T/chain.out 2>&1
