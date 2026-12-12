#!/bin/bash
# A59 (strictly serial): fixed-rho (ADAPT=0) full-rank ADMM: widen p1/p2 at psi = pi/2, full 5-node psi sweep at p1 (warm chained), psi-fiber cert at p1,
# then p2 psi = 0 (= p9 at psi = pi/2 under G4), p4 apex psi = pi/2, rest of the p2 sweep + p2 fiber.  Scratch /tmp/ym35/a59 (NOT committed).
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a59; mkdir -p $S
while pgrep -f "a5[0-8]_|build25|texb22|pb49|pc49" > /dev/null; do sleep 3; done
export CHK=4 ADAPT=0 K0=600
RHO=${RHO:-3e-4}; IT=${IT:-36}; B=${B:-230}
P=(0 0.39269908169872414 0.7853981633974483 1.1780972450961724 1.5707963267948966)
run() { # tag point psi_idx warm
  DATA25=/tmp/ym35/a55/k$2 BTAG=a55$2 PSI=${P[$3]} ./run18.sh admm59_$1 a59_admm.py run $S/$1 $4 $RHO $IT $B 1.6; tail -1 logs/admm59_$1.res; grep BEST logs/admm59_$1.out
  DATA25=/tmp/ym35/a55/k$2 BTAG=a55$2 PSI=${P[$3]} ./run18.sh rchk59_$1 a59_recheck.py $S/$1/L.bin $S/$1/recheck.json; tail -1 logs/rchk59_$1.res; echo; }
run p1_4 p1 4 /tmp/ym35/a58/p1/L.bin
run p1_3 p1 3 $S/p1_4/L.bin
run p1_2 p1 2 $S/p1_3/L.bin
run p1_1 p1 1 $S/p1_2/L.bin
run p1_0 p1 0 $S/p1_1/L.bin
DATA25=/tmp/ym35/a55/kp1 BTAG=a55p1 ./run18.sh fiber59_p1 a59_fiber.py $S/fib_p1 8 $S/p1_0/L.bin $S/p1_1/L.bin $S/p1_2/L.bin $S/p1_3/L.bin $S/p1_4/L.bin; tail -1 logs/fiber59_p1.res; grep FIBER logs/fiber59_p1.out
run p2_4 p2 4 /tmp/ym35/a58/p2/L.bin
run p2_0 p2 0 $S/p2_4/L.bin
run p4_4 p4 4 $S/p2_4/L.bin
echo CHAIN59A_DONE $(date +%T)
run p2_3 p2 3 $S/p2_4/L.bin
run p2_2 p2 2 $S/p2_3/L.bin
run p2_1 p2 1 $S/p2_2/L.bin
DATA25=/tmp/ym35/a55/kp2 BTAG=a55p2 ./run18.sh fiber59_p2 a59_fiber.py $S/fib_p2 8 $S/p2_0/L.bin $S/p2_1/L.bin $S/p2_2/L.bin $S/p2_3/L.bin $S/p2_4/L.bin; tail -1 logs/fiber59_p2.res; grep FIBER logs/fiber59_p2.out
echo CHAIN59_DONE $(date +%T)
