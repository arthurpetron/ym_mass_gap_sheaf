#!/bin/bash
# A62c (strictly serial; replaces the tail of chain62b after psi=pi/4 stayed open): recheck p2 psi=pi/4, then p.l. fiber at p2 on the certified nodes 3pi/8, pi/2.
cd /workspace/push_wt/computations/p2opp_tail_s4_2026_12_10/a18; S=/tmp/ym35/a62
while pgrep -f "a60_admm|a59_recheck" > /dev/null; do sleep 2; done
grep BEST logs/admm62_p2_2.out
DATA25=/tmp/ym35/a55/kp2 BTAG=a55p2 PSI=0.7853981633974483 ./run18.sh rchk62_p2_2 a59_recheck.py $S/p2_2/L.bin $S/p2_2/recheck.json; tail -1 logs/rchk62_p2_2.res
DATA25=/tmp/ym35/a55/kp2 BTAG=a55p2 ./run18.sh fiber62_p2 a60_fiber.py $S/fib_p2 8 0.375:$S/p2_3/L.bin 0.5:/tmp/ym35/a58/p2/L.bin; tail -1 logs/fiber62_p2.res; grep FIBER logs/fiber62_p2.out
echo CHAIN62C_DONE $(date +%T)
