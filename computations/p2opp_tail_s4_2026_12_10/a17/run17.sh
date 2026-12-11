#!/bin/bash
# A17 reproduction (box rules: 1 GiB AS, 1 thread, nice 19, python3 -P, venv2 for python-flint). Run from this directory.
set -e
ulimit -v 1048576; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
PY="nice -n 19 /workspace/ym_tmgap_2026-11-15/venv2/bin/python -P"
$PY explore_p.py 8192                                   # spin cut k_3 reference constants (float)
$PY opt_p.py 2048 eps,end2,v,L1 opt_p_single.json       # single-target cubic designs (float)
for k in eps L1 v; do $PY mk_consts.py opt_p_single.json $k c34_$k.json; done
for k in eps L1; do $PY ../a10/block_comb_mixed.py c34_$k.json 3 3 bcm34_$k.json; done
$PY opt_E.py 2048 250 opt_E.json                        # E-optimal cubic (float design) -> p_A17.json (rounded by hand)
$PY allp_check.py 2048; $PY ../a10/block_comb_mixed.py c33_allp.json 3 3 bcm33_allp.json   # all-cubic model (fails)
# rigorous constants for p_A17 (arb)
$PY rig_p.py p_A17.json 40000 131072 rig_p_A17.json vplus:3:0.027:plus vminus:3:0.0255:minus end2plus:2.25:0.0191:plus end2minus:2.25:0.0193:minus L1:3:0.058:abs g2star:3:0.0063:sq
$PY ../a10/block_comb_mixed.py c34_rig_A17.json 3 4 bcm34_rig_A17.json      # rigorous E_{p,4}
$PY cover_A17.py 0.772384 cover_A17.json                                     # Lemma C16 counts
for T in 0.6 0.4; do $PY cover_A17.py $T cover_A17_hypTAIL$T.json; done      # hypothetical tails
