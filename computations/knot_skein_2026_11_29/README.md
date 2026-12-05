# knot_skein_2026_11_29

Box computations for `audits/KNOT-SKEIN-2026-11-29.md`.

Stdlib + numpy only.  Run under `prlimit --as=1073741824`, `OMP_NUM_THREADS=1`,
`python3 -P`, with `PYTHONPATH` at the repo root (for `computations/wigner_6j.py`).

| Script | What | Time / RAM (this run) |
|---|---|---|
| `coeffs_and_truncation.py` | exact `coeffW` tails, `f_odd/f_even`, η slack, U(1) photon heuristic | <1 s, small |
| `kauffman_jones.py` | exact Kauffman state sums and Jones specialisations | <1 s, small |
| `transfer_cube.py` | W=1 free-bc cube transfer in the SU(2) spin-network and U(1) charge-network bases | 106 s, peak 788 MiB (U(1) N=3 dense eigh) |
| `truncation_positivity_output.txt` | truncated heat-kernel positivity and the Hermitian form `K^{1/2} M K^{1/2}` at w=0.779 | 26 s, 94 MiB |

Do not track `__pycache__/`.
