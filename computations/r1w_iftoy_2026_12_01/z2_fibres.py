# Which fibres are slow? Static fibre gaps of the 2+1D Z2 toy (L=4, b=2) by coarse configuration (NUMERIC).
import numpy as np, importlib.util, sys
spec = importlib.util.spec_from_file_location("z", "z2_toy.py")
src = open("z2_toy.py").read().split("L = 4; S = build(L)")[0]   # reuse functions only
ns = {}; exec(src, ns)
build, top, coarse_label = ns['build'], ns['top'], ns['coarse_label']
S = build(4); lab_c, nbc = coarse_label(S)
labW = lab_c | (((S['idx'] >> S['NP']) & 3) << nbc)
for beta in [0.7613, 1.2]:
    print(f"beta={beta}")
    for y in range(1 << nbc):
        if bin(y).count('1') % 2: continue
        row = []
        for wb in range(4):
            r = labW == (y | (wb << nbc))
            fv, _ = top(S, beta, 2, restrict=r)
            row.append(-np.log(fv[1]/fv[0]))
        print(f"  coarse plaquettes {format(y, '04b')} (#frustrated blocks={bin(y).count('1')}): fibre gaps over windings " + " ".join(f"{x:.4f}" for x in row), flush=True)
