"""job (2) driver: static (steady-twist) gaps.  usage: base_gaps.py P3corner|P3U|P2adj   -> results/base_<name>.json"""
import sys, os, json; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from base_models import *
name = sys.argv[1]; out = {'pattern': name, 'label': 'NUMERIC', 'tag': 'U(1)-true', 'w': 0.779, 'rows': []}
def run(M, S, args, **kw):
    t = time.time(); M.set(*args); lam, lab, _ = M.spectrum(**kw); g = float(np.log(lam[0] / lam[1]))
    row = dict(S=S, args=[float(a) for a in args], lam=lam.tolist(), gap=g, labels=None if lab is None else lab.tolist(), sec=time.time() - t)
    out['rows'].append(row); print(f'{name} S={S} args={tuple(round(a, 4) for a in args)}: gap {g:.5f} lam {np.round(lam, 6)}'
                                   + (f' rowCas {np.round(lab, 4)}' if lab is not None else '') + f' ({row["sec"]:.1f}s)', flush=True)
    json.dump(out, open(f'results/base_{name}' + ('' if len(sys.argv) < 3 or sys.argv[2] == '2' else '_S' + sys.argv[2]) + '.json', 'w'), indent=1); return g
if name == 'P3corner':
    for S, al in [(4, np.linspace(0, 2 * np.pi, 33)), (6, np.linspace(0, 2 * np.pi, 9)), (8, [0, np.pi, 2 * np.pi])]:
        M = P3corner(S)
        for a in al: run(M, S, (a,), k=3)
        res(f'S{S}')
if name == 'P3U':
    M = P3U(4); A = np.linspace(0, 2 * np.pi, 9); G = np.linspace(0, np.pi, 5)
    for a in A:
        for b in A:
            for g in (G if 0 < b < 2 * np.pi else [0.0]): run(M, 4, (a, b, g), k=3)
        res(f'alpha={a:.3f}')
    rows = sorted([r for r in out['rows'] if r['S'] == 4], key=lambda r: r['gap'])[:4]
    M6 = P3U(6)
    for r in rows: run(M6, 6, tuple(r['args']), k=3)
    for args in [(0, 0, 0), (2 * np.pi, 2 * np.pi, 0), (np.pi, np.pi, np.pi / 2)]: run(M6, 6, args, k=3)
    res('S6')
if name == 'P2adj':
    S = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    M = P2adj(S); al = np.linspace(0, 2 * np.pi, 17) if S == 2 else [float(eval(x)) for x in sys.argv[3:]]
    for a in al: run(M, S, (a,), k=3, penalty=10.0, plinks=[0, 1, 2, 3], tol=1e-8); res(f'alpha={a:.3f}')
res('end')
