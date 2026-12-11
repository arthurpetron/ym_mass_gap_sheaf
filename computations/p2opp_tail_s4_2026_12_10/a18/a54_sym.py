"""A54: numeric checks of the symmetry collapse of the t1 = pi edge onto [0, pi] x {0} (Theorems M, S, J), the t1 -> -t1 non-symmetry test,
and interior / psi reconnaissance of T_ex and G'_smooth (Gfull of smooth43, pinned link at q(psi) = sin psi + j cos psi).  rigorous* (float) / numeric.
Inputs: texb dirs /tmp/ym35/a54/p* (texb22.py), /tmp/ym35/grid16/t13, node L files (prep43/prep44).  -> a54_sym.json.  Scratch: none written."""
import numpy as np, sys, os, json, time, resource, gc
HERE = os.path.dirname(os.path.abspath(__file__)); t00 = time.time(); sys.argv = [sys.argv[0]] + ['999']
exec(open(os.path.join(HERE, 'smooth43.py')).read().split('out = dict(')[0])
from common25 import npl
S = '/tmp/ym35'; P43 = json.load(open(os.path.join(HERE, 'prep43.json'))); P44 = json.load(open(os.path.join(HERE, 'prep44.json')))
def setpsi(p):
    global ph; ph = phis_q(np.array([np.sin(p), 0, np.cos(p), 0]))[0]
def Tprobe(Dd):
    T = rdr(Dd); tmin = 1e9; ev = []
    for b in range(nb):
        e = np.linalg.eigvalsh(T(b)); tmin = min(tmin, float(e[0])); ev.append(e)
    e0 = ev[b00]; l0 = float(e0[-1]); l1 = max([float(e0[-2])] + [float(np.abs(ev[b]).max()) for b in range(nb) if b != b00])
    return dict(lam0=l0, max_nonperron=l1, gap=l0 - l1, rho=l1 / l0, Tmin=tmin), np.sort(np.concatenate(ev))
def lmin(G): return float(np.linalg.eigvalsh(G)[0])
def LL(path): return np.fromfile(path).reshape(n, n)
out = dict(npl=int(npl), points={})
def save(): json.dump(out, open(os.path.join(HERE, 'a54_sym.json'), 'w'), indent=1)
Dg = np.ones(n); Dg[npl:] = -1.0    # g1 in the K-real basis (Q_+ first): diag(1, -1)
# --- 1. t1 = pi edge collapse: G'(3pi/16, pi) vs g1 G'(13pi/16, 0) g1^-1, same psi
L13 = LL(P44['nodes16']['13']['L']) if '13' in P44['nodes16'] else LL(P43['nodes16']['13']['L'])
for psi in (np.pi / 2, 0.0):
    setpsi(psi); Ga, l0a, _, _ = Gfull(S + '/a54/p6'); Gb, l0b, _, _ = Gfull(S + '/grid16/t13'); Gm = Dg[:, None] * Gb * Dg[None, :]
    ea = np.linalg.eigvalsh(Ga); eb = np.linalg.eigvalsh(Gb)
    o = dict(psi=psi, lam0_p6=l0a, lam0_t13=l0b, max_abs_G_minus_g1Gg1=float(np.abs(Ga - Gm).max()), op_G=float(np.abs(eb).max()), spec_diff_max=float(np.abs(ea - eb).max()),
             lmin_G_p6=float(ea[0]), lmin_G_t13=float(eb[0]))
    o['lmin_p6_plus_g1Lg1'] = lmin(Ga + Dg[:, None] * L13 * Dg[None, :]); o['lmin_t13_plus_L13'] = lmin(Gb + L13)
    out['points'][f'collapse_psi{psi:.4f}'] = o; print('COL', json.dumps(o), flush=True); del Ga, Gb, Gm; gc.collect(); res('col'); save()
# --- 2. T-level probes and t1 -> -t1 test
specs = {}
for p in ('p1', 'p2', 'p9', 'p4', 'p6'):
    pr, sp_ = Tprobe(S + '/a54/' + p); specs[p] = sp_; out['points']['T_' + p] = pr; print('T', p, json.dumps(pr), flush=True)
out['T_spec_diff_p2_vs_p9'] = float(np.abs(specs['p2'] - specs['p9']).max()); print('T p2 vs p9', out['T_spec_diff_p2_vs_p9'], flush=True); del specs; save()
# --- 3. psi scan at p2 = (pi/2, pi/4) with the edge node L at t0 = pi/2 (j = 8), and p9 spectrum comparison at psi = pi/2
L8 = LL(P43['nodes8']['4']['L']); setpsi(np.pi / 2); Gref, *_ = Gfull(S + '/a54/p2'); e2 = np.linalg.eigvalsh(Gref)
G9, *_ = Gfull(S + '/a54/p9'); e9 = np.linalg.eigvalsh(G9); out['Gspec_diff_p2_vs_p9_psi_pi2'] = float(np.abs(e2 - e9).max()); out['lmin_G_p9'] = float(e9[0]); del G9; gc.collect(); save()
scan = []
for psi in (0.0, np.pi / 8, np.pi / 4, 3 * np.pi / 8, np.pi / 2, 7 * np.pi / 8, -np.pi / 8):
    setpsi(psi); G, *_ = Gfull(S + '/a54/p2'); e = np.linalg.eigvalsh(G); dG = np.linalg.eigvalsh(G - Gref)
    o = dict(psi=psi, lmin_G=float(e[0]), lmin_G_plus_L8=lmin(G + L8), op_G_minus_Gpi2=float(max(-dG[0], dG[-1])), spec=e[:3].tolist())
    scan.append((psi, e)); out['points'][f'p2_psi{psi:.4f}'] = o; print('PSI', json.dumps(o), flush=True); del G; gc.collect(); res('psi'); save()
E = {round(p, 4): e for p, e in scan}
out['psi_sym_p2'] = {'pi/8 vs 7pi/8 (psi->pi-psi)': float(np.abs(E[round(np.pi/8,4)] - E[round(7*np.pi/8,4)]).max()),
                     'pi/8 vs -pi/8 (psi->-psi)': float(np.abs(E[round(np.pi/8,4)] - E[round(-np.pi/8,4)]).max()),
                     'pi/8 vs 3pi/8 (psi->pi/2-psi)': float(np.abs(E[round(np.pi/8,4)] - E[round(3*np.pi/8,4)]).max()),
                     '0 vs pi/2': float(np.abs(E[0.0] - E[round(np.pi/2,4)]).max())}
print('PSISYM', json.dumps(out['psi_sym_p2']), flush=True); save()
# --- 4. p1 = (pi/4, pi/4), p4 = (pi/2, pi/2) at psi = pi/2 with nearest edge node L
for p, k in (('p1', '2'), ('p4', '4')):
    setpsi(np.pi / 2); G, *_ = Gfull(S + '/a54/' + p); o = dict(lmin_G=lmin(G), lmin_G_plus_Lnode=lmin(G + LL(P43['nodes8'][k]['L'])), node_t0=int(k) * np.pi / 8)
    out['points']['G_' + p] = o; print('GP', p, json.dumps(o), flush=True); del G; gc.collect(); save()
r_ = resource.getrusage(resource.RUSAGE_SELF); out.update(cpu_s=r_.ru_utime, maxrss_MiB=r_.ru_maxrss / 1024, wall_s=time.time() - t00); save(); print('DONE', flush=True); res('end')
