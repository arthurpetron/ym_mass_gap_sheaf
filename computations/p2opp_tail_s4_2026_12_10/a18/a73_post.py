"""A73 post: corner fibers (R=16), updated cube Q x [0,pi/2] LB via the A70/A71 bilinear lemma (same S, chord, eta, EIG as A71), W_X convention check,
Cauchy-FFT benchmark and N=19 runtime projection.  rigorous* (float) for fibers/cube, proved for the W_X sign (algebra) + numeric check; U(1)-false."""
import json, os, glob, math, numpy as np
H = os.path.dirname(os.path.abspath(__file__)); S = '/tmp/ym35/a73'; out = dict(tag='U(1)-false')
fib = {}
for f in sorted(glob.glob(S + '/fib_*/fiber.json')):
    nm = f.split('/fib_')[1].split('/')[0]; d = json.load(open(f)); fib[nm] = dict(fiber_LB=d['fiber_LB'], ncells_pos=d['ncells_pos'], ncells=d['ncells'], chord=d['chord_pl'], nodes=[(x['psi_over_pi'], x['L']) for x in d['nodes']])
    json.dump(d, open(os.path.join(H, 'a73_fiber_' + nm + '.json'), 'w'), indent=0)
out['fibers'] = fib
a71 = json.load(open(os.path.join(H, 'a71_post.json'))); chord = a71['chord_2D']; eta2 = a71['two_eta_2D']; EIG = a71['eig_allowance']
corn = {'p1': fib.get('p1_R16', {}).get('fiber_LB', 6.844684796533243e-07), 'm': 9.991405459480856e-07, "m'": 9.991405459482774e-07,
        'dm': fib.get('dm_R16', {}).get('fiber_LB', 2.1946349294407806e-07)}
mn = min(corn.values()); out['cube_Q'] = dict(corners=corn, min_corner=mn, chord_2D=chord, two_eta_2D=eta2, EIG=EIG, certified_LB=mn - EIG - eta2 - chord, prev_LB=8.997e-08,
    S_threshold=8 * (mn - EIG - eta2) / (2 * 0.02 ** 2), S=a71['S'])
out['wigner'] = json.load(open(os.path.join(H, 'a73_wigner.json')))
fp = os.path.join(H, 'a73_cauchy2d_fast.json')
if os.path.exists(fp):
    fb = json.load(open(fp)); out['bench'] = fb; mb = {x['m']: x for x in fb['t7_microbench']}
    off = np.load('/tmp/ym35/a61/Aq2d/A2d_off.npy'); sz = np.sqrt(np.diff(off)).round()
    t7o = 78 * sum(mb[1468]['t7_old_s'] * (m / 1468) ** 3 for m in sz); t7n = 78 * sum(mb[1468]['t7_3m_s'] * (m / 1468) ** 3 for m in sz)
    loop_old = 2405.0 - 30.4; other_old = max(0.0, loop_old - t7o)
    sm = [b for b in fb['blocks']]; r_other = np.mean([(b['old_total'] - b['old_s']['t7']) / max(1e-9, b['fast_total'] - b['fast_s']['t7']) for b in sm])
    loop_new = t7n + other_old / r_other; Lstage = 2888.4 - 2405.0
    sc = 181 / 78
    out['projection'] = dict(a71_loop_s=loop_old, t7_est_old_s=t7o, t7_est_3m_s=t7n, other_old_s=other_old, other_speedup_measured=float(r_other), loop_fast_78pts_s=loop_new,
        loop_speedup=loop_old / loop_new, N19_points=181, N19_old_total_s=loop_old * sc + Lstage + 30, N19_fast_total_s=loop_new * sc + Lstage + 30,
        note='model: T7 from m^3-scaled 1468 microbench x points; non-T7 (trig sum, I/O, fft2) scaled by the measured small-block ratio; L_psi stage (6 exact coefficients) unchanged.')
json.dump(out, open(os.path.join(H, 'a73_post.json'), 'w'), indent=1)
print(json.dumps({k: out[k] for k in ('cube_Q',)}, indent=0)); print(json.dumps(out.get('projection'), indent=0)); print({k: v['fiber_LB'] for k, v in fib.items()})
