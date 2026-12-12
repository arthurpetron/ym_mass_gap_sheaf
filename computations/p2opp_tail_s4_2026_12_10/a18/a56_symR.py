"""A56: explicit T_ex block-space symmetry operators (numeric check to machine precision on the A54 texb22 builds).
Single-link basis (s, a, b), d = 14 (spin s/2 Wigner coefficient of D^s_{ab}), charges qL = 2a - s, qR = 2b - s; twist phase exp(i t0 qL + i t1 qR) on tw(3,0).
Candidate operators = tensor powers (all 4 links) of a signed single-link permutation w (optionally composed with complex conjugation K):
  R  : (s,a,b) -> (s, a, s-b)      uniform RIGHT multiplication by the Weyl element  => qR -> -qR  => (t0,t1) -> (t0,-t1)      [linear]
  L  : (s,a,b) -> (s, s-a, b)      uniform LEFT multiplication                       => qL -> -qL  => (t0,t1) -> (-t0,t1)      [linear]
  X  : (s,a,b) -> (s, b, a)        transpose (inversion o conjugation)               => qL <-> qR  => (t0,t1) -> (t1,t0)       [antilinear]
  I  : (s,a,b) -> (s, s-b, s-a)    inversion g -> g^-1                               => (qL,qR) -> (-qR,-qL) => (t0,t1) -> (-t1,-t0) [linear]
signs e(s,a,b) = (-1)^(al s + be a + ga b), al,be,ga in {0,1}.  Check: max_blocks |T_tgt[k'] - W T_src[k] W^T| (or W conj(T_src) W^T).
Pairs on disk: p2 = (pi/2, pi/4), p9 = (pi/2, -pi/4), p1 = (pi/4, pi/4), p10 = (pi/4, -pi/4).  -> a56_sym.json.  numeric (float)."""
import numpy as np, sys, os, json, time, resource, itertools
sys.path.insert(0, '/workspace/backchain_wt/computations/p2opp_birkhoff_sharp_2026_12_01')
import blocks as BL
HERE = os.path.dirname(os.path.abspath(__file__)); t00 = time.time(); S = '/tmp/ym35/a54'; d = 14
idx = [tuple(int(x) for x in t) for t in BL.idx]; pos = {t: i for i, t in enumerate(idx)}; keys = list(BL.keys); kpos = {tuple(k): i for i, k in enumerate(keys)}
def rdr(Dd):
    off = np.load(os.path.join(Dd, 'texb_SP4_off.npy')); tot = int(off[-1]); f = open(os.path.join(Dd, 'texb_SP4.bin'), 'rb')
    def g(b):
        m = len(BL.BLK[keys[b]]); f.seek((tot + int(off[b])) * 16); A = np.frombuffer(f.read(m * m * 16), np.complex128).reshape(m, m).copy(); return 0.5 * (A + A.conj().T)
    return g
MAPS = dict(R=lambda s, a, b: (s, a, s - b), L=lambda s, a, b: (s, s - a, b), X=lambda s, a, b: (s, b, a), I=lambda s, a, b: (s, s - b, s - a))
def link(name, al, be, ga):
    p = np.array([pos[MAPS[name](*t)] for t in idx]); e = np.array([(-1.0) ** (al * s + be * a + ga * b) for (s, a, b) in idx]); return p, e
def full_map(p, e, I):
    A4 = np.array(np.unravel_index(I, (d,) * 4))
    if isinstance(p, list):
        J = np.ravel_multi_index(np.array([p[l][A4[l]] for l in range(4)]), (d,) * 4); return J, np.prod(np.array([e[l][A4[l]] for l in range(4)]), axis=0)
    J = np.ravel_multi_index(p[A4], (d,) * 4); return J, np.prod(e[A4], axis=0)
def check(src, tgt, name, conj, sg, nblk=None, stop=1e-6):
    Ts, Tt = rdr(os.path.join(S, src)), rdr(os.path.join(S, tgt)); p, e = (link(name, *sg) if isinstance(name, str) else (lambda pe: ([x[0] for x in pe], [x[1] for x in pe]))([link(nm, *g) for nm, g in zip(name, sg)])); worst = 0.0; nb = 0; ref = 0.0
    for b, k in enumerate(keys):
        if nblk and nb >= nblk: break
        I = BL.BLK[k]; J, sgn = full_map(p, e, I); kp = None
        Jset = set(J.tolist())
        # target block containing J
        for b2, k2 in enumerate(keys):
            I2 = BL.BLK[k2]
            if len(I2) == len(I) and J[0] in set(I2[:1].tolist()) | set(I2.tolist()): kp = b2; break
        if kp is None: return dict(ok=False, why='no target block', blk=b)
        I2 = BL.BLK[keys[kp]]; where = {v: i for i, v in enumerate(I2.tolist())}
        if not all(j in where for j in J.tolist()): return dict(ok=False, why='block not closed', blk=b)
        perm = np.array([where[j] for j in J.tolist()])
        A = Ts(b); A = A.conj() if conj else A; B = Tt(kp)[np.ix_(perm, perm)]
        r = float(np.abs(B - sgn[:, None] * A * sgn[None, :]).max()); worst = max(worst, r); ref = max(ref, float(np.abs(A).max())); nb += 1
        if worst > stop: return dict(ok=False, resid=worst, blocks=nb)
    return dict(ok=True, resid=worst, blocks=nb, max_entry=ref)
out = json.load(open(os.path.join(HERE, 'a56_sym.json'))) if os.path.exists(os.path.join(HERE, 'a56_sym.json')) else dict(tests=[])
out['tests'] = [t for t in out['tests'] if t['map'] != 'R']; out['R_search'] = []
SG = list(itertools.product((0, 1), repeat=3)); order = sorted(range(len(keys)), key=lambda b: -len(BL.BLK[keys[b]]))
for lm in itertools.product('RL', repeat=4):
    for sg4 in itertools.product(range(8), repeat=1):
        pass
import random
best = None; ntry = 0
for lm in itertools.product('RL', repeat=4):
    for sg in SG:
        sgs = [sg] * 4; ntry += 1
        c = check('p2', 'p9', list(lm), False, sgs, nblk=145, stop=1e-8)
        if c.get('ok'): best = (lm, sg); break
        if best is None and (out['R_search'] == [] or c.get('resid', 9) < out['R_search'][-1].get('resid', 9)): out['R_search'].append(dict(links=''.join(lm), signs=sg, **c))
    if best: break
rec = dict(src='p2', tgt='p9', map='per-link R/L', antilinear=False, tries=ntry)
if best:
    rec.update(links=''.join(best[0]), signs=best[1], full=check('p2', 'p9', list(best[0]), False, [best[1]] * 4, stop=1e9), full_p1_p10=check('p1', 'p10', list(best[0]), False, [best[1]] * 4, stop=1e9))
out['tests'].append(rec); print(json.dumps(rec), flush=True); print('closest', json.dumps(out['R_search'][-3:]), flush=True)
json.dump(out, open(os.path.join(HERE, 'a56_sym.json'), 'w'), indent=1); print('DONE', flush=True)
