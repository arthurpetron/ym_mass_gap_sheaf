"""A160 (cellchain/run_cell.py): serial driver of the ported A136-A155 chain for one cell (env CELLCFG).  U(1)-false.
Every stage runs through ../run18.sh (1 GiB AS, 1 thread, nice 19, python -P), log names <cell>_<stage>; success = 'exit=0' on the last line of logs/<name>.res
(run18.sh itself always exits 0); ok markers in <scratch_root>/run/ok_<stage> (resume = rerun this driver; finished stages are skipped, a live run is never restarted
because the driver refuses to start while its lock file names a live pid).  Before every stage: free disk >= FREE_MIN (default 12e9 B) else STOP.
Waits for <acc_dir>/acc.done first.  Order = the original C1 order (A136 ... A155), the A155 refold last (it does not feed fcert).
Usage: CELLCFG=cellchain/cells/C1plus.json python3 cellchain/run_cell.py [--list] [--until STAGE] [--refold]"""
import os, sys, json, time, subprocess, shutil
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import cellcfg as K
A18 = K.A18; RUN = K.sd('run'); LOGF = os.path.join(RUN, 'driver.log'); FREE_MIN = float(os.environ.get('FREE_MIN', '12e9'))
def js(v): return ','.join(repr(x) for x in v)
def stages():
    S = [('c136_norms', 'c136_readout.py', ['norms']), ('c138_split', 'c138_psi_cert.py', ['split'])]
    S += [('c138_L1', 'c138_psi_cert.py', ['layer', '0', '1', js([i / 11 for i in range(12)])]), ('c138_L2', 'c138_psi_cert.py', ['layer', '1', '2', js([1 + i / 8 for i in range(9)])])]
    S += [(f'c138_L{n}', 'c138_psi_cert.py', ['layer', str(a), str(b), f'{a},{b}']) for n, (a, b) in ((3, (2, 4)), (4, (4, 6)), (5, (6, 8)))]
    S += [('c138_final', 'c138_psi_cert.py', ['final']), ('c138_sum', 'c138_psi_cert.py', ['summary'])]
    S += [('c139_omega', 'c139_psi_unif.py', ['omega']), ('c139_dsup', 'c139_psi_unif.py', ['dsup'])]
    S += [(f'c139_L{n}', 'c139_psi_unif.py', ['layer', str(a), str(b), js([a + 2 / 3, a + 4 / 3])]) for n, (a, b) in ((3, (2, 4)), (4, (4, 6)), (5, (6, 8)))]
    S += [('c139_final', 'c139_psi_unif.py', ['final']), ('c139_sum', 'c139_psi_unif.py', ['summary'])]
    S += [('c140_dsup', 'c140_psi_term.py', ['dsup'])]
    S += [(f'c140_g{a}{b}', 'c140_psi_term.py', ['layer', str(a), str(b), js([a + i * (b - a) / (2 * (b - a)) for i in range(2 * (b - a) + 1)])]) for a, b in ((0, 1), (1, 2), (2, 4), (4, 6), (6, 8))]
    S += [('c140_d4', 'c140_psi_term.py', ['dsup4'])]
    S += [(f'c140_a{a}{b}', 'c140_psi_term.py', ['layer4', str(a), str(b), js([a, (a + b) / 2, b] if b - a == 1 else [a, a + 1, b])]) for a, b in ((0, 1), (1, 2), (2, 4), (4, 6), (6, 8))]
    S += [(f'c140_b{a}{b}', 'c140_psi_term.py', ['layer4', str(a), str(b), js([a + 0.5, a + 1.5])]) for a, b in ((2, 4), (4, 6), (6, 8))]
    S += [('c140_final', 'c140_psi_term.py', ['final']), ('c140_sum', 'c140_psi_term.py', ['summary'])]
    S += [('c141_cen', 'c141_dprime.py', ['point', 'cen', repr(K.TS[0]), repr(K.TS[1])]), ('c141_weyl', 'c141_dprime.py', ['weyl', 'cen'])]
    S += [('c142_neg', 'c142_audit.py', ['neg']), ('c142_pvI', 'c142_audit.py', ['pvI']), ('c142_sub8', 'c142_audit.py', ['sub', '8', js(range(64))])]
    S += [('c143_sum8', 'c143_tasks.py', ['sum8']), ('c144_run', 'c144_arb_corners.py', ['run']), ('c144_sum', 'c144_arb_corners.py', ['summary'])]
    S += [('c146_run', 'c146_arb_inputs.py', ['run']), ('c146_comb', 'c146_arb_inputs.py', ['combine', 'final'])]
    S += [('c148_run', 'c148_l1_tighten.py', ['run', '0', '1']), ('c148_comb', 'c148_l1_tighten.py', ['combine'])]
    S += [('c150_orth', 'c150_rest_cert.py', ['orth'])] + [(f'c150_basis_{a}_{b}', 'c150_rest_cert.py', ['basis', str(a), str(b)]) for a, b in ((0, 1), (1, 2), (2, 4), (4, 6), (6, 8))]
    S += [('c150_comb', 'c150_rest_cert.py', ['combine']), ('c151_run', 'c151_lmi_poly.py', ['run']), ('c151_comb', 'c151_lmi_poly.py', ['combine'])]
    S += [('c152_pvI', 'c152_smooth.py', ['pvI']), ('c152_norms', 'c152_smooth.py', ['norms']), ('c152_run', 'c152_smooth.py', ['run']), ('c152_comb', 'c152_smooth.py', ['combine'])]
    S += [('c153_smith', 'c153_acc_cert.py', ['smith']), ('c153_prep', 'c153_acc_cert.py', ['prep']), ('c153_run', 'c153_acc_cert.py', ['run']), ('c153_comb', 'c153_acc_cert.py', ['combine'])]
    S += [('c154_modefro', 'c154_modefro.py', ['run']), ('c154_cmp', 'c154_modefro.py', ['compare']), ('c154_recomb', 'c154_recomb.py', []), ('c154_gamma', 'c154_gamma.py', [])]
    S += [('c155f_alpha', 'c155_fcert.py', ['alpha']), ('c155f_nu', 'c155_fcert.py', ['nu'])] + [(f'c155f_m{L}', 'c155_fcert.py', ['mats', str(L)]) for L in range(5)]
    S += [('c155f_bound', 'c155_fcert.py', ['bound']), ('c155f_comb', 'c155_fcert.py', ['combine'])]
    return S
def free(): return shutil.disk_usage('/').free
def log(*a):
    s = time.strftime('%T') + ' ' + ' '.join(str(x) for x in a); print(s, flush=True); open(LOGF, 'a').write(s + '\n')
def run(name, script, args):
    ok = os.path.join(RUN, 'ok_' + name)
    if os.path.exists(ok): return True
    if free() < FREE_MIN: log('STOP free', free(), '<', FREE_MIN, 'before', name); return False
    if name == 'c146_comb' and not os.path.isdir(os.path.join(K.sd('a146'), 'mix')):   # C1: a146/mix was copied by hand from a144/mix (as c146_budget does)
        shutil.copytree(os.path.join(K.sd('a144'), 'mix'), os.path.join(K.sd('a146'), 'mix')); log('copied a144/mix -> a146/mix')
    ln = f'{K.NAME}_{name}'; t = time.time(); log('start', name, script, ' '.join(args)[:160], 'free', free())
    subprocess.run([os.path.join(A18, 'run18.sh'), ln, os.path.join('cellchain', script)] + args, cwd=A18, env=dict(os.environ, CELLCFG=K.CFGP))
    last = open(os.path.join(A18, 'logs', ln + '.res')).read().strip().splitlines()[-1]
    if not last.startswith('exit=0 '): log('FAILED', name, last); return False
    open(ok, 'w').write(last + '\n'); log('ok', name, round(time.time() - t), 's', last.split(' ', 2)[2][:120], 'free', free()); return True
def main():
    a = sys.argv[1:]; S = stages()
    if '--list' in a:
        for s in S: print(s[0], s[1], ' '.join(s[2])[:120])
        return 0
    lk = os.path.join(RUN, 'driver.pid')
    if os.path.exists(lk):
        try: os.kill(int(open(lk).read()), 0); log('another driver is live; not starting'); return 1
        except (OSError, ValueError): pass
    open(lk, 'w').write(str(os.getpid()))
    while not os.path.exists(os.path.join(K.AD, 'acc.done')): time.sleep(60)
    until = a[a.index('--until') + 1] if '--until' in a else None
    for name, script, args in S:
        if not run(name, script, args): return 2
        if name == until: log('until reached', until); return 0
    if '--refold' in a:
        npass = int(os.environ.get('NPASS155', '2'))
        for P in range(npass):
            if not run(f'c155_refold_p{P}', 'c155_refold.py', ['run', str(P)]): return 3
            acc = os.path.join(K.sd('a155'), f'p{P}', 'acc.bin')
            if os.path.exists(os.path.join(K.sd('a155'), f'compare_p{P}.json')) and os.path.exists(acc): os.remove(acc)
    log('driver done'); return 0
if __name__ == '__main__': sys.exit(main())
