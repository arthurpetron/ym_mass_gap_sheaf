# PORTED by cellchain/port.py from ../a154_modefro.py (A160); do not edit by hand -- edit the substitutions in cellchain/build_ports.py
"""A154 (a154_modefro.py): close review gap 3 of Addendum 152 -- bitwise reproduction beyond the Perron diagnostics.  U(1)-false.
Re-executes the ORIGINAL a130 source (a130_stream_psi.py, text-patched only to (i) run in a scratch dir with COPIES of W.bin, ev.npy and a state.json reset to empty, (ii) skip the fold into acc.bin,
(iii) evaluate only the selected ranks of each chunk -- pass1 still uses the full chunk point set, as a130 did) and compares, per selected node and bit for bit, the a130 records
perron (6 diagnostics), re_lam0, mode_fro (the 9 psi-mode Frobenius norms of the parity-split G'), parity_defect_abs/rel/entry_max against /tmp/ym35/a130/nodes.jsonl.
The mode_fro are norms of the full psi-mode arrays that acc.bin folds, so equality of all 9 (bitwise) over the whole 17M-entry mode vector is a strong identity test of the whole float path
(fstage, gpsi at 9 psi, split, CW), not just of the Perron stage.  Stages: chunk CI | run | compare.  Selection SEL: middle node of each of the 14 chunks plus first and last of chunks 0, 6, 13.
Scratch /tmp/ym35/a154/s (never touches /tmp/ym35/a130 except reading nodes.jsonl/chunks.jsonl/W.bin/ev.npy/state.json klist)."""
import sys as _s, os as _o; _s.path.insert(0, _o.path.dirname(_o.path.abspath(__file__))); _s.path.insert(1, _o.path.dirname(_o.path.dirname(_o.path.abspath(__file__))))
import os, sys, json, shutil, subprocess, time
import cellcfg as K; HERE = K.A18; A130 = f'{K.AD}'; S = f'{K.sd("a154")}/s'
def chunks(): return [json.loads(l) for l in open(f'{A130}/chunks.jsonl')]
def selection():
    sel = {}
    for ci, ch in enumerate(chunks()):
        f = ch['folded']; s = {f[len(f) // 2]}
        NCH = len(chunks())
        if ci in ((0, 6, 13) if NCH == 14 else (0, NCH // 2, NCH - 1)): s |= {f[0], f[-1]}   # C1 (14 chunks): exactly (0, 6, 13) as A154; other chunk counts: first, middle, last chunk
        sel[ci] = sorted(s)
    return sel
def prep():
    os.makedirs(S, exist_ok=True)
    for f in ('W.bin', 'ev.npy'):
        if not os.path.exists(f'{S}/{f}'): shutil.copyfile(f'{A130}/{f}', f'{S}/{f}')
    st = json.load(open(f'{A130}/state.json')); st.update(done_ranks=[], staged={}, pending=None, chunks=[]); json.dump(st, open(f'{S}/state.json', 'w'))
def stage_chunk(ci):
    prep(); ch = chunks()[ci]; sel = selection()[ci]; done = {json.loads(l)['rank'] for l in open(f'{S}/nodes.jsonl')} if os.path.exists(f'{S}/nodes.jsonl') else set()
    if all(x in done for x in sel): return
    src = open(K.STREAM).read()
    reps = [("    for r in todo:\n        info = node(r)", f"    for r in [x for x in todo if x in {sel!r} and x not in {sorted(done)!r}]:\n        info = node(r)"),
            ("ft = fold(ranks, crash=CRASH) if ranks else 0.0", "ft = 0.0"),
            ("st['chunks'].append(ch); sst(st); open(f'{AD}/chunks.jsonl', 'a').write(json.dumps(ch) + '\\n')", "st['chunks'].append(ch); sst(st)")]
    for a, b in reps:
        assert src.count(a) == 1, a
        src = src.replace(a, b)
    os.environ['A130_DIR'] = S; sys.argv = ['a130_stream_psi.py', 'chunk', str(ch['r0']), str(ch['r1'])]
    g = {'__name__': '__main__', '__file__': K.STREAM}
    exec(compile(src, 'a130 (a154 patched)', 'exec'), g)
def stage_run():
    prep(); me = [sys.executable, '-P', os.path.abspath(__file__)]
    for ci in range(len(chunks())):
        if subprocess.run(me + ['chunk', str(ci)]).returncode: print('FAILED chunk', ci, flush=True); return 1
        for f in os.listdir(S):
            if f.startswith('modes_') or f in ('S.bin', 'F.bin'): os.remove(f'{S}/{f}')
        if os.path.isdir(f'{S}/A'):
            for f in os.listdir(f'{S}/A'): os.remove(f'{S}/A/{f}')
        print('chunk', ci, 'done', time.strftime('%T'), flush=True)
    return 0
def stage_compare():
    ref = {x['rank']: x for x in (json.loads(l) for l in open(f'{A130}/nodes.jsonl'))}; new = [json.loads(l) for l in open(f'{S}/nodes.jsonl')]
    keys = ['perron', 're_lam0', 'abs_im_lam0', 'mode_fro', 'parity_defect_abs', 'parity_defect_rel', 'parity_defect_entry_max']; rows = []
    for x in new:
        r = ref[x['rank']]; eq = {k: x[k] == r[k] for k in keys}; rows.append(dict(rank=x['rank'], p=x['p'], all_equal=all(eq.values()), eq=eq, mode_fro_new=x['mode_fro'], wall_s=x['wall_s']))
    out = dict(n_nodes=len(rows), all_bitwise_equal=all(r['all_equal'] for r in rows), ranks=[r['rank'] for r in rows], n_chunks_covered=len({chunks()[ci]['r0'] for ci in range(len(chunks())) for r in rows if chunks()[ci]['r0'] <= r['rank'] < chunks()[ci]['r1']}),
               n_mode_fro_floats_compared=9 * len(rows), rows=rows, generated=time.strftime('%Y-%m-%dT%H:%M:%S%z'))
    json.dump(out, open(K.out('a154_modefro.json'), 'w'), indent=1); print('COMPARE', json.dumps({k: out[k] for k in ('n_nodes', 'all_bitwise_equal', 'ranks', 'n_chunks_covered')}), flush=True)
if __name__ == '__main__':
    st = sys.argv[1]
    if st == 'chunk': stage_chunk(int(sys.argv[2]))
    elif st == 'run': sys.exit(stage_run())
    elif st == 'compare': stage_compare()
