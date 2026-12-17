# PORTED by cellchain/port.py from ../a155_refold.py (A160); do not edit by hand -- edit the substitutions in cellchain/build_ports.py
"""A154 (a155_refold.py): close convention (e) of Addendum 153 -- bitwise reproduction of ALL 164 a130 nodes AND of the stored acc.bin.  U(1)-false.
Re-executes the ORIGINAL a130 source (a130_stream_psi.py) in a scratch dir /tmp/ym35/a155/pP with copies of W.bin, ev.npy and a state.json reset to empty, the same 14 chunk ranges as
/tmp/ym35/a130/chunks.jsonl (so the same pass1 point sets, node order and fold rank order), and its own fold (write-ahead journal, idempotent) into a SPARSE acc.bin of the full size.
Text patches (each asserted to occur once): (1) the fold slab loop runs over the slab subset of pass P only (disk: the full 29.7 GB accumulator does not fit next to the transients,
so the 259 slabs are covered in two passes P = 0: slabs 0..129, P = 1: 130..258; each pass re-executes all 164 nodes); (2) pass1 always uses the full chunk point set (a130 had todo = whole
chunk; this keeps the Ph @ X shapes identical when a chunk is resumed after a crash).  Nothing else is changed.  a130 stays read-only.
Checks: after every chunk, every new node record is compared field by field (perron 6 diagnostics + lam0, re_lam0, abs_im_lam0, 9 mode_fro, parity_defect_abs/rel/entry_max) with
/tmp/ym35/a130/nodes.jsonl; any difference stops the driver (exit 2) and is written to mismatch.json.  After the pass, every slab of the subset (all 219 k rows) is compared byte for byte with
/tmp/ym35/a130/acc.bin.  Resume: per node (a130 staging) and per slab (a130 journal); the driver skips chunks whose ranks are all folded.  Stages: run P | compare P | status P."""
import sys as _s, os as _o; _s.path.insert(0, _o.path.dirname(_o.path.abspath(__file__))); _s.path.insert(1, _o.path.dirname(_o.path.dirname(_o.path.abspath(__file__))))
import os, sys, json, shutil, subprocess, time, hashlib
import cellcfg as K; HERE = K.A18; A130 = f'{K.AD}'; NSL = 259; NPASS = int(os.environ.get('NPASS155', '2'))   # slab passes (C1: 2 -> 0..129, 130..258 as A155)
def SD(P): return f'{K.sd("a155")}/p{P}'
def subset(P): q = -(-NSL // NPASS); return list(range(P * q, min(NSL, (P + 1) * q)))
def chunks(): return [json.loads(l) for l in open(f'{A130}/chunks.jsonl')]
KEYS = ['perron', 're_lam0', 'abs_im_lam0', 'mode_fro', 'parity_defect_abs', 'parity_defect_rel', 'parity_defect_entry_max']
def ref(): return {x['rank']: x for x in (json.loads(l) for l in open(f'{A130}/nodes.jsonl'))}
def log(*a): print(time.strftime('%T'), *a, flush=True)
def prep(P):
    S = SD(P); os.makedirs(S, exist_ok=True)
    for f in ('W.bin', 'ev.npy'):
        if not os.path.exists(f'{S}/{f}'): shutil.copyfile(f'{A130}/{f}', f'{S}/{f}')
    if not os.path.exists(f'{S}/state.json'):
        st = json.load(open(f'{A130}/state.json')); assert st['pending'] is None
        st.update(done_ranks=[], staged={}, pending=None, chunks=[]); json.dump(st, open(f'{S}/state.json', 'w'))
        with open(f'{S}/acc.bin', 'wb') as f: f.truncate(st['acc_bytes'])     # sparse: only the subset slabs get written
def stage_chunk(P, ci):
    S = SD(P); ch = chunks()[ci]; src = open(K.STREAM).read()
    reps = [("    for s in range(pd['next_slab'], NSL):", f"    for s in [x for x in {subset(P)!r} if x >= pd['next_slab']]:"),
            ("    pts = sorted(set(CAN[r] for r in todo) | set(cj(CAN[r]) for r in todo)); tp = time.time(); pass1(pts)",
             "    pts = sorted(set(CAN[r] for r in range(r0, r1)) | set(cj(CAN[r]) for r in range(r0, r1))); tp = time.time(); pass1(pts)")]
    for a, b in reps:
        assert src.count(a) == 1, a
        src = src.replace(a, b)
    os.environ['A130_DIR'] = S; sys.argv = ['a130_stream_psi.py', 'chunk', str(ch['r0']), str(ch['r1'])]
    exec(compile(src, 'a130 (a155 patched)', 'exec'), {'__name__': '__main__', '__file__': K.STREAM})
def check_nodes(P):
    R = ref(); bad = []; n = 0
    if not os.path.exists(f'{SD(P)}/nodes.jsonl'): return 0, []
    for l in open(f'{SD(P)}/nodes.jsonl'):
        x = json.loads(l); n += 1; r = R[x['rank']]
        for k in KEYS:
            if x[k] != r[k]: bad.append(dict(rank=x['rank'], field=k, new=x[k], a130=r[k]))
    return n, bad
def stage_run(P):
    prep(P); S = SD(P); me = [sys.executable, '-P', os.path.abspath(__file__)]
    for ci, ch in enumerate(chunks()):
        st = json.load(open(f'{S}/state.json'))
        if set(range(ch['r0'], ch['r1'])) <= set(st['done_ranks']): continue
        rc = subprocess.run(me + ['chunk', str(P), str(ci)]).returncode
        n, bad = check_nodes(P)
        if bad: json.dump(bad, open(f'{S}/mismatch.json', 'w'), indent=1); log('MISMATCH', json.dumps(bad[:5])); return 2
        if rc: log('FAILED chunk', ci, 'rc', rc); return 1
        if os.path.isdir(f'{S}/A'):
            for f in os.listdir(f'{S}/A'): os.remove(f'{S}/A/{f}')
        st = json.load(open(f'{S}/state.json')); log('chunk', ci, 'done; nodes checked', n, 'all equal; done_ranks', len(st['done_ranks']), 'du_GB', round(int(subprocess.run(['du', '-sb', S], capture_output=True, text=True).stdout.split()[0]) / 1e9, 2))
    return stage_compare(P)
def stage_compare(P):
    S = SD(P); st = json.load(open(f'{S}/state.json')); assert sorted(st['done_ranks']) == list(range(164)) and st['pending'] is None
    NK = len(st['klist']); Lacc = st['Lacc']; SL = 65536; fa = os.open(f'{A130}/acc.bin', os.O_RDONLY); fb = os.open(f'{S}/acc.bin', os.O_RDONLY)
    nbytes = 0; diff = []; h = hashlib.sha256()
    for s in subset(P):
        e0 = s * SL; e1 = min(Lacc, e0 + SL)
        for kk in range(NK):
            a = os.pread(fa, (e1 - e0) * 8, (kk * Lacc + e0) * 8); b = os.pread(fb, (e1 - e0) * 8, (kk * Lacc + e0) * 8); nbytes += len(a); h.update(a)
            if a != b: diff.append((s, kk))
    os.close(fa); os.close(fb); n, bad = check_nodes(P)
    out = dict(pass_=P, slabs=[subset(P)[0], subset(P)[-1]], n_slabs=len(subset(P)), k_rows=NK, bytes_compared=nbytes, n_float64_compared=nbytes // 8, acc_bitwise_equal=(not diff),
               differing_slab_k=diff[:50], n_differing=len(diff), sha256_of_compared_a130_bytes=h.hexdigest(), nodes_checked=n, node_mismatches=bad, generated=time.strftime('%Y-%m-%dT%H:%M:%S%z'))
    json.dump(out, open(f'{K.sd("a155")}/compare_p{P}.json', 'w'), indent=1); log('COMPARE', json.dumps({k: v for k, v in out.items() if k not in ('node_mismatches',)})); return 0 if (not diff and not bad) else 3
if __name__ == '__main__':
    st_ = sys.argv[1]; P = int(sys.argv[2])
    if st_ == 'chunk': stage_chunk(P, int(sys.argv[3]))
    elif st_ == 'run': sys.exit(stage_run(P))
    elif st_ == 'compare': sys.exit(stage_compare(P))
