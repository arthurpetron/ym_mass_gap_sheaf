"""A160 (cellchain/port.py): mechanical port of an original C1 chain script a1NN_*.py -> cellchain/c1NN_*.py driven by cellcfg (CELLCFG).
Rules (applied outside the module docstring only; every replacement is counted and listed in the port log):
  * string literals (plain or f-strings, found with tokenize) that contain a chain scratch path /tmp/ym35/a1NN... are rewritten as f-strings with the prefix replaced by
    {K.AD} (a130 -> accumulator), {K.sd("a1NN")} (chain scratch), {K.E_BIN} / {K.E_JSON} (a122 basis), braces of plain literals doubled;
  * os.path.join(HERE, '<chain output>.json') -> K.out('<name>'); os.path.join(HERE, '<cell input>.json') -> K.inp('<name>');
  * 'import a1NN_x as Y' / 'from a1NN_x import' for chain modules -> the c1NN_x port;  HERE = K.A18 (so data18/, logs/, a114_lib, a116_lib, a147_vf resolve as before);
  * per-script geometric/constant substitutions given by the caller (exact strings, asserted counts) -- the remaining C1 geometry.
Usage (library): port(src_name, dst_name, subs=[(old, new, count)]) -> report dict."""
import io, os, re, sys, tokenize, json
HERE = os.path.dirname(os.path.abspath(__file__)); A18 = os.path.dirname(HERE)
CHAIN = ['136', '138', '139', '140', '141', '142', '143', '144', '146', '148', '149', '150', '151', '152', '153', '154', '155', '155f', '147', '128']
MODS = {'a136_readout': 'c136_readout', 'a138_psi_cert': 'c138_psi_cert', 'a139_psi_unif': 'c139_psi_unif', 'a140_psi_term': 'c140_psi_term', 'a141_dprime': 'c141_dprime',
        'a142_audit': 'c142_audit', 'a143_tasks': 'c143_tasks', 'a144_arb_corners': 'c144_arb_corners', 'a146_arb_inputs': 'c146_arb_inputs', 'a148_l1_tighten': 'c148_l1_tighten',
        'a149_recombine': 'c149_recombine', 'a150_rest_cert': 'c150_rest_cert', 'a151_lmi_poly': 'c151_lmi_poly', 'a152_smooth': 'c152_smooth', 'a153_acc_cert': 'c153_acc_cert',
        'a154_gamma': 'c154_gamma', 'a154_recomb': 'c154_recomb', 'a154_modefro': 'c154_modefro', 'a155_fcert': 'c155_fcert', 'a155_refold': 'c155_refold'}
OUTS = r'a1(3[6-9]|4[0-9]|5[0-5])_[a-z0-9_]*\.json'
INPS = r'a117_cell_[0-9]+\.json|a127_dft2d_cert\.json|a147_M\.json'
PATH = re.compile(r'/tmp/ym35/a1(22/E\.(bin|json)|30|36|38|39|40|41|42|43|44|46|48|49|50|51|52|53|54|55f|55|47)(?![0-9])')
def repl_path(m):
    g = m.group(1)
    if g.startswith('22/E.bin'): return '{K.E_BIN}'
    if g.startswith('22/E.json'): return '{K.E_JSON}'
    if g == '30': return '{K.AD}'
    return '{K.sd("a1%s")}' % g
def string_spans(src):
    """(start, end) character offsets of every string literal (plain STRING or a whole f-string FSTRING_START..FSTRING_END), and whether it is an f-string."""
    lines = src.splitlines(keepends=True); off = [0]
    for l in lines: off.append(off[-1] + len(l))
    pos = lambda rc: off[rc[0] - 1] + rc[1]
    out = []; depth = 0; st = None
    for t in tokenize.generate_tokens(io.StringIO(src).readline):
        nm = tokenize.tok_name[t.type]
        if nm == 'STRING' and depth == 0: out.append((pos(t.start), pos(t.end), False))
        elif nm == 'FSTRING_START':
            if depth == 0: st = pos(t.start)
            depth += 1
        elif nm == 'FSTRING_END':
            depth -= 1
            if depth == 0: out.append((st, pos(t.end), True))
    return out
def port(src_name, dst_name, subs=(), skip_doc=True):
    src = open(os.path.join(A18, src_name)).read(); rep = dict(src=src_name, dst=dst_name, paths=[], outs=[], inps=[], mods=[], subs=[])
    spans = string_spans(src); doc_end = spans[0][1] if (skip_doc and spans and src[:spans[0][0]].strip() == '') else 0
    new = []; last = 0
    for a, b, isf in spans:
        if a < doc_end: continue
        lit = src[a:b]
        if not PATH.search(lit): continue
        pre = re.match(r'[A-Za-z]*', lit).group(0); body = lit[len(pre):]
        if not isf:
            assert 'f' not in pre.lower() and 'b' not in pre.lower(), lit
            body = body.replace('{', '{{').replace('}', '}}'); pre = 'f' + pre
        body2 = PATH.sub(repl_path, body); rep['paths'].append((lit, pre + body2))
        new.append(src[last:a]); new.append(pre + body2); last = b
    new.append(src[last:]); s = ''.join(new)
    def joins(m):
        nm = m.group(1)
        if re.fullmatch(OUTS, nm): rep['outs'].append(nm); return "K.out('%s')" % nm
        if re.fullmatch(INPS, nm): rep['inps'].append(nm); return "K.inp('%s')" % nm
        return m.group(0)
    s = re.sub(r"os\.path\.join\(HERE, '([^']+)'\)", joins, s)
    for a_, b_ in MODS.items():   # module names in import statements: 'import X', 'import X as Y', ', X as Y' (comma lists), 'from X import'
        rx = re.compile(r'(\bimport\s+|\bfrom\s+|,\s*)' + a_ + r'\b(?=\s+as\b|\s+import\b|[ \t]*(?:\n|;|,|#|$))')
        s, c = rx.subn(lambda m: m.group(1) + b_, s)
        if c: rep['mods'].append((a_, c))
    hd = "HERE = os.path.dirname(os.path.abspath(__file__))"
    assert s.count(hd) <= 1, (src_name, s.count(hd)); hasK = s.count(hd) == 1
    s = s.replace(hd, "import cellcfg as K; HERE = K.A18")
    for old, new_, cnt in subs:
        c = s.count(old); assert c == cnt, (dst_name, old[:80], c, cnt); s = s.replace(old, new_); rep['subs'].append((old[:100], cnt))
    i = doc_end
    s = s[:i] + "\nimport sys as _s, os as _o; _s.path.insert(0, _o.path.dirname(_o.path.abspath(__file__))); _s.path.insert(1, _o.path.dirname(_o.path.dirname(_o.path.abspath(__file__))))" + ("" if hasK else "\nimport cellcfg as K") + s[i:]
    s = '# PORTED by cellchain/port.py from ../%s (A160); do not edit by hand -- edit the substitutions in cellchain/build_ports.py\n' % src_name + s
    open(os.path.join(HERE, dst_name), 'w').write(s)
    left = [m.group(0) for m in re.finditer(r'/tmp/ym35/a1[0-9]{2}[a-z]?', s[len(src[:doc_end]) + 300:])]
    rep['residual_paths'] = sorted(set(left)); return rep
