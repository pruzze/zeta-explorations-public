# Name-based transitive closure of "declarations that mention an open (sorry) declaration", over given libraries.
# Static and approximate: declarations are split at lines starting a theorem/lemma/def/...; a declaration is tainted
# if its text (comments stripped) contains `sorry` or mentions a tainted name as a whole identifier component.
# Read-only; paths passed as arguments. Usage: taint_closure.py ROOT lib1,lib2 target1,target2,...
import sys, re, os
root = sys.argv[1]; libs = sys.argv[2].split(','); targets = sys.argv[3].split(',')
decl_re = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|nonrec\s+)*(theorem|lemma|def|instance|abbrev|structure|example|inductive|class)\s+([^\s:({\[]+)?')
def strip_comments(text):
    out = []; i = 0; depth = 0; n = len(text)
    while i < n:
        if text.startswith('/-', i): depth += 1; i += 2; continue
        if depth > 0 and text.startswith('-/', i): depth -= 1; i += 2; continue
        if depth > 0:
            if text[i] == '\n': out.append('\n')
            i += 1; continue
        if text.startswith('--', i):
            j = text.find('\n', i); j = n if j < 0 else j; i = j; continue
        out.append(text[i]); i += 1
    return ''.join(out)
decls = []   # (file, name, text)
for lib in libs:
    base = os.path.join(root, lib); paths = []
    if os.path.isdir(base):
        for dp, dn, fn in os.walk(base):
            for f in fn:
                if f.endswith('.lean'): paths.append(os.path.join(dp, f))
    if os.path.isfile(base + '.lean'): paths.append(base + '.lean')
    for p in sorted(paths):
        code = strip_comments(open(p, encoding='utf-8', errors='replace').read())
        cur = None; buf = []
        for line in code.split('\n'):
            m = decl_re.match(line)
            if m:
                if cur is not None: decls.append((os.path.relpath(p, root), cur, '\n'.join(buf)))
                cur = m.group(2) or '<anon>'; buf = [line]
            else:
                buf.append(line)
        if cur is not None: decls.append((os.path.relpath(p, root), cur, '\n'.join(buf)))
print('declarations scanned:', len(decls))
ident = re.compile(r"[A-Za-z_À-￿][A-Za-z0-9_'!?À-￿]*")
toks = [set(ident.findall(t)) for (_, _, t) in decls]
tainted = {}
for i, (f, nm, t) in enumerate(decls):
    if re.search(r'\bsorry\b', t): tainted[i] = 'own sorry'
names = set(decls[i][1].split('.')[-1] for i in tainted)
changed = True; rounds = 0
while changed:
    changed = False; rounds += 1
    for i, (f, nm, t) in enumerate(decls):
        if i in tainted: continue
        hit = toks[i] & names
        hit.discard(nm.split('.')[-1])
        if hit:
            tainted[i] = 'via ' + ','.join(sorted(hit)); names.add(nm.split('.')[-1]); changed = True
print('tainted declarations:', len(tainted), 'rounds', rounds)
bylib = {}
for i in tainted:
    bylib.setdefault(decls[i][0].split('/')[0], []).append(i)
for lib, idx in sorted(bylib.items()):
    print(' ', lib, len(idx))
for i in sorted(tainted, key=lambda i: decls[i][0]):
    if decls[i][0].startswith('ZetaShell') or decls[i][0].startswith('comparator/Solution'):
        print('   ', decls[i][0], '::', decls[i][1], '(', tainted[i], ')')
print('targets:')
tn = {decls[i][1].split('.')[-1]: i for i in tainted}
for tg in targets:
    present = [d for d in decls if d[1].split('.')[-1] == tg]
    print('  %-40s declared in %d place(s); tainted: %s' % (tg, len(present), tg in tn))
