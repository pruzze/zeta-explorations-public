# Static scan: for each Lean file under the given roots, find declarations whose body contains a `sorry` token
# (outside comments), and report the declaration name. Read-only; paths passed as arguments.
import sys, re, os
root = sys.argv[1]
libs = sys.argv[2:]
decl_re = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma|def|instance|abbrev|structure|example)\s+([^\s:({\[]+)?')
def strip_comments(text):
    # remove block comments (nested) and line comments
    out = []; i = 0; depth = 0; n = len(text)
    while i < n:
        if text.startswith('/-', i):
            depth += 1; i += 2; continue
        if depth > 0 and text.startswith('-/', i):
            depth -= 1; i += 2; continue
        if depth > 0:
            if text[i] == '\n': out.append('\n')
            i += 1; continue
        if text.startswith('--', i):
            j = text.find('\n', i)
            if j < 0: j = n
            i = j; continue
        out.append(text[i]); i += 1
    return ''.join(out)
res = []
for lib in libs:
    base = os.path.join(root, lib)
    paths = []
    if os.path.isdir(base):
        for dp, dn, fn in os.walk(base):
            for f in fn:
                if f.endswith('.lean'): paths.append(os.path.join(dp, f))
    if os.path.isfile(base + '.lean'): paths.append(base + '.lean')
    for p in sorted(paths):
        try:
            text = open(p, encoding='utf-8', errors='replace').read()
        except Exception as e:
            print('ERR', p, e); continue
        code = strip_comments(text)
        cur = None; ns = []
        for ln, line in enumerate(code.split('\n'), 1):
            m = decl_re.match(line)
            if m: cur = (m.group(1), m.group(2), ln)
            if re.search(r'\bsorry\b', line):
                res.append((os.path.relpath(p, root), ln, cur))
for r in res:
    print(f"{r[0]}:{r[1]}\t{r[2]}")
print('TOTAL', len(res))
