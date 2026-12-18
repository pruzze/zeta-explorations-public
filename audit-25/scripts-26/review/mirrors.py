#!/usr/bin/env python3
"""Mandate 9: the four mirrored statements, base vs work, article vs package.
Usage: python3 mirrors.py BATCH_DIR"""
import re, sys, os, hashlib
B = sys.argv[1]
def rd(p):
    with open(os.path.join(B, p), encoding="utf-8") as f: return f.read()
def env(text, name, label=None):
    if label:
        m = re.search(r"\\begin\{%s\}(?:\[[^\]]*\])?\\label\{%s\}(.*?)\\end\{%s\}" % (name, re.escape(label), name), text, re.S)
    else:
        m = re.search(r"\\begin\{%s\}(.*?)\\end\{%s\}" % (name, name), text, re.S)
    return m.group(1)
def norm(t):
    t = re.sub(r"(?<!\\)%.*", "", t)
    # the package hard-codes two section numbers that the article writes as \ref
    t = t.replace("\\ref{sec:setup}", "1").replace("\\ref{sec:stmt}", "1").replace("\\ref{sec:assembly}", "5")
    t = re.sub(r"\\ref\{[^}]*\}", " REF ", t)
    t = re.sub(r"\\label\{[^}]*\}", " ", t)
    return t.split()
pairs = [("thmE","theorem","thm:main"),("corbridge","corollary","cor:bridge"),
         ("lemRT","lemma","lem:ranktrace"),("lemOD","lemma","lem:offdiag")]
ok = True
for penv, aenv, lab in pairs:
    ab, aw = env(rd("base/family-theorem.tex"), aenv, lab), env(rd("work/family-theorem.tex"), aenv, lab)
    pb, pw = env(rd("base/review-package.tex"), penv), env(rd("work/review-package.tex"), penv)
    h = lambda s: hashlib.sha256(s.encode()).hexdigest()[:12]
    r1, r2 = ab == aw, pb == pw
    r3 = norm(aw) == norm(pw)
    # also exact ref targets
    refs_a = re.findall(r"\\ref\{([^}]*)\}", aw); refs_p = re.findall(r"\\ref\{([^}]*)\}", pw)
    print(f"{penv:10s} article base==work: {r1} ({h(aw)})  package base==work: {r2} ({h(pw)})  article~package tokens: {r3}  refs art={refs_a} pkg={refs_p}")
    if not r3:
        import difflib
        for d in difflib.unified_diff(norm(aw), norm(pw), lineterm="", n=2): print("   ", d)
    ok &= r1 and r2 and r3
print("ALL OK" if ok else "MISMATCH")
