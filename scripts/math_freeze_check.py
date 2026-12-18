#!/usr/bin/env python3
"""Verify the math-freeze rule: all display environments, tables and
theorem-class statements are byte-identical between OLD and NEW versions
of a file.

Usage: python3 scripts/math_freeze_check.py OLD.tex NEW.tex

History: until 5 Sep 2026 the environment extraction used re.findall with
a capturing group, which returns the group (the environment NAME) rather
than the match; the statement freeze was therefore vacuous and only the
\\[ ... \\] displays were compared. Fixed to finditer/group(0); the
unnumbered appendix statements (theoremMT, lemmaF, thmHLS) and tabular
blocks (numerical tables) added to the frozen classes.
"""
import re, sys

ENVS = (r"(equation|align|gather|multline|theorem|lemma|proposition|corollary"
        r"|definition|thmE|corbridge|lemRT|lemOD|theoremMT|lemmaF|thmHLS|tabular)")

def extract(path):
    s = open(path, encoding="utf-8").read()
    out = [m.group(0) for m in re.finditer(
        r"\\begin\{" + ENVS + r"\*?\}.*?\\end\{\1\*?\}", s, re.S)]
    out += re.findall(r"\\\[.*?\\\]", s, re.S)
    return out

old, new = extract(sys.argv[1]), extract(sys.argv[2])
so, sn = set(map(str.strip, old)), set(map(str.strip, new))
missing = so - sn
added = sn - so
if missing:
    print(f"FROZEN CONTENT CHANGED OR REMOVED ({len(missing)} blocks):")
    for b in sorted(missing)[:20]:
        print("  -", b[:160].replace("\n", " "))
if added:
    print(f"NEW FROZEN-CLASS BLOCKS ({len(added)}) - verify intentional:")
    for b in sorted(added)[:20]:
        print("  +", b[:160].replace("\n", " "))
print(f"({len(so)} frozen blocks in OLD, {len(sn)} in NEW)")
print("PASS" if not missing else "FAIL")
sys.exit(0 if not missing else 1)
