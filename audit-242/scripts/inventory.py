#!/usr/bin/env python3
"""Numeral inventory of latex/family-theorem.tex.

Grep for: every numeral with a decimal point, every 10^{...} / \cdot10^{...},
every percentage, and closed-form constants with a printed value.
Output: TSV of line number, class, matched token, and the surrounding context.
"""
import re, sys, os

TEX = "/Users/pruzze/Dev/zeta-explorations/latex/family-theorem.tex"

PATTERNS = [
    ("decimal",     re.compile(r"(?<![0-9a-zA-Z_])\d+\.\d+")),
    ("power10",     re.compile(r"(?:\\cdot\s*)?10\^\{[^}]*\}")),
    ("percent",     re.compile(r"\d+(?:\.\d+)?\\%")),
    ("e-power",     re.compile(r"\\e\^\{[^}]*\}|\\e\^[a-zA-Z0-9]")),
    ("frac-const",  re.compile(r"\\t?frac\{\s*\d+\s*\}\{\s*\d+\s*\}|\\t?frac\d\d")),
    ("sci",         re.compile(r"\d+(?:\.\d+)?\s*\\cdot\s*10\^")),
]

def main():
    rows = []
    with open(TEX, encoding="utf-8") as fh:
        for lineno, line in enumerate(fh, 1):
            for cls, pat in PATTERNS:
                for m in pat.finditer(line):
                    rows.append((lineno, cls, m.group(0), line.rstrip()))
    # dedupe (lineno, cls, token)
    seen = set(); out = []
    for r in rows:
        key = (r[0], r[1], r[2])
        if key in seen: continue
        seen.add(key); out.append(r)
    for lineno, cls, tok, ctx in out:
        print(f"{lineno}\t{cls}\t{tok}\t{ctx[:200]}")
    print(f"\n# total matches: {len(out)}", file=sys.stderr)

if __name__ == "__main__":
    main()
