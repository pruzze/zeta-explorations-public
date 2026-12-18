#!/usr/bin/env python3
"""Filter the raw inventory to the mathematically load-bearing numerals.

Drops: cross-references (Lemma~5.4, Prop.~4.1, (5.10), \S7.2, Thm.~14.5),
arXiv/DOI ids, version strings, page and year numbers, journal volumes,
bibliography lines, and LaTeX package options.
"""
import re, sys

RAW = sys.argv[1] if len(sys.argv) > 1 else "/dev/stdin"

# Line ranges that are pure metadata / bibliography.
DROP_LINE_MIN = 3630   # \begin{thebibliography} onward

REF_CONTEXT = re.compile(
    r"(Lemma|Prop\.|Proposition|Thm\.|Theorem|Remark|Cor\.|Corollary|App\.|Appendix|"
    r"\\S|section|Section|Table|Step|item|\(\d|arXiv|doi|sha256|version|Version|"
    r"pp\.|p\.~|no\.~|\\textbf\{\d)")

def interesting(lineno, cls, tok, ctx):
    if lineno >= DROP_LINE_MIN:
        return False
    if lineno < 70:            # preamble, title block
        return False
    # arXiv ids / DOIs / long digit runs
    if re.fullmatch(r"\d{4,}\.\d+", tok):
        return False
    # Reference-shaped tokens: "5.4", "7.2", "2.8", "4.1" etc appearing next to a
    # reference keyword within 40 chars.
    if cls == "decimal":
        i = ctx.find(tok)
        window = ctx[max(0, i-45):i]
        if REF_CONTEXT.search(window):
            return False
        # version numbers
        if re.search(r"[Vv]ersion~?$|v1\.|tag ", window):
            return False
    return True

def main():
    for line in open(RAW, encoding="utf-8"):
        line = line.rstrip("\n")
        if not line or line.startswith("#"):
            continue
        parts = line.split("\t")
        if len(parts) < 4:
            continue
        lineno, cls, tok, ctx = int(parts[0]), parts[1], parts[2], parts[3]
        if cls in ("e-power", "frac-const"):
            continue
        if interesting(lineno, cls, tok, ctx):
            print(f"{lineno}\t{cls}\t{tok}\t{ctx[:160]}")

if __name__ == "__main__":
    main()
