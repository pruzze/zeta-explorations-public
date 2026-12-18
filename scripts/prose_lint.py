#!/usr/bin/env python3
"""Prose lint for the math-prose style contract (see .claude/skills/math-prose).

Usage: python3 scripts/prose_lint.py FILE [FILE...]
Reports: blocklist hits (rule 1), repeated n-grams and near-duplicate
sentences (rule 2). Display math and comments are stripped first, so
findings concern running prose only. Exit code 1 if blocklist hits.
"""
import re, sys, collections, itertools

BLOCKLIST = [
    r"\bbeautiful\b", r"\bremarkabl[ey]\b", r"\bstriking\b",
    r"\bdelicate\b", r"\bpowerful\b", r"\bmachinery\b",
    r"\bthe key insight\b", r"\bmagic\b", r"\binterestingly\b",
    r"\bsurprisingly\b", r"\bit turns out\b", r"\bnote that\b",
    r"\bit is worth noting\b", r"\bobserve that\b", r"\bcrucially\b",
    r"\bimportantly\b", r"\bwe emphasize\b", r"\bwe now turn\b",
    r"\bhaving established\b", r"\bthe reader may wonder\b",
    r"\bas promised\b", r"\broadmap\b", r"\bjourney\b",
]

def strip_tex(s):
    s = re.sub(r"(?<!\\)%.*", "", s)                       # comments
    s = re.sub(r"\\begin\{(equation|align|gather|multline|eqnarray)\*?\}.*?\\end\{\1\*?\}", " ", s, flags=re.S)
    s = re.sub(r"\$\$.*?\$\$", " ", s, flags=re.S)
    s = re.sub(r"\\\[.*?\\\]", " ", s, flags=re.S)
    s = re.sub(r"\$[^$]*\$", " M ", s)                      # inline math -> token
    s = re.sub(r"\\[a-zA-Z]+(\[[^\]]*\])?(\{[^{}]*\})*", " ", s)  # commands
    return s

def sentences(s):
    for sent in re.split(r"(?<=[.!?])\s+", s):
        sent = " ".join(sent.split())
        if len(sent.split()) >= 6:
            yield sent

def main(paths):
    bad = 0
    for p in paths:
        raw = open(p, encoding="utf-8").read()
        text = strip_tex(raw)
        print(f"== {p} ==")
        # Rule 1: blocklist
        for pat in BLOCKLIST:
            for m in re.finditer(pat, text, re.I):
                bad += 1
                ctx = text[max(0,m.start()-40):m.end()+40].replace("\n"," ")
                print(f"  BLOCKLIST {pat}: ...{ctx}...")
        # Rule 2a: repeated 6-grams (prose only)
        words = re.findall(r"[a-zA-Z']+", text.lower())
        grams = collections.Counter(tuple(words[i:i+6]) for i in range(len(words)-5))
        for g, n in grams.most_common():
            if n < 3: break
            if "m" in g: continue  # math-token noise
            print(f"  REPEAT x{n}: {' '.join(g)}")
        # Rule 2b: near-duplicate sentences (Jaccard > 0.7)
        sents = list(sentences(text))
        sets = [frozenset(re.findall(r"[a-z']+", s.lower())) for s in sents]
        seen = set()
        for (i, a), (j, b) in itertools.combinations(enumerate(sets), 2):
            if not a or not b or (i, j) in seen: continue
            jac = len(a & b) / len(a | b)
            if jac > 0.7 and len(a) > 8:
                seen.add((i, j))
                print(f"  NEARDUP ({jac:.2f}):\n    - {sents[i][:100]}\n    - {sents[j][:100]}")
    sys.exit(1 if bad else 0)

if __name__ == "__main__":
    main(sys.argv[1:])
