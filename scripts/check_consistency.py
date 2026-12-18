#!/usr/bin/env python3
"""
Repo consistency checker for zeta-explorations.

Guards against the numbering-drift bug class (inserting a section into
latex/family-theorem.tex silently renumbers every lemma, invalidating the
hard-coded "Article, Lemma X.Y" references in latex/review-package.tex) and
against stale file pointers in the prose documents.

Four independent check groups:

  (1) Article numbering.  The lemma/corollary/theorem numbering of
      latex/family-theorem.tex is recomputed from the source (amsart:
      [section].[counter], with lemma/corollary/theorem/definition/remark
      sharing one counter that resets per section) and every hard-coded
      reference in latex/review-package.tex is checked against it:
        1a  "Article, Lemma~X.Y" -- object exists and has the cited kind
        1b  declared names ("Lemma 3.2 (Article; rank--trace)") match the
            title of the object actually carrying that number
        1c  "[Article, \\S N]" citations -- the verbatim text next to the
            citation is actually located in Article section N
        1d  every cited Article section number exists
        1e  the four mirrored environments (thmE / corbridge / lemRT /
            lemOD) are byte-for-byte (modulo whitespace and \\ref
            resolution) the Article statements they claim to copy
      The parser is self-tested against three anchors read off the compiled
      PDF (rank--trace = Lemma 3.2, congruence off-diagonal = Lemma 4.4,
      bridge = Corollary 1.2), and, when pdftotext and the built PDF are
      available, against the full numbering of latex/family-theorem.pdf.

  (2) File pointers.  Every path-looking token in the markdown docs
      (backticks) and in the tex files (\\texttt{...}) must exist.

  (3) \\ref/\\label integrity inside each tex file.

  (4) PLAN.md checkbox hygiene: open/closed counts, and closed boxes with
      no date-ish token (reported as warnings, not failures).

Exit code 1 if any FAIL-level finding is present (add --strict to promote
warnings to failures).

Usage:  python3 scripts/check_consistency.py [--debug] [--strict] [--no-pdf]
"""

from __future__ import annotations

import argparse
import difflib
import os
import re
import subprocess
import sys
from dataclasses import dataclass, field

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

ARTICLE = "latex/family-theorem.tex"
ARTICLE_PDF = "latex/family-theorem.pdf"
PACKAGE = "latex/review-package.tex"
MD_DOCS = ["proof-audit.md", "PLAN.md", "README.md", "referee-notes.md"]

# amsart: these environments share the `theorem` counter, numbered [sec].[n]
NUMBERED_ENVS = ("theorem", "lemma", "corollary", "definition", "remark")

# The compiled-PDF anchors the parser is validated against (task-specified).
ANCHORS = [
    ("lemma", "3.2", "rank"),            # rank--trace
    ("lemma", "4.4", "congruence"),      # congruence off-diagonal
    ("corollary", "1.2", "bridge"),      # prime-conductor bridge
]


# --------------------------------------------------------------------------
# report plumbing
# --------------------------------------------------------------------------

@dataclass
class Report:
    fails: list = field(default_factory=list)
    warns: list = field(default_factory=list)
    infos: list = field(default_factory=list)

    def fail(self, group, msg):
        self.fails.append((group, msg))

    def warn(self, group, msg):
        self.warns.append((group, msg))

    def info(self, group, msg):
        self.infos.append((group, msg))


def read(path):
    with open(os.path.join(REPO, path), encoding="utf-8") as fh:
        return fh.read()


def strip_comments(tex):
    return re.sub(r"(?<!\\)%.*", "", tex)


def normalize(text):
    """LaTeX -> comparable word stream (commands dropped, numbers kept)."""
    text = strip_comments(text)
    text = re.sub(r"\\(?:begin|end)\{[^}]*\}", " ", text)
    text = re.sub(r"\\[a-zA-Z]+\*?", " ", text)
    text = re.sub(r"[^A-Za-z0-9]+", " ", text)
    return " ".join(text.lower().split())


def line_of(text, pos):
    return text.count("\n", 0, pos) + 1


# --------------------------------------------------------------------------
# (1) Article numbering
# --------------------------------------------------------------------------

@dataclass
class Article:
    sections: list          # [(number, title, label, start, end)]
    objects: dict           # (kind, number) -> {title, label, line}
    labels: dict            # label -> number (sections and objects alike)
    text: str

    def section_of_number(self, number):
        return number.split(".")[0]

    def section_body(self, number):
        for num, _title, _label, start, end in self.sections:
            if num == number:
                return self.text[start:end]
        return None

    def section_title(self, number):
        for num, title, _label, _s, _e in self.sections:
            if num == number:
                return title
        return None


def parse_article(path=ARTICLE) -> Article:
    raw = read(path)
    text = strip_comments(raw)

    token = re.compile(
        r"\\section\*?\{|"
        r"\\appendix\b|"
        r"\\begin\{(" + "|".join(NUMBERED_ENVS) + r")\}|"
        r"\\begin\{theoremstar\}"
    )

    sections = []
    objects = {}
    labels = {}

    sec_index = 0
    in_appendix = False
    cur_sec = None          # current section number as string
    counter = 0
    pending_start = None

    def close_section(end):
        if sections and pending_start is not None:
            num, title, label, start, _ = sections[-1]
            sections[-1] = (num, title, label, start, end)

    for m in token.finditer(text):
        tok = m.group(0)

        if tok.startswith("\\appendix"):
            close_section(m.start())
            in_appendix = True
            sec_index = 0
            continue

        if tok.startswith("\\section"):
            close_section(m.start())
            title, after = read_braced(text, m.end() - 1)
            starred = tok.startswith("\\section*")
            if starred:
                continue
            sec_index += 1
            if in_appendix:
                cur_sec = chr(ord("A") + sec_index - 1)
            else:
                cur_sec = str(sec_index)
            counter = 0
            label, after = find_label(text, after)
            sections.append((cur_sec, title.strip(), label, after, len(text)))
            pending_start = after
            if label:
                labels[label] = cur_sec
            continue

        if tok == "\\begin{theoremstar}":
            # unnumbered, but titled "Theorem 1.1" by its \newtheorem*
            title, after = read_optional(text, m.end())
            label, after = find_label(text, after)
            objects[("theorem", "1.1")] = {
                "title": title or "",
                "label": label,
                "line": line_of(text, m.start()),
                "starred": True,
                "body_start": after,
                "env": "theoremstar",
            }
            if label:
                labels[label] = "1.1"
            continue

        kind = m.group(1)
        if cur_sec is None:
            continue
        counter += 1
        number = f"{cur_sec}.{counter}"
        title, after = read_optional(text, m.end())
        label, after = find_label(text, after)
        objects[(kind, number)] = {
            "title": title or "",
            "label": label,
            "line": line_of(text, m.start()),
            "starred": False,
            "body_start": after,
            "env": kind,
        }
        if label:
            labels[label] = number

    close_section(len(text))
    return Article(sections=sections, objects=objects, labels=labels, text=text)


def read_braced(text, brace_pos):
    """text[brace_pos] == '{'; return (content, index just past '}')."""
    depth = 0
    i = brace_pos
    while i < len(text):
        if text[i] == "{":
            depth += 1
        elif text[i] == "}":
            depth -= 1
            if depth == 0:
                return text[brace_pos + 1:i], i + 1
        i += 1
    return "", brace_pos + 1


def read_optional(text, pos):
    """Read an optional [title] immediately after pos."""
    m = re.match(r"\s*\[([^\]]*)\]", text[pos:])
    if m:
        return m.group(1), pos + m.end()
    return None, pos


def find_label(text, pos):
    """Return (label, index past the \\label{...} if one was there)."""
    m = re.match(r"\s*\\label\{([^}]*)\}", text[pos:])
    if m:
        return m.group(1), pos + m.end()
    return None, pos


def self_test_parser(article: Article, rep: Report, use_pdf=True):
    ok = True
    for kind, number, needle in ANCHORS:
        obj = article.objects.get((kind, number))
        if obj is None:
            rep.fail("1-parser", f"anchor {kind} {number} not found by the parser")
            ok = False
        elif needle.lower() not in obj["title"].lower():
            rep.fail("1-parser",
                     f"anchor mismatch: {kind} {number} parsed as "
                     f"'{obj['title']}', expected a title containing "
                     f"'{needle}'")
            ok = False
    if ok:
        rep.info("1-parser",
                 "parser self-test PASS on all three PDF anchors "
                 "(rank--trace = Lemma 3.2, congruence off-diagonal = "
                 "Lemma 4.4, bridge = Corollary 1.2)")

    if use_pdf:
        ok = ok and crosscheck_pdf(article, rep)
    return ok


def crosscheck_pdf(article: Article, rep: Report):
    pdf = os.path.join(REPO, ARTICLE_PDF)
    if not os.path.exists(pdf):
        rep.info("1-parser", "no built PDF; skipping full PDF cross-check")
        return True
    try:
        out = subprocess.run(["pdftotext", "-layout", pdf, "-"],
                             capture_output=True, text=True, timeout=60)
    except (FileNotFoundError, subprocess.SubprocessError):
        rep.info("1-parser", "pdftotext unavailable; skipping PDF cross-check")
        return True
    if out.returncode != 0:
        rep.info("1-parser", "pdftotext failed; skipping PDF cross-check")
        return True

    pat = re.compile(
        r"^\s*(Theorem|Lemma|Corollary|Definition|Remark)\s+"
        r"([0-9A-Z]+\.[0-9]+)\b", re.M)
    seen = {}
    for m in pat.finditer(out.stdout):
        kind = m.group(1).lower()
        seen.setdefault((kind, m.group(2)), m.start())

    ok = True
    for (kind, number), obj in sorted(article.objects.items()):
        if obj.get("starred"):
            continue
        if (kind, number) not in seen:
            rep.fail("1-parser",
                     f"{kind} {number} ('{obj['title']}') computed from the "
                     f"tex but not found in the compiled PDF -- the PDF may "
                     f"be stale, or the parser is wrong")
            ok = False
    if ok:
        rep.info("1-parser",
                 f"PDF cross-check PASS: all {len(article.objects) - 1} "
                 f"numbered statements agree with {ARTICLE_PDF}")
    return ok


# --- reference extraction from the review package --------------------------

SOURCE_CUES = re.compile(
    r"source\s+paper|the\s+paper'?s|its\s+Lemma|Prop\.|that\s+paper|CLLR", re.I)
REPO_CUES = re.compile(r"repository|\bdraft\b", re.I)
ARTICLE_CUES = re.compile(r"Article|Part~I,", re.I)

KIND_WORDS = {
    "lemma": "lemma", "corollary": "corollary", "theorem": "theorem",
    "remark": "remark", "definition": "definition",
}


ITEM_BREAK = re.compile(r"\n\n|\\item\b")
HEADING = re.compile(r"\\(?:sub)?section\*?\{")


def paragraph_bounds(text, pos):
    """Innermost prose unit: paragraph, or list item (\\item starts a new one)."""
    starts = [m.end() for m in ITEM_BREAK.finditer(text, 0, pos)]
    start = starts[-1] if starts else 0
    m = ITEM_BREAK.search(text, pos)
    end = m.start() if m else len(text)
    return start, end


def enclosing_headings(text, pos):
    """The headings that actually enclose `pos`: the nearest one, plus the
    \\section it sits under if that nearest one is a \\subsection."""
    heads = [(m, read_braced(text, m.end() - 1)[0])
             for m in HEADING.finditer(text, 0, pos)]
    if not heads:
        return []
    last_m, last_t = heads[-1]
    out = [last_t]
    if last_m.group(0).startswith("\\subsection"):
        for m, t in reversed(heads[:-1]):
            if m.group(0).startswith("\\section"):
                out.append(t)
                break
    return out


def classify(text, start, end):
    """Nearest provenance cue before `start` (within the prose unit) wins;
    if the unit carries none, the enclosing heading decides."""
    pstart, pend = paragraph_bounds(text, start)
    before = text[pstart:start]
    after = text[end:min(pend, end + 60)]

    # a trailing "of that paper" / "of the source paper" overrides everything
    if re.match(r"[^.]{0,40}\bof\s+(that|the\s+source)\s+paper", after):
        return "source"

    best = ("article", -1)
    for name, pat in (("source", SOURCE_CUES),
                      ("repo", REPO_CUES),
                      ("article", ARTICLE_CUES)):
        for m in pat.finditer(before):
            if m.start() > best[1]:
                best = (name, m.start())
    if best[1] >= 0:
        return best[0]

    for head in enclosing_headings(text, start):
        if SOURCE_CUES.search(head):
            return "source"
        if REPO_CUES.search(head):
            return "repo"
        if ARTICLE_CUES.search(head):
            return "article"
    return "article"


def check_object_refs(article: Article, pkg: str, rep: Report, debug=False):
    """(1a) hard-coded 'Lemma X.Y' style references."""
    pat = re.compile(
        r"\b(Lemma|Corollary|Theorem|Remark|Definition)[~ ]+([0-9]+)\.([0-9]+)")
    checked = 0
    for m in pat.finditer(pkg):
        kind = KIND_WORDS[m.group(1).lower()]
        number = f"{m.group(2)}.{m.group(3)}"
        prov = classify(pkg, m.start(), m.end())
        if debug:
            print(f"  [refdbg] L{line_of(pkg, m.start()):4d} {prov:8s} "
                  f"{m.group(0)}")
        if prov != "article":
            continue
        checked += 1
        if (kind, number) in article.objects:
            continue
        # exists under a different kind?
        alt = [k for (k, n) in article.objects if n == number]
        if alt:
            rep.fail("1a-refs",
                     f"{PACKAGE}:{line_of(pkg, m.start())}: cites "
                     f"'{m.group(0)}' but Article {number} is a "
                     f"{'/'.join(sorted(alt))}, not a {kind}")
        else:
            rep.fail("1a-refs",
                     f"{PACKAGE}:{line_of(pkg, m.start())}: cites "
                     f"'{m.group(0)}' -- no such statement in the Article "
                     f"(highest in section {m.group(2)}: "
                     f"{highest_in_section(article, m.group(2))})")
    rep.info("1a-refs",
             f"{checked} Article statement references checked against the "
             f"recomputed numbering")


def highest_in_section(article: Article, sec):
    nums = [int(n.split(".")[1]) for (_k, n) in article.objects
            if n.split(".")[0] == sec]
    return f"{sec}.{max(nums)}" if nums else "none"


def check_declared_names(article: Article, pkg: str, rep: Report):
    """(1b) 'Lemma 3.2 (Article; rank--trace)' -- number must carry the name."""
    checked = 0
    pairs = []

    for m in re.finditer(
            r"\\newtheorem\*\{[^}]*\}\{(Lemma|Corollary|Theorem|Remark)\s+"
            r"([0-9]+\.[0-9]+)\s*\\textup\{\(Article;\s*([^)]*)\)\}\}", pkg):
        pairs.append((m.start(), m.group(1), m.group(2), m.group(3)))

    for m in re.finditer(
            r"\\section\{(Lemma|Corollary|Theorem)\s+([0-9]+\.[0-9]+)\s*"
            r"---\s*([^}]*)\}", pkg):
        pairs.append((m.start(), m.group(1), m.group(2), m.group(3)))

    # "... \S3 (rank--trace = Lemma~3.2)" style assertions; when the phrase
    # also names the section, the section must be the lemma's own section.
    for m in re.finditer(
            r"\(([^()=]{3,60}?)=\s*(Lemma|Corollary|Theorem)~?"
            r"([0-9]+)\.([0-9]+)\)", pkg):
        number = f"{m.group(3)}.{m.group(4)}"
        pairs.append((m.start(), m.group(2), number, m.group(1)))
        sec = re.search(r"\\S\s?([0-9]+)(?![.0-9])[^()]{0,40}$",
                        pkg[max(0, m.start() - 60):m.start()])
        if sec and sec.group(1) != m.group(3):
            rep.fail("1b-names",
                     f"{PACKAGE}:{line_of(pkg, m.start())}: places "
                     f"'{m.group(1).strip()} = {m.group(2)} {number}' in "
                     f"\\S{sec.group(1)}, but {number} lives in "
                     f"\\S{m.group(3)}")

    for pos, kindword, number, name in pairs:
        kind = KIND_WORDS[kindword.lower()]
        obj = article.objects.get((kind, number))
        if obj is None:
            rep.fail("1b-names",
                     f"{PACKAGE}:{line_of(pkg, pos)}: declares "
                     f"'{kindword} {number} = {name.strip()}' but the Article "
                     f"has no {kind} {number}")
            continue
        checked += 1
        if not name_matches(name, obj["title"]):
            rep.fail("1b-names",
                     f"{PACKAGE}:{line_of(pkg, pos)}: declares "
                     f"'{kindword} {number}' as '{name.strip()}', but "
                     f"Article {kind} {number} is titled "
                     f"'{obj['title']}'")
    rep.info("1b-names",
             f"{checked} number<->name bindings checked")


def name_matches(name, title):
    stop = {"the", "a", "an", "of", "and", "article", "certificate",
            "family", "averaged", "theorem", "lemma", "corollary"}
    a = {w for w in re.findall(r"[a-z]+", name.lower()) if w not in stop}
    b = {w for w in re.findall(r"[a-z]+", title.lower()) if w not in stop}
    if not a or not b:
        return True
    return bool(a & b)


def check_section_refs(article: Article, pkg: str, rep: Report, debug=False):
    """(1c/1d) '[Article, \\S N]' -- section exists, and the adjacent
    verbatim text really lives in that section."""
    secnums = {num for num, *_ in article.sections}
    grams = {num: ngrams(normalize(article.section_body(num) or ""))
             for num in secnums}

    pat = re.compile(r"\\S\s?([0-9]+)(?![.0-9])")
    checked = 0
    for m in pat.finditer(pkg):
        prov = classify(pkg, m.start(), m.end())
        if debug:
            print(f"  [secdbg] L{line_of(pkg, m.start()):4d} {prov:8s} "
                  f"\\S{m.group(1)}")
        if prov != "article":
            continue
        # meta-notes ABOUT numbering are self-referential, not citations:
        # skip locality probing inside the "Note on numbering" starred section
        note_ix = pkg.find("\section*{Note on numbering}")
        if note_ix != -1:
            note_end = pkg.find("\section", note_ix + 10)
            if note_end == -1:
                note_end = len(pkg)
            if note_ix <= m.start() < note_end:
                continue
        checked += 1
        sec = m.group(1)
        if sec not in secnums:
            rep.fail("1d-secs",
                     f"{PACKAGE}:{line_of(pkg, m.start())}: cites Article "
                     f"\\S{sec}, which does not exist (the Article has "
                     f"\\S1--\\S{max(int(s) for s in secnums if s.isdigit())})")
            continue

        # locality probe: does the surrounding verbatim text live in \S sec?
        pstart, pend = paragraph_bounds(pkg, m.start())
        probe = ngrams(normalize(pkg[pstart:pend]))
        if len(probe) < 5:
            # citation sits in a heading: the material it governs follows
            nxt = pkg.find("\n\n", pend)
            if nxt >= 0:
                nstart, nend = paragraph_bounds(pkg, nxt + 2)
                probe |= ngrams(normalize(pkg[nstart:nend]))
        if not probe:
            continue
        hits = {num: len(probe & g) for num, g in grams.items()}
        if hits.get(sec, 0) > 0:
            continue
        best = [num for num, h in hits.items() if h == max(hits.values())]
        if max(hits.values()) == 0:
            rep.info("1c-locality",
                     f"{PACKAGE}:{line_of(pkg, m.start())}: Article \\S{sec} "
                     f"citation not verifiable (no verbatim overlap; "
                     f"paraphrase or summary)")
        else:
            rep.fail("1c-locality",
                     f"{PACKAGE}:{line_of(pkg, m.start())}: text cited as "
                     f"Article \\S{sec} is verbatim from \\S{best[0]} "
                     f"('{article.section_title(best[0])}') -- "
                     f"{max(hits.values())} matching 8-grams there, 0 in "
                     f"\\S{sec} ('{article.section_title(sec)}')")
    rep.info("1d-secs",
             f"{checked} Article section references checked")


def ngrams(norm_text, n=8):
    words = norm_text.split()
    return {" ".join(words[i:i + n]) for i in range(len(words) - n + 1)}


# --- (1e) verbatim fidelity of the mirrored environments -------------------

MIRRORS = [
    ("thmE", "theorem", "1.1"),
    ("corbridge", "corollary", "1.2"),
    ("lemRT", "lemma", "3.2"),
    ("lemOD", "lemma", "4.4"),
]


def resolve_refs(text, labels):
    def sub(m):
        return labels.get(m.group(1), "??" + m.group(1))
    return re.sub(r"\\ref\{([^}]*)\}", sub, text)


def env_body(text, env):
    m = re.search(r"\\begin\{" + env + r"\}(?:\[[^\]]*\])?(.*?)\\end\{"
                  + env + r"\}", text, re.S)
    return m.group(1) if m else None


def check_verbatim_mirrors(article: Article, pkg: str, pkg_labels,
                           rep: Report):
    """(1e) statements the package claims to copy must still match."""
    checked = 0
    for env, kind, number in MIRRORS:
        obj = article.objects.get((kind, number))
        pkg_body = env_body(pkg, env)
        if obj is None or pkg_body is None:
            rep.warn("1e-verbatim",
                     f"cannot compare {env} with Article {kind} {number} "
                     f"(environment or statement not found)")
            continue
        art_body = body_at(article.text, obj["body_start"], obj["env"])
        if art_body is None:
            rep.warn("1e-verbatim", f"could not extract Article {kind} {number}")
            continue
        checked += 1
        a = normalize(resolve_refs(art_body, article.labels)).split()
        b = normalize(resolve_refs(pkg_body, pkg_labels)).split()
        if a == b:
            continue
        diff = [d for d in difflib.unified_diff(a, b, lineterm="", n=3)
                if d.startswith(("+", "-")) and not d.startswith(("+++", "---"))]
        # summarise as changed tokens
        removed = [d[1:] for d in diff if d.startswith("-")]
        added = [d[1:] for d in diff if d.startswith("+")]
        rep.fail("1e-verbatim",
                 f"{PACKAGE}: environment '{env}' claims to copy Article "
                 f"{kind} {number} verbatim but differs: Article has "
                 f"[{' '.join(removed) or '-'}], package has "
                 f"[{' '.join(added) or '-'}]")
    rep.info("1e-verbatim",
             f"{checked} mirrored statements compared token by token")


def body_at(text, start, env):
    m = re.compile(r"\\end\{" + env + r"\}").search(text, start)
    return text[start:m.start()] if m else None


# --------------------------------------------------------------------------
# (2) file pointers
# --------------------------------------------------------------------------

FILE_EXT = (".md", ".tex", ".py", ".pdf", ".lean", ".npz", ".npy", ".txt",
            ".log", ".json", ".toml", ".yml", ".yaml", ".sh", ".csv")


def looks_like_path(tok):
    if not tok or " " in tok.strip():
        return False
    tok = tok.strip()
    if tok.endswith("/"):
        return True
    if tok.lower().endswith(FILE_EXT):
        return True
    return False


def check_file_pointers(rep: Report, debug=False):
    pointers = []          # (source, line, token)

    for doc in MD_DOCS:
        text = read(doc)
        for m in re.finditer(r"`([^`\n]+)`", text):
            tok = m.group(1).strip()
            if looks_like_path(tok):
                pointers.append((doc, line_of(text, m.start()), tok))

    for tex in (ARTICLE, PACKAGE):
        text = read(tex)
        for m in re.finditer(r"\\texttt\{([^}]*)\}", text):
            tok = (m.group(1).replace("\\allowbreak ", "")
                   .replace("\\allowbreak", "")
                   .replace("\\_", "_").replace("\\%", "%").strip())
            if looks_like_path(tok):
                pointers.append((tex, line_of(text, m.start()), tok))

    seen = set()
    checked = 0
    for src, line, tok in pointers:
        key = (src, tok)
        if key in seen:
            continue
        seen.add(key)
        checked += 1
        if resolve_pointer(tok, src):
            continue
        hint = basename_hint(tok)
        if hint:
            rep.warn("2-files",
                     f"{src}:{line}: file pointer `{tok}` resolves only by "
                     f"basename -- the file lives at `{hint}`")
        elif is_shorthand(tok):
            rep.warn("2-files",
                     f"{src}:{line}: file pointer `{tok}` does not exist "
                     f"[prose shorthand?]")
        else:
            rep.fail("2-files",
                     f"{src}:{line}: file pointer `{tok}` does not exist")
    rep.info("2-files",
             f"{checked} distinct file pointers checked across "
             f"{len(MD_DOCS)} markdown docs and 2 tex files")


def resolve_pointer(tok, src):
    """Resolve against the repo root first, then the citing file's directory."""
    import glob
    for base in (REPO, os.path.join(REPO, os.path.dirname(src))):
        path = os.path.join(base, tok)
        if os.path.exists(path):
            return True
        if any(c in tok for c in "*?[") and glob.glob(path):
            return True
    return False


def is_shorthand(tok):
    """e.g. `zeros3/4/5.txt` -- a prose contraction, not a real path."""
    return bool(re.search(r"\d/\d", tok))


def basename_hint(tok):
    base = os.path.basename(tok.rstrip("/"))
    if not base:
        return None
    for root, dirs, files in os.walk(REPO):
        dirs[:] = [d for d in dirs if d not in (".git", ".idea", "__pycache__")]
        if base in files or base in dirs:
            rel = os.path.relpath(os.path.join(root, base), REPO)
            return rel if rel != tok else None
    return None


# --------------------------------------------------------------------------
# (3) \ref / \label
# --------------------------------------------------------------------------

def check_refs_labels(rep: Report):
    all_labels = {}
    for tex in (ARTICLE, PACKAGE):
        text = strip_comments(read(tex))
        labels = {}
        for m in re.finditer(r"\\label\{([^}]*)\}", text):
            lbl = m.group(1)
            if lbl in labels:
                rep.fail("3-refs",
                         f"{tex}:{line_of(text, m.start())}: duplicate "
                         f"\\label{{{lbl}}}")
            labels[lbl] = line_of(text, m.start())
        all_labels[tex] = labels

        n = 0
        for m in re.finditer(r"\\(?:eq)?ref\{([^}]*)\}", text):
            n += 1
            if m.group(1) not in labels:
                rep.fail("3-refs",
                         f"{tex}:{line_of(text, m.start())}: "
                         f"\\ref{{{m.group(1)}}} has no matching \\label")
        rep.info("3-refs", f"{tex}: {n} \\ref against {len(labels)} \\label")
    return all_labels


# --------------------------------------------------------------------------
# (4) PLAN.md checkbox hygiene
# --------------------------------------------------------------------------

DATEISH = re.compile(
    r"\b\d{1,2}\s?/\s?\d{1,2}\b"          # 13/8, 14-15/8
    r"|\b20\d\d-\d\d-\d\d\b"              # 2026-08-15
    r"|\bday\s?\d\b"                      # day 2
    r"|\bnight\b|\bevening\b|\bmorning\b"
    r"|\bc\d{1,2}\b"                      # cycle marker c21
    r"|\bv\d+\.\d+\b",                    # version stamp v0.4
    re.I)


def check_plan_boxes(rep: Report):
    text = read("PLAN.md")
    open_n = closed_n = 0
    undated = []
    for i, line in enumerate(text.splitlines(), 1):
        m = re.match(r"\s*-\s\[( |x|X)\]\s*(.*)", line)
        if not m:
            continue
        body = m.group(2)
        if m.group(1) == " ":
            open_n += 1
            continue
        closed_n += 1
        # a continuation line may carry the date; grab the whole item
        item = body
        for cont in text.splitlines()[i:]:
            if re.match(r"\s*-\s\[| {0,3}#|^\s*$", cont):
                break
            item += " " + cont.strip()
        if not DATEISH.search(item):
            undated.append((i, body[:72]))
    rep.info("4-plan",
             f"PLAN.md: {closed_n} closed, {open_n} open "
             f"({closed_n + open_n} boxes total)")
    for line, body in undated:
        rep.warn("4-plan",
                 f"PLAN.md:{line}: closed box without a date-ish token: "
                 f"\"{body}\"")
    if not undated:
        rep.info("4-plan", "every closed box carries a date-ish token")


# --------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--debug", action="store_true",
                    help="print reference classification decisions")
    ap.add_argument("--strict", action="store_true",
                    help="treat warnings as failures")
    ap.add_argument("--no-pdf", action="store_true",
                    help="skip the compiled-PDF cross-check")
    args = ap.parse_args()

    rep = Report()

    article = parse_article()
    self_test_parser(article, rep, use_pdf=not args.no_pdf)

    pkg = strip_comments(read(PACKAGE))
    pkg_labels = {}
    for m in re.finditer(r"\\label\{([^}]*)\}", pkg):
        pkg_labels[m.group(1)] = ""
    # resolve package section labels to their own numbers for \ref comparison
    idx = 0
    for m in re.finditer(r"\\section\*?\{|\\label\{([^}]*)\}", pkg):
        if m.group(0).startswith("\\section") and not m.group(0).startswith("\\section*"):
            idx += 1
        elif m.group(1) is not None and m.group(1).startswith("sec:"):
            pkg_labels[m.group(1)] = str(idx)

    if args.debug:
        print("Article numbering recomputed from", ARTICLE)
        for num, title, label, _s, _e in article.sections:
            print(f"  \\S{num}  {title}   [{label}]")
        for (kind, number), obj in sorted(article.objects.items(),
                                          key=lambda kv: (kv[0][1], kv[0][0])):
            print(f"  {kind.capitalize()} {number}  {obj['title']!r} "
                  f"[{obj['label']}]")
        print()

    check_object_refs(article, pkg, rep, debug=args.debug)
    check_declared_names(article, pkg, rep)
    check_section_refs(article, pkg, rep, debug=args.debug)
    check_verbatim_mirrors(article, pkg, pkg_labels, rep)
    check_file_pointers(rep, debug=args.debug)
    check_refs_labels(rep)
    check_plan_boxes(rep)

    # ---------------- report ----------------
    print("=" * 74)
    print("zeta-explorations consistency report")
    print("=" * 74)

    def dump(title, items, bullet):
        if not items:
            return
        print(f"\n{title} ({len(items)})")
        print("-" * 74)
        for group, msg in items:
            print(f"{bullet} [{group}] {msg}")

    dump("FAILURES", rep.fails, "!!")
    dump("WARNINGS", rep.warns, " *")
    dump("NOTES", rep.infos, " -")

    print()
    print("-" * 74)
    print(f"{len(rep.fails)} failure(s), {len(rep.warns)} warning(s).")
    bad = rep.fails or (args.strict and rep.warns)
    print("RESULT: " + ("FAIL" if bad else "PASS"))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
