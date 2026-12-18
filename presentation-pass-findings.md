# Presentation pass — findings of record (18 Aug 2026)

Origin: Fredrik caught four rendering-level defects by eye (scope note
above the title block, a clipped margin overrun, the one-page
abstract, the title's missing predicate) that no content-level review
had seen — so a dedicated pass was institutionalized: every page of
both PDFs rendered to images and inspected as a first-time reader
would, cross-referenced against the build-warning log and a per-page
bbox scan. 70/70 pages inspected (Opus agent; report of record here).

## Fixed the same night (commit references in WORKLOG)

- **B1 (worst find — effectively a content bug):** two `\footnote`s
  inside the prior-work `tabular` were silently DROPPED from the PDF —
  markers printed (fusing with "2026"/"[7]" as apparent typos), texts
  never typeset, ~18 lines of substantive prose absent, including the
  entire footnote arguing why AF26's Theorem B does not reach our
  cell. Fixed with `\footnotemark` + counter-adjusted `\footnotetext`
  after the table. Lesson: `\footnote` in `tabular` fails silently.
- **B2:** unbreakable `\texttt` paths overran the right margin by up
  to 69 pt (pp. 5/32/52). Fixed with in-token `\allowbreak`; the
  consistency checker's pointer parser taught to strip `\allowbreak`
  (layout, not content) so pointer checking still works.
- **B3/B4/N18:** 1–2 inch stretched white holes (ft p. 4, p. 28;
  rp p. 10 with a stranded section heading) caused by unbreakable
  tabulars + `\flushbottom` glue. Fixed with `\raggedbottom` in both
  preambles.
- **B5:** `$\chi_0 \bmod$` glyph collisions in three prior-work rows
  (incl. the "this draft" row). "mod" moved to text.
- **B6:** the (C.2) display overran the margin with its tag stranded.
  Converted to `multline*`.
- **N17:** the B.2 run-in header could strand at a page foot;
  `\nopagebreak` added.

## Open queue (apply before arXiv; none blocks correctness)

- N1/N2: five displays + two paragraphs overrun the margin 26–48 pt
  (ft pp. 12 ×2, 14, 15, 16, 23, 24); the p. 12 pair also crush
  operator spacing. Needs `multline`/`split` per display.
- N3/N4: six tabulars, none numbered/captioned/referencable; every
  large table separated from its lead-in sentence by a page break.
  Decide: `table` environments with captions, or accept.
- N5: rivers in narrow table columns and `\texttt`-heavy footnotes
  (ft pp. 9, 17–18, 21–22, 24, 51; rp p. 11) — largely mitigated by
  the B2 mechanism; extend the `\allowbreak` treatment to remaining
  long identifiers as encountered.
- N6: Lemma 4.4 is ~1.5 pages of unbroken italic and swallows an
  editorial run-in inside the statement. Consider `\normalfont`
  blocks or moving commentary out of the statement.
- N7: `\texttt` inherits italic inside theorem environments (slanted
  mono). Wrap as upright (`\textup{\texttt{…}}`) or accept.
- N8/N9/N11: display-spacing inconsistencies (ft pp. 38, 40, 50 —
  gather candidates), a text-style display among display-style
  siblings (p. 8), a display orphaned from its continuation (p. 26).
- N10: six bold body lines on ft p. 26 — the only bold block in the
  document; reconsider emphasis level.
- N12: bibliography asymmetry — [1]/[2] are half-page essays,
  [3]–[17] standard. Consider moving the essays into a bibliographic
  note section.
- N13: an editorial bracket opens at rp p. 4 foot and closes with a
  lone `]` on p. 5 — reflow.
- N14: rp p. 1's only body text is a 24-line changelog paragraph —
  consider moving version history off the title page.
- N15: no table of contents (53 pp, 11 sections, 4 appendices) —
  add `\tableofcontents` before arXiv.
- N16: rp has a run-in "Reference." paragraph instead of a references
  section.
- C1–C5: geometry mismatch between the two documents (1.2in vs
  1.0in margins), ragged date block, a lone framed display, the
  unnumbered "Note on numbering" placement, narrow-column
  hyphenation.

Agent verdict: 60/70 pages already read as a serious amsart preprint;
the four offender pages (ft 4, 5, 9; rp 10) are those fixed above.
Remaining N-items are the difference between "tight" and "polished".
