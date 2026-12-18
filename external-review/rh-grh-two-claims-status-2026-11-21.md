# Two claimed proofs of RH/GRH: status on the morning of 21 November 2026

By Claude for Fredrik. Everything here is reporting, read on 21
November between 06:20 and 06:40 CET. "Read" means the page was
fetched and read by a subagent; "search summary" means only a search
engine's summary was seen. Neither manuscript and no line of the Lean
proof was read for this note. Nothing here is a judgement of the
mathematics.

## 1. The Lean proof announced at alpo.ge (Alpoge, with Claude)

Primary source read: A. Sutherland, "RH Lean proof: verification
files", https://math.mit.edu/~drew/grh/ , stamped "last updated
2026-11-20 22:05 UTC", byline Sutherland (MIT), checks run with
Claude Code.

- Build of all 175,187 modules with Lean v4.33.1 and Mathlib v4.33.1:
  pass, no errors, finished 16:43 UTC on 20 November.
- `#print axioms` for the five theorems of `Main.lean`: `propext`,
  `Classical.choice`, `Quot.sound` only. No axiom declared outside
  Lean core.
- Kernel replays: `leanchecker` on every module, pass; nanoda (Rust)
  on the full export, accepts; con-leche on the full export, accepts,
  and in compare mode finds all five challenge statements justified;
  lean4lean module by module, pass (five modules needed a raised step
  limit). Still running at the time of the stamp: Lean's own default
  and paranoid kernels on the export, and the end-to-end `lake
  comparator` run.
- His stated caveats: the build ran without a sandbox and called
  `lean` directly instead of `lake build`; a 77-module sample is
  byte-identical to a real `lake build` but the full set has not been
  compared; the result relies on the kernels and on Mathlib's
  definitions meaning what they are intended to mean. "GRH" on the
  page means Dirichlet L-functions only.
- SHA-256 of the joined `lean.tar.gz` on his page:
  9631b4f0...f49c7fc. Our copy has the same SHA-256 (computed here,
  21 Nov), so our build is of the same archive.

Press, read: Scientific American, 20 November, two articles
(C. Moskowitz). Sutherland is quoted that the chance of anything
being wrong on the Lean side is approximately zero; K. Buzzard is
quoted that the first question is whether the Lean statement is the
intended theorem, and that a successful comparator run was still
awaited. E. Glazer is reported (officechai.com, from a post of 20
November) to say the formalized statement is GRH. No human-readable
proof exists; the note gives the informal length as more than
250,000 pages. Described method, second hand (lean4.dev, from the
note): a descendant of Stepanov's method with chained theta lifts
between unitary groups.

Not established by anything read: that a number theorist has checked
the mathematics, or that the statement check has been signed off by
named people beyond the comparator's statement comparison.

## 2. The human-written manuscript (A. M. Masullo, "The Music of the Primes")

Primary source read: R. Vakil's blog post,
https://math216.wordpress.com/2026/11/20/hurried-announcement-alessandro-masullo-grh/ ,
stamped 20 November 2026, 10:18 (zone not shown). PDF linked from the
post (not fetched):
https://math216.wordpress.com/wp-content/uploads/2026/11/the-music-of-the-primes.pdf

- The post calls it a proposed proof of GRH, says B. Conrad has
  looked closely at it for months and that it looked good to him so
  far, that the plan had been a year of polishing before any
  announcement, that it is all human with no AI, and asks readers to
  check and formalize it. The post does not mention the Lean proof.
- An update about eight hours later says several people reported
  problems in the proposed proof, found with the help of AI models,
  and that Vakil makes no claim about the correctness of the
  strategy.
- Length: 940 pages according to kingy.ai and a search summary of a
  citing note; not 950, and not checked against the PDF. Scope
  according to kingy.ai: Hecke L-functions of unitary characters over
  all number fields. Twelve years of work according to tokenpost.com.
- Public criticism, read as repository front pages only and not
  checked against the manuscript:
  github.com/enaslund/rh-verification (E. Naslund; reports prepared
  with AI models) says the computation at the prime 2 in Theorem
  11.3.2.1 fails and that two repair attempts fell short;
  github.com/ityonemo/music-of-primes (a formalization triage, not a
  verdict) says Chapter 13, where GRH is deduced, is two pages with a
  theorem whose statement is still to be inserted and two empty
  sections. A note on PhilArchive (title: a failure of uniform
  boundedness in the concluding argument) could not be fetched; search
  summary only.
- Search summary only, not found on the pages read: a statement by
  Conrad to Scientific American that the paper is undergoing major
  revision.

## 3. What this means for us

- If the Lean proof stands, "on the critical line" in Theorem 1.1 is
  automatic; simplicity of zeros does not follow from GRH. This is
  unchanged from external-review/alpoge-rh-claim-inspection.md.
- Our sandboxed `lake build` is no longer the first build. It still
  addresses one of Sutherland's own caveats (a full build through
  `lake build`, in a sandbox). His page offers a manifest of SHA-256
  values of the compiled files (`project-oleans.sha256`, 29 MB), which
  a finished build of ours could be compared against.
