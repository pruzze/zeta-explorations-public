# Verdict — hostile review of CARLEMAN-NOTE.tex (25 Aug 2026)

Reviewer: fresh Fable agent, REFUTE stance, permitted the note, the HY
v2 PDF, and our constant scripts. **Verdict: SOUND-WITH-EDITS — no
mathematical error found.** Every estimate re-derived from scratch,
every constant recomputed independently, every reference into HY v2
checked against the paper's extracted text.

## What survived unaided

- **The Fourier–Laplace estimate (§4)**: m-fold parts exact; the
  optimization chain airtight (log²2 = 0.4805 > 0.48 is the hinge);
  the floor in m = ⌊c₁Ω(D′)⌋ loses at most a factor e, covered by C₁;
  the m = 0 branch does not break. Brute-force comparison against the
  true minimum over m at D′ ∈ {1,…,10¹²}: **zero failures**.
- **The lattice inequality 2Ω(D+2πj) ≥ Ω(D)+Ω(2πj)**: true, and for a
  better reason than the note gave — it follows from monotonicity
  alone (Ω(D+y) ≥ max(Ω(D),Ω(y)) ≥ ½(Ω(D)+Ω(y))), no superadditivity
  needed. 200 000 adversarial pairs over 15 orders of magnitude:
  minimum slack 3.7e−6, equality only at (0,0).
- **Denjoy–Carleman direction stated correctly** — the classic sign
  trap avoided; and the note firewalls itself by never invoking the
  theorem (§3 constructs the cutoffs explicitly).
- **The §11 preservation of C_MT — the load-bearing claim — HOLDS.**
  HY's convergence argument uses no class property whatsoever; our
  cutoffs match their support/plateau/range/parity exactly (p+δ =
  1/2−1/n, p−δ = 1/2−2/n, consistent with their n ≥ 5).
- **c₀ reverified**: S₀ ∈ [1.888001876, 1.888001877], c₀ ∈
  [0.529660490, 0.529660491]; both tail-bracket inequalities checked
  analytically.
- **Every HY reference accurate** — roughly thirty numbered results,
  displays and page references checked one by one.
- **The Lean claim is exactly right**: only w1_*, lens_*, kbox* are
  stamped; no Carleman formalization exists, and the note says so.

## The three edits, applied

1. **The algebra lemma's local/global gap.** (v*_λ)^{1/2} lies in the
   class only on [−1/2,1/2] — outside, cos changes sign and the square
   root is not even defined. The application is valid (supp ζ_n is
   compactly inside, Leibniz is pointwise, derivatives vanish off the
   support) but the hypotheses were not literally met as written. One
   paragraph added.
2. **The enumeration, now half-armored — the referee's best
   contribution.** Two further textual occurrences added (§5's title
   and its standing-assumption display). More importantly: since
   C ⊂ G^s for every s > 1, **any** consumer of (2.5.1) our
   enumeration may have missed is still satisfied by a Carleman
   window. That converts the class half of our weakest step from
   "trust our reading" into a theorem, leaving only the floor half.
3. **C₂ given as computed**: 101.85, not "≤ 102" (the margin was only
   0.15%, so the authors should have the actual figure).

## Least robust steps, named by the referee even absent error

1. Completeness of the *floor*-consumer enumeration (the half the
   containment argument does not armor). Mechanical sweep found
   nothing missed, but it is a claim about a 35-page text.
2. HY (9.2.8)'s silently absorbed (T+1)^{24λ} — the one place the note
   corrects their bookkeeping while importing it.
3. (Now fixed by edit 1.)

One provenance note: our own referee notes' Part B called the Carleman
class "slightly larger" than Gevrey; the note correctly says smaller.
If the authors still hold Part B they may query it — the note's
direction is the right one.

Post-edit state: 14 pp, compiles clean, all three edits verified
present in the built PDF.

---

## CORRECTION (25 Aug 2026, after the OpenAI cross-review and adjudication)

Two statements above are hereby corrected:

1. **The (9.2.8) absorption claim was wrong.** This review asserted —
   and claimed to have confirmed against the display — that HY (9.2.8)
   silently absorbs a (T+1)^{24λ} factor. The adjudicated re-reading
   (four independent textual witnesses: the far-line sum starting at
   n ≥ Q−1, the shell count Q+log(n+3), the e^{−cQ^{2α}} sentence, and
   (n+1)^{24λ} ≥ |γ|^{24λ} under absolute shells) shows HY indexes
   shells by ABSOLUTE ordinate; their display is exactly correct and
   absorbs nothing. The T-factor is an artefact of OUR shifted shell
   index. "Least robust" item 2 above is thereby resolved against this
   review, and the line "every HY reference accurate" is qualified
   accordingly.
2. **"SOUND-WITH-EDITS" was too generous on the status section**: the
   containment statement this review itself introduced as edit 2 was
   literally false as transcribed (C(C,R) without a compact-support
   restriction; counterexample f ≡ 1). Caught by the OpenAI pass,
   repaired in patch P6.

Full adjudication: carleman-critique-verdict.md. Lesson recorded: a
reviewer's "confirmed against the display" is itself a claim requiring
source verification — reviewer confidence is not evidence.
