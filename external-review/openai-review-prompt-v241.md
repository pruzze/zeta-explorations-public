# Review prompt for the OpenAI review of deposit 2.4.1 (prepared 23 Aug 2026)

Paste-ready introduction below the line. House protocol for the returned
review: applied SELECTIVELY — every claim verified against the sources
first, rejections reasoned, assessment recorded in a *-critique.md.

---

You are being asked to review a mathematics research deposit, adversarially.

**What this is.** An AI-assisted research project (Anthropic's Claude
under the direction of Fredrik Prüzelius, an independent software
engineer; the division of labor is documented in the manuscript's
methodology section). The main claim: for large primes q, at least
2/3 − O(1/log log q) of the zeros of the Dirichlet L-functions L(s,χ),
averaged over the q−2 non-principal characters mod q, in windows at
polylogarithmic height (log q)^{2+ε} ≤ T ≤ (log q)^A, are simple and
lie on the critical line — unconditionally. 70 supporting lemmas are
machine-verified in Lean 4. Nothing has been refereed by a human
expert; that is precisely the gap this review is asked to help fill.

**What version 2.4.1 contains.**
1. `family-theorem-v2.4.1.pdf` — the manuscript (57 pp). Content is
   frozen at version 2.4 (19 Aug) while an expert round is in
   progress; 2.4.1 changes only the version stamp and a deposit-DOI
   correction on the title page. This is the refereed object.
2. `review-package-v7sync.pdf` — a 19-page package built for a
   specialist's attack: exact statements, the load-bearing lemmas, an
   inventory of everything imported from Alpöge–Furman
   (arXiv:2608.13637), and five questions ordered by where the
   argument most plausibly breaks.
3. The repository snapshot — the full audit trail: every found error,
   every adversarial review round, all numerics and the Lean
   development. NEW in this version is the directory
   `experiment-height-axis/` (start with its README.md for reading
   order): a verified-as-candidate analysis showing the theorem's
   window floor can be lowered from (log q)^{2+ε} to (log q)^{1+ε},
   via (i) a restatement of Lemma 4.4 at its proof's true endgame
   strength, (ii) explicit band-limited window constructions replacing
   the Gevrey-2 ramp, (iii) a two-sided barrier theorem (margin
   D₀ ≍ L is optimal for every admissible window), and (iv)
   Proposition W1: the same-sign congruence sum is ≤ (8+6√2)(1+o(1))·log q
   uniformly in X < q/2, by Weil's Kloosterman bound and the
   Nicolas–Robin divisor bound. "Verified-as-candidate" means:
   survived review by independent AI instances instructed to refute
   (two of the author-instance's own claims WERE refuted during the
   campaign and the refutations are recorded); it does NOT mean
   human-refereed or integrated into the manuscript.

**Our purpose.** We want this broken if it can be broken. The most
valuable possible output is a single sentence of the form "step X on
page Y fails because Z", with the computation. Second most valuable:
a verdict per component (manuscript §4–§5; Proposition W1;
TAIL-REWRITE.md) with the exact statements you checked and how. Praise
is not useful; hedged summaries are not useful; verification is.

**Suggested attack order.**
1. Proposition W1 (`experiment-height-axis/WALL1-EXPLORATION.md` +
   `VERDICT-W1.md`, errata included) — newest, sharpest claim, fully
   self-contained, two classical imports.
2. The envelope-generic tail lemma (`TAIL-REWRITE.md`) — its §3 was
   refuted once already and repaired; check the repair.
3. The manuscript's Lemma 4.4 (case analysis, congruence classes) and
   §5 assembly — the review package's five questions point at the
   load-bearing steps.
4. The barrier claim (VERDICT-V2.md) — is the two-sided linear-D₀
   wall argument airtight, including the log-integral budget step?

Please verify against the actual files rather than summarizing them,
show your computations, and state plainly when you are uncertain.
