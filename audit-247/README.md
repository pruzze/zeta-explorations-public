# audit-247 — the end-to-end chain audits of Version 2.4.7 and the corrections executed as 2.4.8

Mode (6–7 September 2026): after three real defects of 2.4.6/2.4.7 had
all sat in the seam between a lemma and the theorem (a per-site
heuristic where a proved inequality should have been used; a buffer
charge of 4D₀/T where the theorem's quantity costs 6D₀/T; an
over-precise remainder), four hostile Fable readers each followed ONE
quantity from where it is first bounded to where it is used,
rewriting the chain as a derivation with every constant, and a fifth
read the PDF cold as a journal referee with no repository access.

- `CHAIN-A-simple-zeros.md` — avg N^s_0(T,2T)/avg N from Lemma 3.2 to
  Theorem 1.1, the explicit display and A8. FATAL 0, SERIOUS 1 (the
  scale of the congruence term), MINOR 5, TASTE 3.
- `CHAIN-B-distinct-zeros.md` — avg N_d/avg N (the 5/6 clause). FATAL 0,
  SERIOUS 0, MINOR 3, TASTE 5; every number recomputed to 30 digits.
- `CHAIN-C-second-moment.md` — avg ‖Ĝ‖²_F = m(λ) avg N (1 + o(1)) with a
  three-scale ledger and a 15-row table of every error term. FATAL 0,
  SERIOUS 1 (the same scale defect, found independently), MINOR 6,
  TASTE 5 — among them the B.6 envelope defined with two branches but
  accounted with three, and the missing taper term J_T.
- `CHAIN-D-thresholds.md` — A1–A8, Table 2, the corollary's
  inheritance, D.7 and the T-gates. FATAL 0, SERIOUS 0, MINOR 5,
  TASTE 7; every printed number recomputed; the T-gate list complete
  once the tail passage's √(Tl) is added.
- `COLD-READ.md` — the cold referee reading of the 2.4.7 PDF (only the
  PDF and the two arXiv papers; no repository access). A 0, B 6, C 17,
  D 8; Part I "proved on the page" after re-deriving every lemma;
  major revision. Its B-class items: Part II unproved (known); the B.6
  envelope and the scale of Lemma 4.4's rate (found by Chains A/C the
  same night); the source-numbering convention; the uniformity-in-T
  completeness; and, new, **the positioning against Hua–Yang**: their
  Section 7 evaluates the family second moment by exact orthogonality
  below the modulus and bounds the class nm ≡ 1 by the
  partial-permutation Cauchy–Schwarz argument of their (7.9)–(7.10),
  which is the involution argument of Lemma 4.4 (24 August, before
  ours of 5 September); the article had said their prime side proceeds
  "by different means". Verified at source and corrected in 2.4.8 with
  attribution.
- `VERIFY-248.md` — the hostile verification of the 2.4.8 batch.
- `scripts/` — the auditors' recomputation scripts (mpmath/numpy,
  written from the manuscript's definitions and compared with
  audit-242/scripts).

The scale defect: Lemma 4.4's bound 4πbL(L+2) lives on the scale of
the reduced second moment M̄ (main term (b/2π)LTl²); the certificate's
‖Ĝ‖²_F is M̄/(a²L²). The versions through 2.4.7 divided the bound by
avg N ≍ Tl/2π directly and printed the rate 8π²λ(λl+2)/T ≍
(log q)^{−1−ε₀}; the correct rate is 8π²(λl+2)/(a²λl²T) ≍
(log q)^{−3−ε₀}, a factor a²L² (≈ 7·10³ at log q = 100) smaller. Safe
direction: Theorem 1.1, the display and A8 were valid as upper bounds;
but the crossover moduli, "the same order as the trace error" and the
A8 roots described a phantom. The 16π(log q)^{−ε₀} term of the versions
through 2.4.5, which set q₀(0.5) = 10^3357 through A8, carried the same
mis-scaling. Corrected in 2.4.8 (audit-242/V246-changes.md, "Version
2.4.8").

Nothing in this directory is cited by the article; it is the audit trail.
