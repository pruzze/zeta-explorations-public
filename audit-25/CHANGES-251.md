# Version 2.5.1: the change record

Note, 21 November 2026: the draft described here was renamed Version
2.6 (Fredrik's decision). The explicit rate of section J1 changes the
statement of Theorem 1.1, Corollary 1.2 and the Montgomery-Taylor
theorem and every threshold of Table 2, which is more than a
corrective third digit. The file name and the text below keep the
name 2.5.1; "2.5.1" below means the draft now stamped 2.6. Added on
21 November: the remark on Connes's spectral realisation at the
end of Section 3 (section "Connes remark" at the end of this file).

16 November 2026, night. Baseline: Version 2.5 as deposited
(doi:10.5281/zenodo.24264790, build 73dc454). Version 2.5.1 corrects
statements of 2.5 that were false or unproved as printed, and (section
"J1: explicit rate" below) replaces the bandwidth 1 - 1/loglog q by
1 - C loglog q/log q with C >= 2 + eps0 fixed. The corrections touch
none of Theorem 1.1, Corollary 1.2, Lemma 3.2, Lemma 4.4 and the
statement of Lemma F; the bandwidth change alters the rate of
Theorem 1.1, Corollary 1.2 and the Montgomery-Taylor theorem, the
printed form of conditions A2, A5 and A8, and every threshold of
Table 2.

Origin: the six local points and four proof checks of an external
report on the 2.5 draft (external-review/arxiv-andringsforslag-v25.pdf;
first reading in external-review/openai-critique-arxiv-v25.md).
Process: a hostile Fable referee read the deposited text against them
(REVIEW-251.md); the same referee drafted the corrections as a patch
of 29 hunks with notes (BATCH-251-NOTES.md, one entry per change, with
the deleted-fact ledger; scripts-251/ holds its numerical checks); a
second Fable reader who had not written the patch verified it hunk by
hunk; I read the whole patch, applied it, and applied the second
reader's eight corrections.

## What changed

Statements:

- Proposition 5.1(e): the tail is θ_0 ≪_{K,ε_0} (log q)^{−K} for every
  fixed K (2.5 printed "≤", false at the threshold itself).
- Proposition 5.1(f) and Proposition 7.1: an upper bound for
  |E_1| + |E_2| and for the relative error, in place of ≍. No
  two-sided bound was ever proved, and in the model ν ≡ 1 the lower
  bound fails. In Proposition 7.1 the bound for E_2 carries l² in
  place of B̄_I², the supremum B̄_I is over |τ| ≤ 4T (the region
  Δ ≤ 2T reaches 4T), B̄_I² ≤ l²/4 holds for l ≥ 63 (2.5: l ≥ 60 with
  the supremum over 2T), and Ψ_0 ≪ log L.
- Proposition 7.3(b): a q-free O(τ^{−2}); the value 0.02981 is
  labelled numerical and is not used.
- The status clause of the Montgomery–Taylor theorem (Appendix D): it
  inherits Propositions 7.1–7.3 "as stated, with the window constants
  of D.6" (2.5: "unchanged, those items being profile-free").

New mathematics, both verified by the second reader:

- Appendix B.6: the bound for E_2 is derived (about twenty lines, one
  new display), following the source's proof of its Lemma 5.4 with
  B̄(τ) ≤ l/2 + log⁺(|τ|/4T).
- Appendix B.3, Step 6: |μ_κ(τ) − (1/2π) log(q|τ|/2π)| ≤ 0.36 for
  |τ| ≥ 1 from Binet's second formula, in place of an unproved
  "≤ τ^{−2}" that was also too weak near |τ| = 1 for the constants of
  Lemma F(iv).
- Appendix D.7: 1/a ≤ 2 for the product window, from
  a ≥ (1 − 2/L) cos(1/√2) ≥ 0.5068 (L ≥ 6, λ ≤ 1), and the
  monotonicity of a in L and λ from its integral form.

Wording that was false as printed:

- Section 1: I_b is defined by its integral, 7.0298584066…·10⁻³ (2.5
  printed the rounded 7.0299·10⁻³ inside the definition); "≤" for the
  rounded 6.56·10⁸ and 7.24·10⁸ (three and one places, Table 2 among
  them).
- Section 3: "(1+wr)² is (1+w)²r²(1+O(1/D_0))" replaced by the true
  "at most (1+w)²r²".
- Section 4: b is not L-independent; the remark after it no longer
  says that b cancels.
- Section 5: the proof of Proposition 5.1 now lists the (R3) and (R4)
  errors, which its "remaining inputs" sentence omitted.
- Section 6 and B.5, B.6: the majorant is l + log(2 + |τ|/T) on the
  line, not "fully uniform in τ"; the growth is absorbed by the r^{−2}
  branch of the envelope, not by the Gevrey envelope; E_1 lives on
  I × I; the lattice-tail sentence states the bound, not a two-sided
  size.
- Appendix D: the constants that move in the variant are named (C_ϱ,
  C_2, a, b); "no change of constant", "Ψ_0 … unchanged", "that one
  substitution and no other", "A8's left-hand side is window-free",
  "Nothing consumes its value" and "profile-free" are corrected; the
  sentence that the rate constant 0.704570 cannot be improved by any
  profile change is removed (ledger: (d), not proved, and false if the
  profile may vary on scale 1/L; the constant itself stays).
- Appendix E: "what q_0 provides is that the statement is non-vacuous"
  replaced: q_0 marks the point from which A1–A8 hold under the
  constants as they stand and certifies no positive lower bound there.

Review package: the I_b display and six passages that quoted the
withdrawn forms follow the corrected text; a scope note for 2.5.1.

## Verification of the batch

The second reader's verdict: the new mathematics is sound (each of
its six items CORRECT, with the constants rederived: 0.4775 ≥ 1/2π +
1/π, 1.34 ≥ (5 + log 4)/2π + 1/π, 1.41/0.0225 = 62.67; Binet at 30
digits; the true supremum of the archimedean remainder on |τ| ≥ 1 is
0.0298048). Its eight findings, all applied:

1. The first draft printed I_b as 7.02985840661…, a rounding up shown
   as a truncation; the value is 7.029858406609…. Now 7.0298584066….
2. "Therefore" in the lattice-tail sentence did not follow; reworded.
3. The O(L² log L) of (R4) is in paragraph D of the proof of the
   source's Proposition 5.6, not in its statement; cited so.
4. Five residual "profile-free"/"window-free"/"b cancels" claims.
5. "the explicit Stirling remainder of Proposition 7.3(b)" in Section 4.
6. "a is increasing in L" was unproved; the integral form added.
7. A local a in B.3 collided with a = L⁻¹∫φ²; renamed α.
8. Pre-existing: B.5 said that E_1 is over an unbounded region.

These eight corrections were written by the second reader and checked
by me against the text (the definitions of c, φ_MT and a in D.1 for
item 6); they have not been read by a third reader.

Not verified by either reader: the remainder supremum and a_MT(6) are
quadrature and grid values, not interval arithmetic; the source's
Propositions 5.5–5.7 were checked for error arithmetic only; the
Alpöge–Furman PDFs only for the statements consulted; the Lean build
was not rerun (no Lean file changed; the hypothesis hstirling carries
the "+5" form that Step 6 still proves).

## Mechanical gates (16 November, 01:24)

- scripts/math_freeze_check.py against the deposited 2.5: 12 frozen
  blocks changed and one added, all intended: the I_b display; the
  three displays of the end-effect ratio and accounting; the two
  displays of the E_1, E_2 bounds; the new display of the E_2 chain;
  Propositions 5.1, 7.1, 7.3; Tables 2 and 3; the status clause of the
  Montgomery–Taylor theorem. Theorem 1.1, Corollary 1.2 and every
  lemma statement are not among them. Review package: the I_b display.
- scripts/prose_lint.py: output identical to 2.5's.
- scripts/check_consistency.py: PASS, 0 failures, 41 warnings.
- tectonic: both documents build without errors, undefined references
  or overfull boxes; 50 and 22 pages (2.5: 49 and 21).

## External review and last batch (16 to 17 November)

An external AI reviewer read 2.5.1 on a directed brief
(external-review/openai-review-prompt-v251.md; its report:
openai-report-v251.md; assessment: openai-critique-v251.md): 20 of 24
items CORRECT, among them the derivation of the E_2 bound, Binet's
0.36, l >= 63 and that no threshold moves. Its findings were checked at
source and led to a last batch, read by a hostile Fable reader who had
not written it (REVIEW-251-BATCH2.md, two rounds). What changed:

- Section 4: b is chi-independent and depends on q only through L
  (the first batch had struck "L-independent" and left
  "q-independent"). The same in the review package, and D.7's
  sentence on the limit of b no longer says "remains".
- Appendix D.7, condition A8: 2.5 said the variant's budget is the
  larger "exactly when" log log q > 3.1005. That is the crossing of
  the two first-order forms. New display: H* - H = m - m* is a series
  in theta = lambda/sqrt 2 with positive coefficients, so the budget
  of the variant is the larger for every lambda in (0, 1], by at most
  H*(1) - H(1) = 0.0058340...; the crossing of the first-order forms
  is kept and named as such. Ledger: the two linearisations printed as
  equalities and "and not below it" are deleted as false; nothing true
  is lost. The sentence after it now says that the variant raises the
  budget by less than 0.006.
- D.5: m(1) - m*(1) = 0.0058340... (2.5 and earlier: 0.0058341, a
  wrong last digit).
- D.7, condition A7: the formula Delta l = 16 log kappa_MT/(lambda
  eps_0) is stated with what it holds fixed; 0.43/eps_0 is attributed
  to the roots of A7 with the constant of Table 2 multiplied by
  1.1025 (recomputed: 362.168, 169.879, 77.353).
- Status clause of the Montgomery-Taylor theorem: "with m* of D.5 in
  place of m and the window constants of D.6".
- Appendix E: the error display of Section 1 bounds the proportion
  from below by H(lambda(q)) - 6D_0/T - O(1/log q), implied constant
  not computed (2.5: "the proportion it delivers ... less the explicit
  errors").
- Decimals: truncations marked (m(0.9), I_b^{-1}e^{-4}, a at L = 6,
  the constants of the variant in Section 5, 1.7276... 10^29 =
  10^{29.237...}, (9 - sqrt 69)/2 = 0.3466...); upper bounds written
  with <= (1/2pi, 1/pi in B.3 Step 6); 9/64 = 0.140625 (2.5: 0.1407);
  two dotted roundings made truncations (0.8492279..., 0.863689...).

Frozen blocks changed against the text before this batch: the A8
display (replaced), the display of the limit of b (one digit), the
Montgomery-Taylor theorem (status clause). Review package: one clause.

Gates (17 November, 00:13): check_consistency PASS (0 failures, 42
warnings, as before the batch); prose_lint output unchanged; both
documents build with no overfull box and no undefined reference, 50
and 22 pages.

Read by whom: the eleven first edits by the second reader (none false
as printed; five follow-ups); the fourteen follow-up edits by the same
reader in a second round (all CORRECT); the two last digits
(0.8492279..., 0.863689...) were proposed by that reader and applied
and recomputed by me, read by nobody else. The external reviewer was
wrong on one detail (0.31831 is 1/pi rounded up). Not verified by
anyone: the supremum 0.02981 (numerical, not used); the dotted
decimals at lines 74, 558, 838, 2305, 2610, 3150 and 3156 of the
source; every number of this batch is floating point.

## J1: explicit rate (19 November)

Source: audit-25/J1-derivation.md (candidate), audit-25/J1-hostile-check.md
(CONFIRMED WITH CORRECTIONS; its corrections override the derivation),
audit-25/J1-hua-yang-uniformity.md. Not committed; the article and the
review package both build; the checker passes.

### The choice

lambda(q) = 1 - C loglog q/log q with C >= 2 + eps0 fixed (any fixed C,
not C = 2 + eps0 exactly). Reason: the uniformity-in-T observation of
Appendix E needs C >= A for T up to (log q)^A, which a fixed C = 2 + eps0
cannot give. The constraint is stated once, in Section 1, with the
sentence that it is what makes X < q/2 (Appendix B.4) and that the
numerical thresholds are computed at C = 2 + eps0. Theorem 1.1 states
the rate 2/3 - O(loglog q/log q + (log q)^{-eps0}), implied constants
depending only on eps0 and C. The explicit form (Section 1 display) is
(2/3 - H(lambda(q))) + 6D_0/T + O(1/log q) with
2/3 - H = (2/3) C loglog q/log q + (C loglog q/log q)^2 + O(...)
and 6D_0/T = (27/32)(1+eps0/4)^2 (log q)^{-eps0}(1 + O(loglog q/log q)).
Corollary 1.2's constant C is renamed c_1.

### Sites, family-theorem.tex (old -> new, in summary)

1. Abstract: 2/3 - O(1/loglog q), 5/6 - O(1/loglog q) -> 2/3, 5/6 -
   O(loglog q/log q + (log q)^{-eps}).
2. Introduction, first paragraph: the same rate with eps0.
3. Introduction, "parameter choice lambda = 1 - 1/loglog q" -> 1 - C
   loglog q/log q.
4. Section 1 setup: "Fix eps0 > 0 and C >= 2 + eps0"; the lambda
   display; one new sentence on the role of C and the C = 2 + eps0
   convention for thresholds.
5. Theorem 1.1 (thm:main, mirrored thmE): the new rate; new sentence
   "The implied constants depend only on eps0 and C."
6. Admissibility paragraph: q_0 = 10^362 / 10^170 / 10^78 -> 10^314 /
   10^148 / 10^71 at C = 2 + eps0; q_0 depends also on C.
7. Error display paragraph: the leading term (2/3)/loglog q + ... ->
   (2/3) C loglog q/log q + (C loglog q/log q)^2 + O((loglog q/log
   q)^3); the buffer formula moved into a display with its expansion
   1 + O(loglog q/log q) (hostile item 5); "terms decaying faster than
   every power of log q ... the X/q-sums of B.7" -> the tail passage
   (super-polylog) and O_1, O_2 at (log q)^{-C-1} (hostile item 1);
   "the buffer term lies below (2/3)/loglog q throughout" and "the
   congruence term lies below both for every q >= 10^4" -> the new
   ranking (taper terms a factor loglog q below the leading term;
   leading term above the buffer for eps0 >= 1, below it for eps0 < 1;
   crossing at 10^36.33 for eps0 = 0.5; congruence term below both
   for q >= 10^5.5).
8. Corollary 1.2 (cor:bridge, mirrored corbridge): rate O(loglog Q/log
   Q + (log Q)^{-eps0}); "eps0 of Section 1 is fixed" -> "eps0 and C
   ... are fixed and enter via T_q, lambda and q_0"; the display split
   by multline* (otherwise 43pt overfull).
9. Proof of Corollary 1.2: eps_q <= C/loglog q -> eps_q <=
   c_1(loglog q/log q + (log q)^{-eps0}) (renaming, hostile item 7);
   sup over q >= Q uses that the bound decreases for q > e^e;
   "loglog sqrt Q = loglog Q - log 2, so the rate does not degrade" ->
   "log sqrt Q = (1/2) log Q, so the bound changes by at most the
   factor max(2, 2^{eps0})".
10. Remark 1.3: "far below the 1/loglog Q error" -> "a factor loglog Q
    below the loglog Q/log Q term"; the T-range extension "when C >= A".
11. Section 2, note of 15 November: the Hua-Yang sentence (below).
12. Corollary 3.5 proof (ii): "lambda >= 8/9 iff loglog q >= 9, q >=
    e^{e^9} ~ 10^3519; larger than any other threshold" -> "log q >= 9C
    loglog q; at C = 2 + eps0 q >= 10^45.45, 10^57.24, 10^81.93"; the
    "larger than any other" clause deleted (hostile item 7). lambda >=
    1/2: "q >= e^{e^2} > 1617" -> "log q >= 2C loglog q; q >= 10^5.53,
    10^7.39, 10^11.34".
13. Lemma 4.3 proof: 3.7e-3 / 3.5e-3 -> 3.0e-3 / 3.1e-3 (at C = 2 +
    eps0); "H(lambda_1(q)) = 2/3 - O(1/loglog q) stands unchanged" ->
    "1 - lambda_1 = 1 - lambda + O(1/log q), so H(lambda_1(q)) = 2/3 -
    (2/3) C loglog q/log q + O(1/log q)".
14. Lemma 4.4 Scope: "holds for q >= q_0(eps0); log q > (2+eps0)
    (loglog q)^2 suffices" -> "holds for every q >= 20, with q/(2X) >
    pi (Appendix B.4)"; "T >= 2pi q^{(1-lambda)/lambda}, a power of q"
    -> "which at lambda(q) is 2pi (log q)^{C/lambda} > T".
15. Remark 4.5(ii): "the vanishing margin q/X" -> "the margin q/X ~
    (log q)^{C-2-eps0}". Remark 4.5(iii): the history sentence now
    names the bandwidth of the versions through 2.5 and drops the
    pointer to Table 2.
16. Section 5 chain: H(lambda(q)) = 2/3 - O(1/loglog q) -> O(loglog
    q/log q), the same for H_dist.
17. Section 5 "The rate of the o(1)": the q^{(lambda-1)/2} =
    exp(-log q/(2 loglog q)) sentence and "All are
    O(exp(-(1+o(1)) log q/loglog q))" -> O_1, O_2 << (log q)^{-C-1}
    (X/(qT) = (2pi)^{-lambda}(log q)^{-C}(1+o(1))), the trace prime part
    and cross terms O(q^{-1/2+o(1)}); none exceeds (log q)^{-3-eps0}.
18. Section 5 ranking (old lines 1570-1577): the leading term added
    (hostile item 7).
19. Import convention: the named choice.
20. Proposition 5.1: hypothesis lambda(q) = 1 - C loglog q/log q with
    C >= 2 + eps0; (g) -> 2/3 - (2/3) C loglog q/log q +
    O((loglog q/log q)^2); proof: the super-polylog sentence ->
    (log q)^{-C-1} / q^{-1/2+o(1)} / (log q)^{-K}. The conclusion
    o(1) = O((log q)^{-eps0}) + O(1/log q) is unchanged.
21. Proposition 7.3(c) statement: "absorbed by the O(1/loglog q) of
    Theorem 1.1" -> "inside the O(1/log q) of the error display of
    Section 1"; proof: "factor ~60 below the O(1/loglog q)" -> "factor
    ~31 below 2/3 - H(lambda(q)) at log q = 100, eps0 = 0.5, C = 2.5".
22. Lemma F, Step 4: "o(1) ... X/q decays faster than every power" ->
    "O((log q)^{4+eps0-C}), X/q ~ (log q)^{2+eps0-C}; o(1) for C > 4 +
    eps0, and (i) is then asymptotically an equality" (hostile item 3,
    second wording; the conditional keeps the fact).
23. B.4: rewritten. New display log(q/(2X)) = (C-2-eps0) loglog q +
    log pi + C loglog q((2+eps0) loglog q - log 2pi)/log q; X < q/2
    with q/(2X) > pi for every q >= 20; C < 2 + eps0 fails for large q
    (the source of the constraint); at C = 2 + eps0, q/(2X) -> pi.
    Deleted: the sufficient condition log q > (2+eps0)(loglog q)^2,
    the "same threshold" sentence, eps0 < 1.509810..., the failure
    window [7.06, 32.18] (hostile item 4).
24. B.7: the exp(-(1+o(1)) log q/loglog q) display -> (qT)^{lambda-1}
    = (log q)^{-C}(1+o(1)); |O_1|/M << (log q)^{-C-1}, |O_2|/M <<
    (log q)^{-C-2}; X/q need not tend to 0 (tends to 1/2pi at C = 2 +
    eps0), the ratios need only X/(qTl) -> 0 (hostile items 1, 2).
25. D.5: new sentence on the uniformity of the ramp expansion for
    lambda in [1/2, 1] (hostile item 6, resolving the derivation's
    UNCERTAIN); "a full logarithm below the theorem's O(1/loglog q)"
    -> "a factor of order loglog q below (H*)'(1) C loglog q/log q".
26. Theorem 1.1-MT: hypothesis lambda(q); display rate; "coefficient of
    the 1/loglog q term" -> "of the C loglog q/log q term"
    ((H*)'(1) = 0.684755..., half for distinct zeros).
27. D.7: A3 (L >= 6) "A1-A4 hold for q >= 10^4" -> "from 10^4.39,
    10^4.93, 10^6.25"; A7 shifted roots and 0.43/eps0 -> 0.37/eps0;
    "10^362 becomes 10^363" -> quoted thresholds unchanged at 10^314,
    10^148, 10^71; A8: crossing of first-order forms at loglog q =
    3.1005 -> at 1 - lambda = 0.32252..., near 10^10.83, 10^14.04,
    10^20.85; A8 roots 7.84/5.32/4.40 -> 8.98/9.20/13.21; "more than
    seventy" -> "more than fifty" orders; "for q >= 10^4" -> "wherever
    L >= 6".
28. Appendix E intro: "every number below is computed at C = 2 + eps0".
29. Table 1: A2 "LL > 1" -> "C LL < log q"; A5 sufficient condition ->
    "the second holds for every q >= 20 when C >= 2 + eps0".
30. Paragraph after Table 1 (hostile items 3, 4): A1-A4 "q >= 10^4" ->
    A2 roots (none / 10^1.98 / 10^3.75), A3 (10^3.49 / 10^4.06 /
    10^5.44), A4 (10^1.36 / 10^2.02 / 10^3.75), A1-A4 for q >= 10^5.5;
    A5 size half every q >= 20, X >= 2 half from log q > 3.90 / 5.61
    / 9.33; "A6 holds throughout" -> "A6 holds wherever A3 does";
    D_0/T <= 0.035 -> <= 0.026.
31. Table 2: 10^362 (361.32), 10^170 (169.45), 10^78 (77.14) -> 10^314
    (313.01), 10^148 (147.50), 10^71 (70.51); caption "at C = 2 +
    eps0".
32. A8 paragraph: roots -> 10^8.98, 10^9.20, 10^13.21; prime-part form
    8.37/7.35/8.35 -> 9.16/9.40/13.24; congruence term below buffer and
    (2/3)/loglog q for q >= 10^4 -> below buffer and 2/3 - H(lambda(q))
    for q >= 10^5.5.
33. Corollary 1.2 thresholds: Q > 10^362/170/78 -> 10^314/148/71;
    squares 10^723/339/155 (722.64/338.89/154.27) -> 10^627/296/142
    (626.02/295.01/141.03); "which is why they are not twice" -> "why
    the first is not twice" (at eps0 = 1, 2 the square is now exactly
    twice).
34. Accessible q: rewritten (hostile item 5). New numbers: H at the
    exact A7 roots 0.6509..., 0.6295..., 0.5650...; 6D_0/T there
    0.0395..., 0.0038..., < 1e-4; H >= 0.5 from 10^23.21 / 10^29.54 /
    10^42.86; H >= 0.6044 (Sono) from 10^66.33 / 10^83.17 / 10^118.34;
    H >= 2/3 - 0.01 from 10^525.24 / 10^649.09 / 10^904.77; the 5/6
    deficit (1/3) C loglog q/log q + (1/2)(C loglog q/log q)^2 + ....
35. Uniformity in T: "take C >= A"; rate O(loglog q/log q + (log
    q)^{-eps}), constants depending on (eps, A, C); gate (c): A5 is
    log T < (1 - lambda) l + log pi and holds throughout the range
    because (1 - lambda) l > C loglog q >= A loglog q >= log T
    (hostile/derivation row 17).
36. Section 1 footnote: the roots are recomputed in audit-25/scripts
    (was audit-242/scripts).

### Sites, review-package.tex

Setup (the C sentence, lambda display); thmE and corbridge token-identical
to the article (checker 1e: 4 mirrored statements compared, PASS);
architecture item (8); remark (b) unchanged (still true); Lemma 4.4
regime paragraph (q >= 20; the power-of-q clause); the "regime remark"
quotation (new lambda; the word "verbatim" dropped since the quoted text
is not the current article's); the repair (b) paragraph ("vanishing
margin" -> margin at most polylogarithmic); Table 1 rows m = +-n and
H(lambda(q)) - 2/3; the import-convention paragraph; the Lemma A.1
paragraph (q >= 20 in place of log q > (2+eps0)(loglog q)^2); the 2.5.1
scope note (one sentence on the new bandwidth, rate and thresholds, and
"None of these corrections" in place of "None"). lemOD is unaffected.

### Lean

lean/ZetaGap/ZetaGap/FamilyTheorem.lean, docstring of Hfun_endgame only:
"2/3 - O(1/loglog q) with delta = 1/loglog q" -> "2/3 - O(loglog q/log q)
with delta = C loglog q/log q". The theorem (H(1-delta) >= 2/3 - 2 delta,
0 <= delta <= 1/2) is generic in delta and unchanged. lake build:
success (8796 jobs), no new sorry.

### The Hua-Yang sentence (Section 2, note of 15 November)

"Neither paper displays a rate at the Montgomery--Taylor constant;
[HY26b] quantifies every error term except the passage to the limiting
bandwidth, and after a check of uniformity in lambda, which it does not
make, its estimates give 0.6725... - O(loglog q/log q) at
T = (log q)^{2+eps}." Source: J1-hua-yang-uniformity.md, sections 3
and 4 (read from the local PDFs by the Fable reader; HY's proofs not
re-verified).

### Numbers: audit-25/scripts/chainD_recompute_J1.py

Adapted from audit-247/scripts/chainD_recompute.py: lambda selected by
--mode old|new; A8 in the form of Table 1 (congruence term
8 pi^2 (L+2)/(a^2 L l T), a = 1 - 2/L; the 2.4.7 script still carried the
pre-2.4.8 form 8 pi^2 lambda(lambda l + 2)/T and gives A8 roots 16.33 /
7.65 / 4.69, which are not the printed ones); roots by scan and bisection
that rejects poles (H has a pole where lambda(q) = 0 under the new
choice). Run with /usr/bin/python3 (mpmath).

Old mode (lambda = 1 - 1/loglog q) reproduces every printed number it
covers: A7 roots 10^361.31802 / 169.44675 / 77.13556 (printed 361.32 /
169.45 / 77.14), squares 722.636 / 338.894 / 154.271; A8 roots 7.8351 /
5.3183 / 4.4007 (printed 7.84 / 5.32 / 4.40), prime-part form 8.3729 /
7.3462 / 8.3491 (printed 8.37 / 7.35 / 8.35); D.7 MT roots 362.16644 /
169.87765 / 77.35281; A5 failure window at eps0 = 2 log q in [7.0555,
32.179]; max D_0/T over q >= 10^4 0.03492; H thresholds loglog q >=
5.3723 / 12.1473 / 68.1557, log10 q >= 93.527 / 81904.126 /
1.7276161e29; Lemma 4.3 3.583e-3 / 3.510e-3; G3(c) factor (1/loglog q
over the reconciliation) 60.60; lambda = 8/9 at 10^3519.125; lambda =
1/2 at log q = 7.389 (e^{e^2}).

New mode (C = 2 + eps0), full output:

```
##### mode = new, C = 2 + eps0 + 0.0
I_b = 0.00702985840660966  C_rho^2 = 6.558691e+8

=== A2 (0 < lambda), A3 (L >= 4), MT's A3 (L >= 6), A4 (d >= 1): all sign changes, log q in [1.05, 400] ===
  e0=0.5: lambda=0 at log q [] (log10 [])
           L=4 at log q [8.0232] (log10 [3.4844]) ; L=6 at log q [10.0951] (log10 [4.3842])
           LT=2pi at log q [3.1219] (log10 [1.3558])
  e0=1.0: lambda=0 at log q [1.8572, 4.5364] (log10 [0.8066, 1.9701])
           L=4 at log q [9.329] (log10 [4.0516]) ; L=6 at log q [11.3372] (log10 [4.9237])
           LT=2pi at log q [4.6493] (log10 [2.0192])
  e0=2.0: lambda=0 at log q [1.4296, 8.6132] (log10 [0.6209, 3.7407])
           L=4 at log q [12.5169] (log10 [5.436]) ; L=6 at log q [14.3822] (log10 [6.2461])
           LT=2pi at log q [8.6144] (log10 [3.7412])
  at q = 1e4, e0=0.5: lambda=0.3973 l=12.9233 L=5.1348 d=210
  at q = 1e4, e0=1.0: lambda=0.2768 l=14.0334 L=3.8844 d=483
  at q = 1e4, e0=2.0: lambda=0.0357 l=16.2538 L=0.5807 d=665

=== A5: X >= 2 half (lambda l >= log 2), and size half margin log(q/(2X)) = log q - log 2 - lambda l ===
  e0=0.5: X=2 at log q [3.8925] ; size-half sign changes [] ; min margin on log q in [3,400] = 1.63681 at log q = 400.000 ; log pi = 1.14473
  e0=1.0: X=2 at log q [5.6064] ; size-half sign changes [] ; min margin on log q in [3,400] = 1.86984 at log q = 400.000 ; log pi = 1.14473
  e0=1.5: X=2 at log q [7.4256] ; size-half sign changes [] ; min margin on log q in [3,400] = 2.14774 at log q = 400.000 ; log pi = 1.14473
  e0=2.0: X=2 at log q [9.3241] ; size-half sign changes [] ; min margin on log q in [3,400] = 2.47052 at log q = 400.000 ; log pi = 1.14473
  q/(2X) at log q = 3, 10, 100, 833, 1e6 (e0 = 0.5): [7.2182, 29.9776, 9.5698, 4.2502, 3.1451]
  e0=0.5: min q/(2X) over 20 <= q <= e^2000 = 3.69807 (pi = 3.14159)
  e0=1.0: min q/(2X) over 20 <= q <= e^2000 = 3.98986 (pi = 3.14159)
  e0=2.0: min q/(2X) over 20 <= q <= e^2000 = 4.85001 (pi = 3.14159)

=== A6: D0/T over q >= 1e4 ===
  e0=0.5: max D0/T = 0.02567 at log q = 21.67 (log10 9.41)
  e0=1.0: max D0/T = 0.00626 at log q = 16.79 (log10 7.29)
  e0=2.0: max D0/T = 0.00030 at log q = 17.68 (log10 7.68)
  D0 = 1 (e0 -> 0) at log q: [5.475]

=== Table 2: A7 largest roots; squares; A8 roots (Table 1 form; prime-part form; MT budget) ===
  e0=0.5: A7 root log10 q = 313.00939 (square 10^626.01877)
           A8 sign changes log10 q = [8.9758] ; prime-part form [9.1561] ; MT budget [8.9552]
           at A7 root: LL=6.5803 lambda=0.97718 l=735.344 L=718.559 H=0.65092 Hdist=0.82546 H*=0.65635 6D0/T=0.03954 2/3-H=0.01575
           A8 root to A7 root: 304.03 orders
  e0=1.0: A7 root log10 q = 147.50306 (square 10^295.00611)
           A8 sign changes log10 q = [9.1979] ; prime-part form [9.4041] ; MT budget [9.1867]
           at A7 root: LL=5.8279 lambda=0.94852 l=355.284 L=336.995 H=0.62955 Hdist=0.81478 H*=0.63451 6D0/T=0.00382 2/3-H=0.03711
           A8 root to A7 root: 138.31 orders
  e0=2.0: A7 root log10 q = 70.51274 (square 10^141.02549)
           A8 sign changes log10 q = [13.213] ; prime-part form [13.2407] ; MT budget [13.1999]
           at A7 root: LL=5.0898 lambda=0.87461 l=180.883 L=158.201 H=0.56509 Hdist=0.78255 H*=0.56895 6D0/T=0.00007 2/3-H=0.10157
           A8 root to A7 root: 57.30 orders

=== D.7: A7 with C_rho^2 * 1.1025 ===
  e0=0.5: 10^313.00939 -> 10^313.75302 ; delta log10 = 0.7436 ; 0.43/e0 = 0.860
  e0=1.0: 10^147.50306 -> 10^147.87656 ; delta log10 = 0.3735 ; 0.43/e0 = 0.430
  e0=2.0: 10^70.51274 -> 10^70.69911 ; delta log10 = 0.1864 ; 0.43/e0 = 0.215

=== D.7: first-order forms H(1) - H'(1)(1-lambda) and H*(1) - H*'(1)(1-lambda) cross ===
  H*(1) = 0.67250070368 ; (H*)'(1) = 0.68475508541 ; half = 0.34237754 ; crossing at 1 - lambda = 0.32252886 (1/that = 3.1005)
  e0=0.5: 1 - lambda(q) = 0.322529 at log q = [1.162, 24.928] (log10 [0.5045, 10.8261])
  e0=1.0: 1 - lambda(q) = 0.322529 at log q = [1.129, 32.333] (log10 [0.4903, 14.0419])
  e0=2.0: 1 - lambda(q) = 0.322529 at log q = [1.092, 48.014] (log10 [0.4743, 20.8523])

=== The leading deficit 2/3 - H(lambda(q)) ; accessible q ===
  e0=0.5: H(lambda(q)) = 0.5 at log10 q = [23.2057] ; the buffer charge 6D0/T there = [0.12836]
  e0=0.5: H(lambda(q)) = 0.6044 (Sono) at log10 q = [66.3203] ; the buffer charge 6D0/T there = [0.08336]
  e0=0.5: H(lambda(q)) = 2/3-0.01 at log10 q = [525.2373] ; the buffer charge 6D0/T there = [0.0306]
  e0=1.0: H(lambda(q)) = 0.5 at log10 q = [29.535] ; the buffer charge 6D0/T there = [0.01725]
  e0=1.0: H(lambda(q)) = 0.6044 (Sono) at log10 q = [83.1667] ; the buffer charge 6D0/T there = [0.00667]
  e0=1.0: H(lambda(q)) = 2/3-0.01 at log10 q = [649.0847] ; the buffer charge 6D0/T there = [0.00088]
  e0=2.0: H(lambda(q)) = 0.5 at log10 q = [42.8537] ; the buffer charge 6D0/T there = [0.00018]
  e0=2.0: H(lambda(q)) = 0.6044 (Sono) at log10 q = [118.3302] ; the buffer charge 6D0/T there = [2e-05]
  e0=2.0: H(lambda(q)) = 2/3-0.01 at log10 q = [904.7683] ; the buffer charge 6D0/T there = [0.0]
  e0=0.5: at log q = 833: 2/3 - H = 0.01387 ; (2/3) C LL/log q = 0.01346
  e0=1.0: at log q = 833: 2/3 - H = 0.01675 ; (2/3) C LL/log q = 0.01615
  e0=2.0: at log q = 833: 2/3 - H = 0.02261 ; (2/3) C LL/log q = 0.02153
  Taylor check: 2/3 - H(1-d) - (2/3)d - d^2 at d = 0.01: 1.0101e-6

=== Section 1 crossovers on q >= 10 (log10 q in [1, 400]): congruence term, buffer 6D0/T, leading deficit 2/3 - H ===
  e0=0.5: offd = 2/3-H at [2.8347] ; offd = buf at [3.8848] ; buf = 2/3-H at [36.3247]
           q >= 1e4: max offd/buf = 0.8090 (10^4.00) ; max offd/(2/3-H) = 0.0672 ; max buf/(2/3-H) = 2.7577 (10^400.00)
           log10 q = 100: 2/3-H = 4.308e-02 ; buf = 6.883e-02 ; offd = 4.164e-07
           log10 q = 362: 2/3-H = 1.386e-02 ; buf = 3.680e-02 ; offd = 4.673e-09
           log10 q = 1000: 2/3-H = 5.675e-03 ; buf = 2.222e-02 ; offd = 1.341e-10
           log10 q = 10000: 2/3-H = 7.282e-04 ; buf = 7.036e-03 ; offd = 4.259e-14
  e0=1.0: offd = 2/3-H at [3.2208] ; offd = buf at [4.2405] ; buf = 2/3-H at []
           q >= 1e4: max offd/buf = 1.8207 (10^4.00) ; max offd/(2/3-H) = 0.0195 ; max buf/(2/3-H) = 0.1082 (10^57.07)
           log10 q = 100: 2/3-H = 5.265e-02 ; buf = 5.584e-03 ; offd = 2.713e-08
           log10 q = 362: 2/3-H = 1.674e-02 ; buf = 1.573e-03 ; offd = 1.612e-10
           log10 q = 1000: 2/3-H = 6.827e-03 ; buf = 5.715e-04 ; offd = 2.790e-12
           log10 q = 10000: 2/3-H = 8.742e-04 ; buf = 5.725e-05 ; offd = 2.806e-16
  e0=2.0: offd = 2/3-H at [4.6171] ; offd = buf at [5.3392] ; buf = 2/3-H at []
           q >= 1e4: max offd/buf = nan (10^4.12) ; max offd/(2/3-H) = nan ; max buf/(2/3-H) = 0.0018 (10^14.83)
           log10 q = 100: 2/3-H = 7.285e-02 ; buf = 3.466e-05 ; offd = 1.153e-10
           log10 q = 362: 2/3-H = 2.259e-02 ; buf = 2.715e-06 ; offd = 1.919e-13
           log10 q = 1000: 2/3-H = 9.149e-03 ; buf = 3.574e-07 ; offd = 1.208e-15
           log10 q = 10000: 2/3-H = 1.166e-03 ; buf = 3.580e-09 ; offd = 1.218e-20

=== Cor 4.5: lambda >= 8/9 and lambda >= 1/2 (largest roots) ===
  e0=0.5: lambda = 8/9 at log10 q [45.443] ; lambda = 1/2 at log10 q [0.5628, 5.5213] (log q [1.296, 12.713])
  e0=1.0: lambda = 8/9 at log10 q [57.237] ; lambda = 1/2 at log10 q [0.5328, 7.3825] (log q [1.227, 16.999])
  e0=2.0: lambda = 8/9 at log10 q [81.922] ; lambda = 1/2 at log10 q [0.5018, 11.3323] (log q [1.155, 26.093])

=== Lemma 4.3 / Prop G3(c): m(lambda_1) - m(lambda) at log q = 100 ===
  e0=0.5: lambda=0.88487 L=97.0482 m(l1)-m(l) = 2.945194e-03 (identity 2.945194e-03) ; 2/3 - H = 0.09173 ; ratio = 31.15 ; old-style 1/LL ratio = 73.73
  e0=1.0: lambda=0.86184 L=96.5074 m(l1)-m(l) = 3.015104e-03 (identity 3.015104e-03) ; 2/3 - H = 0.11425 ; ratio = 37.89 ; old-style 1/LL ratio = 72.02

=== B.7: X/(qTl) exponent at large log q (e0 = 0.5) ===
  log q = 100.0: X/(qTl) = (log q)^-4.1610 ; -C-1 = -3.5
  log q = 1.0e+4: X/(qTl) = (log q)^-3.7051 ; -C-1 = -3.5
  log q = 1.0e+8: X/(qTl) = (log q)^-3.5998 ; -C-1 = -3.5
```

Two numbers of the hostile check do not agree with this recomputation
and were not used: (i) H at the new thresholds, printed there as 0.653,
0.634, 0.574; recomputed 0.65092, 0.62955, 0.56509 (checked by hand at
eps0 = 1: log q = 339.64, delta = 3 * 5.8279/339.64 = 0.051478, H(1 -
delta) = 0.62955; and at eps0 = 2: H = 0.56509); (ii) Sono's 0.6044
"near q ~ 10^52 at C = 2.5"; recomputed 10^66.32 (at log10 q = 66.32,
delta = 0.0823, H = 0.6044; at 10^52, H = 0.589). The hostile check also
wrote 10^35 for lambda >= 8/9 at C = 2.5; recomputed 10^45.44 (log q =
104.6 = 9 * 2.5 * loglog q). And it said A2 fails at log q = 5 for C = 3;
recomputed: lambda(q) < 0 only for log q in (1.857, 4.536) at C = 3, so
lambda > 0 at log q = 5 (C = 4: fails, as it says). The A7 roots, the
q/(2X) values (7.2, 30.0, 9.57, 4.25, 3.145), the factor ~30 of G3(c)
and the B.7 exponent (log q)^{-3.70} at log q = 10^4 agree.

Rounding: two-decimal exponents in parentheses are to nearest (as for
361.32); quoted thresholds and "from 10^x on" statements are rounded up
(313.01 -> 10^314; 23.2057 -> 10^23.21). At eps0 = 2 the threshold for
lambda >= 8/9 (10^81.93) lies above q_0 (10^71); it binds only the
rounded display of Corollary 3.5(ii), which no later step uses.

### Deleted-fact ledger

Classes: (a) duplicated elsewhere, (b) standard derivation suppressed,
(c) process history / a property of the abandoned choice, (d) must be
retained (then where).

- Section 1: "The buffer term lies below (2/3)/loglog q throughout":
  (c), false under the new choice at eps0 = 0.5; replaced by the new
  ranking (site 7).
- Section 1: "the congruence term lies below both for every q >= 10^4":
  (d), retained with 10^5.5 (sites 7, 32).
- Section 1 and Section 5: "terms decaying faster than every power of
  log q ... the X/q-sums", "q^{(lambda-1)/2} = exp(-log q/(2 loglog q))
  decay faster than every power", "All are O(exp(-(1+o(1)) log
  q/loglog q))": (c); the sizes under the new choice are stated in their
  place (sites 7, 17, 20, 24).
- Corollary 1.2 proof: "loglog sqrt Q = loglog Q - log 2, so the rate
  does not degrade": (c); replaced by the factor max(2, 2^{eps0}).
- Corollary 3.5(ii): "q >= e^{e^9} ~ 10^3519. That is a larger threshold
  than any other in this paper": (c); the new thresholds are printed and
  can be compared with Table 2 directly; "binds only this display" (d)
  retained.
- Corollary 3.5: "lambda >= 1/2 already for q >= e^{e^2} > 1617": (c);
  replaced by the new thresholds.
- Lemma 4.3: 3.7e-3 / 3.5e-3 and "2/3 - O(1/loglog q) stands unchanged":
  (d), retained with the recomputed values and the new expansion.
- Lemma 4.4 Scope: "log q > (2+eps0)(loglog q)^2 suffices (Appendix
  B.4)": (c), a sufficient condition for the old choice; replaced by
  "every q >= 20". "a power of q": (d), corrected (at lambda(q) the
  bound is 2 pi (log q)^{C/lambda}).
- Remark 4.5(iii): the pointer "(Appendix E, Table 2)" for 10^362: (c);
  the table no longer carries that value; the history sentence stays.
- Proposition 7.3: "absorbed by the O(1/loglog q)", "factor ~60": (d),
  retained in new form (O(1/log q); factor ~31).
- Lemma F Step 4: "o(1) at the parameter choice, where X/q decays faster
  than every power of log q": (c) as an unconditional statement; the
  fact survives under C > 4 + eps0 and the size (log q)^{4+eps0-C} is
  stated. No step consumes it (hostile item 3).
- B.4: the sufficient condition, the "same threshold" sentence,
  eps0 < 1.509810..., the window [7.06, 32.18]: (c), properties of
  lambda = 1 - 1/loglog q; recorded here and in audit-247 (old-mode
  output above reproduces them).
- B.7: "the same super-polylogarithmic decay as the other q-power terms
  in Section 5": (c), false now; replaced by (log q)^{-C-1}.
- D.5: "a full logarithm below ... invisible at its precision": (d),
  retained as "a factor of order loglog q below".
- D.7: "A1-A4 hold for q >= 10^4", 0.43/eps0, "10^362 becomes 10^363",
  loglog q = 3.1005 / 10^9.65, "seventy orders", "q >= 10^4": (c) for
  the old values; each replaced by its recomputed counterpart.
- Appendix E: "A1-A4 hold for q >= 10^4", eps0 < 1.50981, 10^13.98,
  log q > 3.37, "A6 holds throughout", D_0/T <= 0.035, A8 and
  prime-part roots, Table 2 values, Corollary 1.2 squares: (c), each
  replaced. "which is why they are not twice the rounded exponents":
  (d), retained for eps0 = 0.5, where it is still true.
- Accessible q: "The approach to 2/3 is governed by loglog q alone ...
  correspondingly slow", the loglog q thresholds 5.37 / 12.15 / 68.16
  and 10^93.53 / 10^81905 / 10^{10^29.24}, "At q_0 itself H(lambda(q))
  is therefore far below 2/3": (c), properties of the old choice; the
  new values replace them. The statement that q_0 certifies no positive
  lower bound is retained.
- Uniformity in T: "satisfied for T <= (log q)^A once log q > A (loglog
  q)^2 (1+o(1)), and indeed for every log T = o(log q/(loglog q)^2), far
  beyond polylog": (c); under a fixed C the T-range of A5 is T <= (log
  q)^C up to the log pi margin, which is why the observation now takes
  C >= A. The wider range of the old choice is lost with it.
- Review package: the same classes at the mirrored sites.

### Gates (19 November, 18:59 CET)

- scripts/check_consistency.py: PASS, 0 failures, 3 warnings (the same
  three as before the edit, at shifted line numbers); 1e: 4 mirrored
  statements compared token by token.
- tectonic: both documents build; 51 and 22 pages (50 and 22 before).
  Warnings: the article's set is the baseline's set less one overfull
  vbox (two of 1.50pt and 1.97pt before, one of 1.09pt now); the review
  package's is unchanged. Two new warnings that appeared on the way (a
  43pt overfull corollary display, an underfull paragraph in the error
  display) were removed by multline* and by displaying the buffer
  formula.
- scripts/prose_lint.py: output identical to the baseline for both
  files (two repetitions introduced on the way were removed).
- scripts/math_freeze_check.py against the pre-edit text: FAIL as
  expected, all intended. Article: 13 frozen blocks changed or removed
  (the lambda display, Theorem 1.1, the Montgomery-Taylor theorem,
  Corollary 1.2 and its display, Propositions 5.1 and 7.3, the B.7
  display, the D.7 root display, Tables 1 and 2), 14 new (those plus the
  buffer display and the B.4 display). Review package: the setup
  display, thmE, corbridge and its display, Table 1.
- Scope-word watchlist on the diff: every added or removed all / only /
  every / at most / uniform / throughout was checked against the
  sources above; the changes of scope are the intended ones: Lemma 4.4
  scope "q >= q_0" -> "q >= 20" (B.4 identity), A1-A4 "q >= 10^4" ->
  "q >= 10^5.5", "A6 holds throughout" -> "wherever A3 does",
  "for q >= 10^4" -> "wherever L >= 6" in D.7, and the new uniformity
  "for lambda in [1/2, 1]" in D.5 (hostile item 6).
- lake build: success.

### Second reader (2026-11-19 19:15)

audit-25/REVIEW-J1-BATCH.md (Fable, hostile): ACCEPT WITH FIXES. Every
changed statement checked; every new number recomputed independently
to all printed digits; the editor's values (H = 0.6509/0.6296/0.5651 at
the new thresholds; Sono's 0.6044 at 10^66.32) are right and the hostile
check's are not reproducible. Fixes applied: F1 Part II line 2269,
0.035 -> 0.026; F2 the opening paragraph of this file; F3 "verbatim"
dropped from a review-package paraphrase label; F4 the Section 1
footnote says the two cited audits use the bandwidth of versions
through 2.5. Gates after the fixes: check_consistency PASS (0 failures,
3 pre-existing warnings); tectonic builds both documents.

## HYC citations and certified values (20 November)

Two items of PLAN.md before release: the citations of the Hua-Yang
companion that the J1 comparison called for, and the three values
certified with Arb (audit-25/certs/, hostile review
audit-25/CERT-REVIEW.md, verdict RIGOROUS for C1, C2, C3). Prose and
citation edits only; no theorem, lemma or proposition statement and no
display changed.

### Verification against the sources

- Bib keys: the companion arXiv:2609.27808 is `HY26b`; arXiv:2608.16034
  (both versions in one entry) is `HY26`. There is no `HY26a`; "the
  first version of \cite{HY26}" is the paper's existing way to name v1.
- HYC (external-review/hua-yang-2609.27808v1.pdf, text extracted):
  Lemma 6.2 "Family L2 density", A_q(t) << sqrt(q)(l + log((4T+|t|)/4T)
  + 1) with A_q(t)^2 = sum_chi |nu_chi(t)|^2, proved by orthogonality
  (sum_chi |S_chi|^2 = (q-1) sum Lambda(n)^2/n << qL^2), Lemma 3.2 and
  Minkowski. Lemma 6.3 "Family end effects", sum_chi |tr G~^2 - M_chi|
  << qL l^2 log L log(2T); Step 3 splits sigma(t) = sum_k psi(t - tau_k)
  at Delta = dist(t, I) <= 2T, sigma << psi(Delta) + L min{log L, C/Delta},
  and Delta > 2T, sigma << TL Delta^-2; (28) splits the first factor at
  |t - tau_k| <= 2T. Both numbers match.
- HY v1 (external-review/hua-yang-2608.16034.pdf, arXiv v1 of 17 August):
  (4.8) sum_{chi != chi_0} |nu_{chi,L}(t)|^2 << q{Q + log(|t|+2)}^2,
  proved through (4.17); (5.12) the same bound as F(t)^2; (5.13) the
  prime-part orthogonality; (5.14) the first moment; (5.15) the
  decoupling sum |nu(t) nu(t')| <= F(t)F(t'). Q = log q at heights
  (log q)^-alpha, so "at the heights treated there".
- Priority: Section 1 says the proof as first deposited on 17 August
  "was developed independently"; the 15 November note dates HYC. The
  added sentences attribute a statement and an argument and make no
  claim about order or independence; the B.6 E_2 derivation they
  concern was added in 2.5.1, not in the first deposit. No conflict.

### Sites, family-theorem.tex

1. B.6, truncation piece (HYC item 1).
   Old: "... in place of its (5.4). By symmetry, ..."
   New: "... in place of its (5.4). \cite[Lemma~6.3]{HY26b} runs the
   same argument, with the same bounds for $\sigma(\tau)$ on
   $\Delta \le 2T$ and on $\Delta > 2T$. By symmetry, ..."
2. Proposition 7.1, proof outline (HYC item 2).
   Old: "The derivation is Appendix~B.6."
   New: "The derivation is Appendix~B.6; \cite[Lemma~6.3]{HY26b} proves
   the same bound by the same argument."
3. Appendix B, after Lemma F and its footnote, before B.3 (HYC item 3).
   New paragraph: "The bound $\bar B(\tau) \ll l + \log(2+|\tau|/T)$ of
   (iv) is the statement of \cite[Lemma~6.2]{HY26b}. The first version
   of \cite{HY26} states it at the heights treated there as (4.8) and
   (5.12), and the bound of (iii) as (4.17) and (5.13)." Lemma F is not one of the mirrored environments;
   its statement is unchanged. The sentence names (iv)'s bound rather
   than the whole lemma, since HYC Lemma 6.2 does not contain the exact
   identities (i)-(ii) or the explicit constants.
4. Section 1, setup, after the definition of I_b (C1).
   Old: "... and the Leibniz rule alone. The ramp ..."
   New: "... and the Leibniz rule alone. Interval arithmetic
   (Arb \cite{Arb}) certifies the enclosure $7.0298584066\cdot10^{-3} \le I_b <
   7.0298584067\cdot10^{-3}$. The ramp ..." The display
   (= 7.0298584066...) is unchanged.
5. Section 3, the paragraph on the threshold q_0(eps_0), item (i)
   (C1 derived).
   Old: "$C_\varrho^2 = (2\e^{9/2}/I_b)^2 \le 6.56\cdot10^8$. Consequently"
   New: "... $\le 6.56\cdot10^8$, an upper bound certified by interval
   arithmetic (Arb). Consequently"
6. Proposition 7.3, proof of (b) (C2).
   Old: "Numerically its modulus is at most $0.02981\,\tau^{-2}$ for
   $|\tau| \ge 1$, the largest value found being at $\tau = 1$,
   $\kappa = 0$; this value is not used."
   New: "Interval arithmetic (Arb) certifies the upper bound
   $0.02981\,\tau^{-2}$ for its modulus on $|\tau| \ge 1$, for both
   parities; this bound is not used."
7. D.1(v) (C1 derived).
   Old: "$\lVert\varrho_B'\rVert_\infty = I_b^{-1}\e^{-4} = 2.6054\ldots$"
   New: "$\lVert\varrho_B'\rVert_\infty = I_b^{-1}\e^{-4}$, which interval
   arithmetic (Arb) encloses in $[2.6054, 2.6055)$,"
8. D.4, after the C_rho^MT display (C1 derived).
   Old: "against $C_\varrho \le 2.6\cdot10^4$ and $C_\varrho^2 \le
   6.56\cdot10^8$. A.4 uses ..."
   New: "... $6.56\cdot10^8$. The bound $(C_\varrho^{\mathrm{MT}})^2 \le
   7.24\cdot10^8$ follows from $\kappa_{\mathrm{MT}} \le 1.05$ (D.3) and
   $1.05^2C_\varrho^2 \le 7.24\cdot10^8$, an upper bound certified by
   interval arithmetic (Arb). A.4 uses ..."
9. D.7, the L^2 normalisation (C3).
   Old: "with $a = 0.7636\ldots$ at $L = 6$, $\lambda = 1$; numerically
   $a \ge 1/2$ for every $L \ge 2.3745$."
   New: "with $0.7636 \le a < 0.76363$ at $L = 6$, $\lambda = 1$, and
   $a \ge 1/2$ at $L = 2.3745$, $\lambda = 1$, both certified by interval
   arithmetic (Arb); hence $a \ge 1/2$ for every $L \ge 2.3745$ and
   $\lambda \le 1$."
10. D.7, same paragraph (C3).
   Old: "Numerically the variant has $1/a \le 1.31$ at $L \ge 6$, so the
   tail bound \emph{improves}."
   New: "The certified enclosure at $L = 6$, $\lambda = 1$ and the two
   monotonicities give the sharper $1/a \le 1.31$ for $L \ge 6$ and
   $\lambda \le 1$, so the tail bound \emph{improves}."
11. Code, data and provenance (the single citation of the location).
   Old: "the numerical scripts behind every printed constant, the audits"
   New: "the numerical scripts behind every printed constant, the
   interval-arithmetic certificates (Arb, python-flint 0.9.0) of the
   enclosures of $I_b$, $C_\varrho^2$, $1.05^2C_\varrho^2$ and
   $I_b^{-1}\e^{-4}$, of the bound $0.02981\,\tau^{-2}$ in the proof of
   Proposition~\ref{prop:G3}(b) and of the values of $a$ in D.7, with
   their scripts and logs (\texttt{audit-25/certs/}), the audits"

Left unchanged, since they reuse a certified bound without calling it
numerical: Lemma 3.3's $C_\varrho \le 2.6\cdot10^4$ and the D.4 display
$C_\varrho^{\mathrm{MT}} \le 2.7\cdot10^4$ (both follow from the I_b
enclosure), the 6.56e8 and 7.24e8 of D.7 condition A7 and Table 2, and
"$a \ge 0.7636$ ($L \ge 6$)" in D.7 condition A8 (from site 9 and the
monotonicity in L and lambda).

### Sites, review-package.tex

12. Setup (verbatim copy of the Article's setup): the same sentence as
   site 4 after "the Leibniz rule alone."
13. Proposition 7.3 discussion, line ~844.
   Old: "with modulus at most $0.02980\,\tau^{-2}$ for $|\tau| \ge 1$
   (asymptote ..."
   New: "with modulus at most $0.02981\,\tau^{-2}$ for $|\tau| \ge 1$ (an
   upper bound certified by interval arithmetic in Arb; asymptote ..."
   This also corrects a wrong constant: the certified point value
   F_0(1) = 0.0298048... exceeds 0.02980, so "at most 0.02980" was false.
   The "factor 33 to spare" still holds (1/0.02981 = 33.5).

### Deleted-fact ledger

- Site 6, "the largest value found being at tau = 1, kappa = 0": (c), an
  uncertified numerical observation; the certificate gives only
  sup <= 0.02981 and the point value F_0(1), and the attainment at
  tau = 1 is not certified (README, CERT-REVIEW.md item 4). Not used.
- Site 9, "a = 0.7636..." : replaced by the certified enclosure, which
  contains it.
- Sites 7, "= 2.6054...": replaced by the certified enclosure.

### Scope words

Diff watchlist: "at most 0.02981" -> "the upper bound 0.02981" (same
assertion); "for every L >= 2.3745" -> "for every L >= 2.3745 and
lambda <= 1", and "1/a <= 1.31 at L >= 6" -> "for L >= 6 and
lambda <= 1": lambda was implicit before (the preceding sentence of D.7
fixes L >= 6 and lambda <= 1); the extension from the certified point
lambda = 1 to lambda <= 1 uses the monotonicity in lambda stated in the
same sentence. "for both parities" in site 6 is the certificate's
kappa in {0, 1}. No other scope word added or removed.

### Gates (20 November)

- python3 scripts/check_consistency.py: PASS (0 failures, the 3
  pre-existing warnings).
- tectonic builds family-theorem.tex and review-package.tex (exit 0;
  the PDFs were restored to the committed ones afterwards).
- scripts/prose_lint.py: output identical before and after for both
  files (no new hits).
- Rendered check: the citations print as [13, Lemma 6.3] and
  [13, Lemma 6.2]; Proposition~\ref{prop:G1} is 7.1 and prop:G3 is 7.3.

### Second reader (2026-11-20 00:37)

audit-25/REVIEW-HYC-CERT-BATCH.md (Fable, hostile): ACCEPT WITH FIXES.
Certified values: every site claims exactly what is certified; no text
implies attainment at tau = 1; the D.7 scope extension is justified by
the stated monotonicities; the review package's old 0.02980 was false
(F_0(1) = 0.0298048...). MD5SUMS match. Fixes applied, and sites 1-4
above quote the fixed text: (1) "follows the argument of" claimed a
provenance the history does not support (the B.6 chain was written
from the source's Lemma 5.4 proof; the pairing with HYC Lemma 6.3 was
noticed afterwards), so both sites now state sameness; (2) Lemma F's
HY v1 references narrowed to (4.8), (5.12) for (iv) and (4.17), (5.13)
for (iii), since (5.14) and (5.15) are not part of Lemma F's statement
(J4's "(4.17)/(5.15)" describes the bound and the decoupling, not the
statement); (3) \bibitem{Arb} (Johansson, IEEE Trans. Comput. 66
(2017)) added at the end of the bibliography, so no earlier citation
number shifts. Gates after the fixes: check_consistency PASS; tectonic
builds both documents with no undefined citations.

## Not done in 2.5.1

- Proposition 5.1 is still stated at the single point λ(q); the
  restatement for λ ∈ [1/2, 1) belongs to the next edition.
- The structural proposals of the external report (a contribution
  paragraph, the Montgomery–Taylor theorem as main result, one error
  certificate, the tables out of the first presentation) are for the
  arXiv edition.
- The change log of the review package still mentions "0.229 l²" as
  the value of an earlier version; the scope note says so.
- Stamps read 2.5.1-draft with the placeholder @@BUILD@@. Nothing is
  committed; the release dance and the deposit wait for Fredrik.

## Connes remark (21 November)

One new remark at the end of Section 3 (Remark 3.6, label rem:connes;
placed there so that no existing number moves) and one
bibliography entry (Connes, Selecta Math. 5 (1999); arXiv:math/9811068,
numbering of the arXiv version). Content: for weight parameter in
(1, 3] the trace of Connes's W(h) counts each zero on the critical
line once (his Section III, Theorem 1 and Corollary 2, read in the
arXiv version, p. 13-14); with the lift h_F of a test function F to
the chi-component, the matrix of traces on the products f_k * f_k'^#
is the on-line part of G_chi with multiplicities replaced by 1; the
trace differs from the zero side of the explicit formula by the terms
of the multiple on-line zeros and of the off-line zeros, and Connes's
Section VIII (p. 37) says that the formal trace computation is
independent of the weight parameter. No statement, display or
constant of the existing text is changed. Source of the mathematics:
external-review/masullo-capped-trace/note.md, Proposition 2 (i)-(ii),
marked correct by the hostile reader (verification.md, rows 4.1, 4.2,
2.1, 2.4, 2.6). The sign convention h_F(kappa t) = conj(chi~(kappa))
F(-log t) and the wording of the remark are mine and go to the cold
read. The draft manuscript that prompted the reading is not cited.

Correction, 21 November, 15:44 (cold read, audit-25/COLD-READ-26.md, E2 and
I1): in the remark, "does not give its value" becomes "cannot in
general give its value" (Connes's own wording is about the general
case; the printed sentence asserted failure for the given character),
and the last sentence now says what Lemma 3.2 bounds (the simple
on-line zeros in I', through N_chi(I') and the trace and Frobenius
norm of the near-window truncation) and where these are evaluated (in
family average, the second moment as an upper bound). The reader
checked the other fourteen assertions of the remark against Connes's
text, signs and measure normalisation included, and found them
correct.

## Cold-read batch (21 November, 17:04)

Origin: audit-25/COLD-READ-26.md (29 findings, none fatal). Process: a
Fable corrector verified each finding and drafted the corrections on
copies (audit-25/BATCH-26-NOTES.md, with its scripts in
audit-25/scripts-26/); I read the whole diff, added ten hunks for
leftovers the corrector had observed, and overrode nothing; a second
Fable reader who had written none of it read all 36 hunks
(audit-25/REVIEW-26-BATCH.md: ACCEPT WITH FIXES, six fixes, nine missed
sites); I applied the six fixes with the reader's texts and five of
the missed sites. Applied state: audit-25/batch-26-applied.diff. The
coordinator's addendum at the end of BATCH-26-NOTES.md lists every
departure from the corrector's notes and what is left open.

Outcome by finding: 25 of 29 held in whole or in part and are
corrected (E2 and I1 earlier the same day); M3 and M6 do not hold
(the printed inequalities are true; both readers agree); M1 is by
design; M12 is queued as a sanctioned statement edit; M9 was already
queued. The new error of this round was in the correction of I3
(a false "at two places"), caught by the second reader.

What a reader of 2.5 should know: Appendix E no longer claims the
constant-factor class of T without the condition C > 2 + eps0, and
names the condition for X < q/2 at cT; Remark 1.3's common-window
variant is conditional (C >= A, weighted form; C >= A + 1 unweighted);
the explicit formula is cited in the form that covers L(s, chi) and
non-even test functions; the provenance paragraph of Section 8 says
which audit covered what; Appendix A.5 says what the Lean
specification states (2/3 - eps for simple zeros, no rate, no 5/6
clause). No statement of Theorem 1.1, Corollary 1.2, Lemma 3.2 or
Lemma 4.4 changed, and no number of Table 2.

