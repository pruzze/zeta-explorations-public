# Correction batch 2.6: notes

21 November 2026, 16:27 CET. Object: the 29 findings of
`audit-25/COLD-READ-26.md` (E1-E3, G1-G4, I1-I9, M1-M13) against
`family-theorem.tex` and `review-package.tex`, Version 2.6-draft.
Edited copies: `work/`; baseline: `base/`; patch: `batch-26.diff`
(31 hunks: 27 in `family-theorem.tex`, 4 in `review-package.tex`).
The edits are the 35 entries of `scripts/apply26.py`, which rebuilds
`work/` from `base/` and requires every old text to occur exactly once.
Line numbers below are those of the baseline files. Nothing in the
repository was modified; the documents were not built.

Sources read for the verdicts: the article (the sites of every finding
and their surroundings, about 3400 of 4188 lines); the source preprint
`claude-2026-more-than-two-thirds.pdf` (Sections 2.1-2.2, the proof of
Proposition 4.1, the end of the proof of Proposition 5.6, Theorem 5.8,
the opening of Section 6, Sections 7.1 and 7.3); AF26 version 1
(`latex/2608.13637v1.pdf`, identical to
`external-review/alpoge-furman-2608.13637.pdf`; Section 2, Proposition
4.1, the proof of Theorem B) and version 2 (Section 2 and the proof of
Theorem B); `lean/ZetaGap/ZetaGap/FamilyTheorem.lean` in full; Connes,
arXiv:math/9811068v1 (Section III, Theorem 1 and Corollary 2; the first
two paragraphs of Section VIII), from the copy in the session
scratchpad; the audit records named under I8. All PDFs were converted
with `pdftotext -layout` into `data-*/` and read as text.

Scripts (`scripts/`, run with `/usr/bin/python3`, mpmath 1.3.0 at 30
digits, numpy 2.0.2 for the fit; outputs in `*.out`):
`thresholds26.py` (roots of A1-A8, of L >= 8 and of l >= 63),
`checks26.py` (E1, E3, I9, M3, M6), `fit26.py` (M11), `apply26.py`.

Ledger classes (math-prose skill): (a) duplicated elsewhere, (b)
standard derivation suppressed, (c) process history, (d) fact retained
or relocated. As in the 2.5.1 notes, **withdrawn** marks an assertion
that was false or unproved as printed, so that nothing is retained.

## Verdicts and actions

| id | verdict | action |
|---|---|---|
| E1 | HOLDS | edited (3 sites in the article, 1 in the package) |
| E2 | HOLDS; already corrected; the corrected sentence agrees with Connes, Section VIII | no edit |
| E3 | HOLDS | edited; the reader's "0.14" replaced by the bound 0.141 |
| G1 | HOLDS IN PART: both statements are true and one follows from the other; the theorem numbers cannot be checked here | edited (one clause at the tail site); numbers flagged |
| G2 | HOLDS | edited (2 sites) |
| G3 | HOLDS | edited (3 sites in the article, 2 in the package) |
| G4 | HOLDS: two sentences say more than is proved | edited (2 sites) |
| I1 | HOLDS; already corrected; the corrected sentences are true | no edit |
| I2 | HOLDS | edited (3 sites in the article, 2 in the package) |
| I3 | HOLDS IN PART: the text did not say why L >= 4 suffices; it does suffice | edited (one passage); A3 unchanged; second half flagged |
| I4 | HOLDS | edited (statement of the Montgomery-Taylor theorem) |
| I5 | HOLDS | edited |
| I6 | HOLDS | edited |
| I7 | HOLDS | edited |
| I8 | HOLDS, and the old sentence was false in a second respect | edited |
| I9 | HOLDS IN PART: at the opening of Section 5 only | edited (1 site); Proposition 5.1(e) not touched |
| M1 | by decision | no edit |
| M2 | HOLDS IN PART: h has three meanings within Section 3 | h renamed inside Remark 3.6 only |
| M3 | DOES NOT HOLD | no edit |
| M4 | HOLDS | edited (with G3) |
| M5 | HOLDS | edited |
| M6 | DOES NOT HOLD: the factor is absorbed, the printed bound is true | no edit |
| M7 | HOLDS | edited |
| M8 | HOLDS | edited (citation; the inequality is kept) |
| M9 | HOLDS IN PART: every sentence is true and the scale is stated in the Scope paragraph | no edit |
| M10 | HOLDS | edited |
| M11 | HOLDS; the intercept is 2.89 for the local maxima | edited |
| M12 | HOLDS | flagged for decision, not edited (mirrored statement) |
| M13 | HOLDS | edited |

## Verdicts without an edit

**E2** (l. 1152-1154). Connes, opening of Section VIII: "the formal
trace computation of section VI is independent of δ, and thus cannot
give in general the expected value of the trace of theorem 1". The
printed "is independent of δ and cannot in general give its value"
says this. Theorem 1 of Section III gives the multiplicity "the largest
integer n < (1+δ)/2, n ≤ multiplicity", which is the remark's
min{m_ρ, n_δ}.

**I1** (l. 1154-1161). Lemma 3.2 bounds s_1(χ), the simple on-line
zeros in I', by 4 tr Â_χ - 2N_χ(I') - ||Â_χ||_F^2: this is what the
sentence now says. "Which after the tail passage of Section 5 are
those of the full form" is read with the passage as the replacement
Â_χ -> Ĝ_χ at the cost charged there (4θ_0 and O(θ_0 sqrt(Tl)) in
family average); with that reading it is true. The explicit formula
gives tr Ĝ_χ (Lemma 4.1, Step 1) and tr Ĝ_χ^2 (the source's (5.6)),
and Sections 4 and 6 evaluate both in family average.

**M3** (l. 4005-4006). The reader's reason is "log L is not at most
loglog q". In the range of the paragraph condition A5 holds (gate (c),
C >= A), and X < q/2 is L < log q - log 2, hence log L < loglog q.
With log T <= A loglog q and 1/T <= (log q)^{-(2+ε)} the printed "<="
is correct. Numerically the minimum of loglog q - log L over
ε_0 in {0.5, 1, 2}, C - ε_0 in {2, 3, 6} and 10^1.5 <= q <= 10^3000 is
2.8e-4 > 0 (`checks26.py`).

**M6** (l. 2558, Lemma F(iv)). The bound does not need the factor to
be small. Under the lemma's hypotheses L <= log(q/2), and
(q-2) - log(q/2)(log(q/2)+2) >= 0.327 for q >= 5 (it is 0.3278 at
q = 5 and increasing, since its derivative 1 - (2 log(q/2)+2)/q is
0.233 at q = 5 and grows). Hence L(L+2) <= q-2, so
(1 + 1/(q-2)) L(L+2) <= (L+1)^2 and
(1+1/(q-2))^{1/2} sqrt(L(L+2)) <= L+1 <= l+1. With
M(τ) <= (l + log 4 + 5)/2π on |τ| <= 2T (T >= 1) this gives
0.47747 l + 1.33473 <= 0.4775 l + 1.34. Recomputed at the parameter
choice for ε_0 in {0.5, 1, 2}: least slack 0.114 from the first q at
which the lemma applies to 10^60. The proof's closing sentence (B.3,
Step 6) does not spell this out; the printed statement is true.

**M9** (l. 1466, 1537-1539, 3997-3998). 4πbL(L+2) = o(Tl) holds when
T/log q -> infinity, as printed, and the Scope paragraph after
Lemma 4.4 states that the bound is on the scale of the reduced second
moment and is divided by a^2L^2 on the scale of Ĝ_χ. The first site is
inside the mirrored statement of Lemma 4.4; nothing forces an edit.

**M1.** No edit, by the authors' decision.

**I9, Proposition 5.1(e)** (l. 1707). The proposition assumes
q >= q_0(ε_0), the point from which A1-A8 hold (a threshold that
depends on C, as Section 1 says). A8 gives H(λ(q)) > 0, that is
λ(q) > 3 - sqrt 6 = 0.5505 > 1/2, and then Corollary 3.5 gives
θ_0 << l^4 (qT/2π)^{-ε_0/16}, with no C in the constant. The printed
"<<_{K,ε_0}" is true there; C enters through q_0 only.

## Edits

Format: finding, location, old, new, why the new text is true, ledger.

### E1a. Section 1, after the defining display (l. 222); package l. 75
- Old: "The lower bound on $C$ is what makes $X < q/2$ (Appendix~B.4)".
- New: "... makes $X < q/2$ at this $T$ (Appendix~B.4)". The package
  sentence ("(Article, Appendix~B.4)") receives the same three words.
- Why: B.4 proves X < q/2 from C >= 2 + ε_0 for T = (log q)^{2+ε_0}
  only; for cT with c > π the same C does not suffice (E1c). Confirmed:
  the qualifier is needed once Appendix E varies T.
- Ledger: nothing removed.

### E1b. Appendix E, "Uniformity in T" (l. 3983-3984)
- Old: "In particular the constant-factor class
  $T \asymp (\log q)^{2+\varepsilon_0}$ is covered."
- New: "... is covered when $C > 2 + \varepsilon_0$."
- Why: the paragraph covers (log q)^{2+ε} <= T <= (log q)^A under
  C >= A. If C > 2 + ε_0, take A = C and any ε < ε_0; then
  c_1 (log q)^{2+ε_0} <= T <= c_2 (log q)^{2+ε_0} lies in the range for
  all large q. At C = 2 + ε_0 the class is in the range only if
  c_2 <= 1, and A5 fails for c > π (E1c).
- Ledger: the unconditional "is covered" is withdrawn.

### E1c. Appendix E, last sentences (l. 4023-4025)
- Old: "replacing $T$ by $cT$ enters A7 only through
  $l \to l + \log c$, and divides the three $T$-terms of A8 by $c$ up
  to the same shift of $l$. The thresholds are not recomputed here."
- New: the same two clauses, then: "and turns the half $X < q/2$ of A5
  into
  λ log c < (C - 2 - ε_0) loglog q + log π + (C loglog q/log q) log(T/2π),
  with $\lambda$ and $T$ those of Section 1. For $C > 2 + \varepsilon_0$
  this holds for all large $q$ at every fixed $c$. At
  $C = 2 + \varepsilon_0$, the value at which the tables are computed,
  it holds for every $c \le \pi$ once $T > 2\pi$ and fails for all
  large $q$ when $c > \pi$, so a constant factor $c > \pi$ needs
  $C > 2 + \varepsilon_0$. The thresholds are not recomputed here."
- Derivation. With T = (log q)^{2+ε_0} and X_c = exp(λ l_c),
  l_c = log(qcT/2π): X_c < q/2 iff
  λ(log q + log(T/2π) + log c) < log q - log 2, iff
  λ log c < (1-λ) log q - log 2 - log(T/2π) + (1-λ) log(T/2π). Insert
  (1-λ) log q = C loglog q and log(T/2π) = (2+ε_0) loglog q - log 2π:
  the right side is (C-2-ε_0) loglog q + log π + (C loglog q/log q)
  log(T/2π). Equivalently log(q/2X_c) = (C-2-ε_0) loglog q + log π -
  λ log c + (C loglog q/log q) log(T/2π), the reader's formula; at
  c = 1 it is the display of B.4.
- Why the three statements are true. C > 2 + ε_0: the first term tends
  to infinity, the left side is at most |log c|. C = 2 + ε_0, c <= π:
  the last term is positive for T > 2π, and λ log c <= log π because
  0 < λ <= 1 (for c < 1 the left side is negative). C = 2 + ε_0,
  c > π: the right side tends to log π, the left to log c.
- Recomputed (`checks26.py`): the display agrees with log(q/2X_c)
  computed directly to 1.3e-28 on a grid of 270 points; at C = 2 + ε_0
  and c = 10, X >= q/2 from q = 10^58.49, 10^104.29, 10^245.42 on
  (ε_0 = 0.5, 1, 2), and at c = 100 from 10^11.00, 10^21.07, 10^53.04
  on, without return up to 10^600; c = 1, 3, π hold on the whole grid.
  The reader printed 10^21.5 and 10^53.5 for the last two; the
  difference is the reader's coarser grid and changes nothing. For
  c = 3.2 the failure lies beyond 10^600: the last term decays like
  (loglog q)^2/log q.
- One display is added (unnumbered). A4 (LT/2π >= 1) and A6
  (D_0 <= T/4) also contain T; the sentence does not claim to list
  everything that moves, and gate (a) already treats A6.
- Ledger: nothing removed.

### E3. Section 10, "Imports from Part I" (l. 2315-2317)
- Old: "gives $D_0 \le 0.57\,l^2$ at $\lambda = 2 - \delta$ against
  Part~I's $0.14\,l^2$ ... Both figures are the coefficient of $l^2$
  in $D_0$, not the ratio $D_0/T$".
- New: "gives $D_0 \le 0.57(1+\varepsilon_0/4)^2\,l^2$ at
  $\lambda = 2 - \delta$ against Part~I's
  $D_0 \le 0.141(1+\varepsilon_0/4)^2\,l^2$ ... Both figures bound the
  factor $(3\lambda/8)^2$ of $D_0$, not the ratio $D_0/T$".
- Why: D_0 = (3λ/8)^2 (1+ε_0/4)^2 l^2 (Corollary 3.5).
  (3λ/8)^2 < (3/4)^2 = 0.5625 <= 0.57 for λ < 2 and
  < (3/8)^2 = 0.140625 <= 0.141 for λ < 1. The old figures were false
  as bounds for D_0/l^2: the coefficient is 0.178, 0.220, 0.316 at
  λ = 1 and 0.712, 0.879, 1.266 at λ = 2 for ε_0 = 0.5, 1, 2.
- The reader proposed "0.14 (1+ε_0/4)^2 l^2" for Part I. That is not a
  bound: (3λ/8)^2 > 0.14 once λ > 0.99778, which λ(q) exceeds for
  large q. Hence 0.141 with "<=".
- Ledger: both old figures and "are the coefficient of l^2" withdrawn.
  The later "9/64 = 0.14" in the same sentence is a rounding of the
  limit of D_0/T and was not touched.

### G1. Lemma 3.4, "Per-character and conductor adaptations" (l. 1032-1034)
- Old: "$N_\chi(t+1)-N_\chi(t) \le A_0\log(q(t+3))$
  (Montgomery--Vaughan, ..., Thm.~14.5; Iwaniec--Kowalski Thm.~5.24)".
- New: "$... \le A_0\log(q(t+3))$, which follows from the
  Riemann--von Mangoldt formula with its remainder $O(\log q(t+2))$
  uniform in $\chi$ (Montgomery--Vaughan, ..., Thm.~14.5;
  Iwaniec--Kowalski Thm.~5.24)".
- Why: l. 1248-1250 cite the same Thm. 14.5 as the Riemann-von
  Mangoldt formula for L(s,χ). The local bound is its consequence: the
  main term (t/2π) log(qt/2πe) changes by (1/2π) log(qt/2π) + O(1)
  over [t, t+1], the remainder contributes O(log q(t+2)), and for
  bounded t the count is at most N(5) << log q; a two-sided formula
  bounds the one-sided local count from above. The edit states that
  relation, so that one number no longer stands for two statements.
- Not done: the numbers 14.5 and 5.24 are unchanged and unverified
  (see "Flagged"). The trace site (l. 1244-1250) is unchanged: N_χ(T,2T)
  is the count in (T, 2T] by Section 1, and the text already says that
  the remainder is uniform in q and κ.
- Ledger: nothing removed.

### G2a. Section 1, definition of G_χ (l. 252-253)
- Old: "on the zero side of the explicit formula
  \cite[(2.2), (2.10)]{AF26}, the Gram matrix ...".
- New: "on the zero side of the explicit formula
  (\cite[(2.2), (2.10)]{AF26} for $\zeta$ and even test functions; for
  $L(s,\chi)$ and test functions that need not be even,
  \cite[Prop.~2.1 with \S7.3(i)]{paper}), the Gram matrix ...".
- Why: AF26 (both versions) states (2.1)-(2.2) "for F ∈ C_c^2(R)
  even", for ζ, with P_X the cosine sum. The entries of G_χ use
  hat F(γ) = hat φ(γ-τ_k) hat φ(γ-τ_k'), which is not even, and the
  zeros of a complex χ are not symmetric. The source's Proposition 2.1
  is stated for arbitrary f, g ∈ C_c^2 supported in [-L/2, L/2], and
  its Section 7.3(i) says that it holds for L(s,χ) with
  P_{X,χ}(τ) = -(1/π) Re Σ Λ(n)χ(n) n^{-1/2-iτ}, which equals the
  density printed in Lemma 4.1, Step 1.
- Ledger: nothing removed.

### G2b. Lemma 4.1, Step 1 (l. 1191-1192)
- Old: "(v1: \cite[Prop.~2.1]{paper})". New:
  "(v1: \cite[Prop.~2.1 with \S7.3(i)]{paper})".
- Why: as G2a; the sentence concludes "therefore applies to L(s,χ)",
  which is Section 7.3(i).

### G3a. Section 1, "Admissibility" (l. 369-370)
- Old: "and the $T$-range over which the theorem holds are collected
  in Appendix~E". New: "and an observation on the range of $T$ are
  collected in Appendix~E".
- Why: Appendix E introduces the range as "an observation on the
  proof, not a theorem of this paper".
- Ledger: "over which the theorem holds" withdrawn as an assertion;
  the observation itself is in Appendix E (d).

### G3b, M5. Remark 1.3 (l. 537-539)
- Old: "... in \cite{Sono}, the latter with the same lower exponent as
  here. The corollary therefore admits a common-window variant: fix
  one".
- New: "... in \cite{Sono}, the latter with the lower exponent $2$
  where $2 + \varepsilon$ is required here. Granted that extension,
  the corollary admits a common-window variant when $C \ge A$: fix
  one".
- Why: the range of the preceding sentence starts at
  (log q)^{2+ε}, Sono's at (log Q)^2 as printed (M5). The variant uses
  Theorem 1.1 at a T that is not (log q)^{2+ε_0}, which is the
  extension of Appendix E and needs its hypothesis C >= A; on the
  support of W, q >= Q gives T <= (log Q)^A <= (log q)^A (G3).
- Ledger: "the same lower exponent" withdrawn (false); "therefore"
  withdrawn (the inference rested on an observation).

### G3c, M4. Remark 1.3 (l. 545-547)
- Old: "In the unweighted form the same holds above the $\sqrt Q$
  split, with $A + 1$ in place of $A$ at the bottom of the range."
- New: "In the unweighted form the same holds above the $\sqrt Q$
  split with the upper exponent $A + 1$ in place of $A$, since
  $(\log Q)^A \le (2\log q)^A$ there, so that the extension is used
  with $C \ge A + 1$."
- Why: for sqrt Q < q <= Q, log Q < 2 log q, so
  T <= (log Q)^A <= (2 log q)^A <= (log q)^{A+1} once log q >= 2^A; the
  lower end is unchanged because log q <= log Q. A + 1 is therefore the
  upper exponent of the T-range (M4), and Appendix E then asks
  C >= A + 1. Any A' > A would do; A + 1 is kept because the package
  quotes it.
- Ledger: "at the bottom of the range" replaced by the fact it stood
  for (d).

### G3, package (l. 190-193 and l. 1319-1322)
- Old (l. 190-193): "Theorem~1.1 holds uniformly for every $T$ with
  ..., and Remark~1.3 derives a common-window variant of the corollary
  from it".
- New: "the proof of Theorem~1.1 extends, when $C \ge A$, to every $T$
  with ..., an observation that the Article does not state as a
  theorem, and Remark~1.3 states a common-window variant of the
  corollary conditional on it".
- Old (l. 1319-1322): "... \S C4(i)) extends Theorem~1.1 to every $T$
  with ..., and Remark~1.3 derives a common-window variant of the
  corollary from it."
- New: "... \S C4(i)) argues that the proof of Theorem~1.1 extends,
  when $C \ge A$, to every $T$ with ..., and Remark~1.3 states a
  common-window variant of the corollary conditional on it."
- Why: these two sentences describe the present Article. The scope
  note for Versions 2.2-2.3 (package l. 1622-1628) describes what
  Version 2.3 added and was left as a record.
- Ledger: "holds uniformly" and "derives" withdrawn.

### G4a. Section 1, "Admissibility" (l. 374-376)
- Old: "up to the absolute constant of Lemma~3.4, which is argued to
  fit its $L^2$ slack (Corollary~3.5), not computed."
- New: "up to the absolute constant of Lemma~3.4, which is not
  computed; the statement of the lemma leaves it a slack $L^2$
  (Corollary~3.5)."
- Why: Corollary 3.5 says only that the lemma's factor L, where its
  proof gives L^{-1}, leaves room L^2. No argument that the constant
  (which contains A_0) fits is printed.
- Ledger: "is argued to fit" withdrawn; the slack is retained (d).

### G4b. Table 1, row A7 (l. 3860-3861)
- Old: "restored rather than absorbed into $\ll l^4$
  (Corollary~3.5), is the convention that defines $q_0$".
- New: "restored rather than absorbed into $\ll l^4$ (Corollary~3.5)
  and the absolute constant of Lemma~3.4 set to $1$, is the convention
  that defines $q_0$".
- Why: θ_0 is defined with the absolute implied constant of Lemma 3.4
  restored (Corollary 3.5); condition A7 as printed omits that
  constant, so A7 is θ_0 <= 1 only with the constant set to 1.
- Ledger: nothing removed. Table 2 is untouched.

### I2a. Section 1 (l. 227-228); package l. 79-81
- Old: "run at an arbitrary fixed $\lambda \in (0,1)$; the
  specialisation $\lambda = \lambda(q)$ is made in Section~5."
- New: "run at an arbitrary fixed $\lambda \in (0,1)$, except where
  they evaluate a threshold, a scope or a rate at $\lambda(q)$ and say
  so; the specialisation ...".
- Package, old: "all run at an arbitrary fixed $\lambda \in (0,1)$,
  and the endgame specialisation $\lambda = \lambda(q)$ is made only in
  its assembly section." New: "..., except where they evaluate a
  threshold, a scope or a rate at $\lambda(q)$ and say so, and the
  endgame specialisation $\lambda = \lambda(q)$ is made in its assembly
  section."
- Why: the sites the reader lists are of these three kinds and each
  names λ(q), C or the parameter choice: Corollary 3.5 (thresholds at
  C = 2 + ε_0, "recall λ -> 1"), Lemma 3.4, Step 4 ("automatic at the
  parameter choice"), Lemma 4.1, Step 4 ("uniformly in λ = λ(q)"),
  Lemma 4.3 (H(λ_1(q)), "at C = 2 + ε_0"), the Scope paragraph and
  Remark 4.5(ii) ("at the parameter choice of Theorem 1.1"). (R2)'s
  log T and l >= 63 and (R6)'s condition A5 do not involve λ(q).
- Ledger: the scope word "only" of the package sentence is withdrawn.

### I2b. Section 6, (R1) (l. 1788-1789); package l. 662
- Old: "both $o(\mathrm{main})$ since $X/q \to 0$ at $\lambda < 1$."
- New: "both $o(\mathrm{main})$ since $X/(qTl) \to 0$." The package
  sentence, marked verbatim, is changed in the same words.
- Why: B.7 gives |O_1|/M <= X/((q-2)Tl) and |O_2|/M <= X/((q-2)Tl^2)
  up to constants, and X/(qT) <= q^{λ-1} at fixed λ < 1,
  = (2π)^{-λ}(log q)^{-C}(1+o(1)) at λ(q). At λ(q) with C = 2 + ε_0
  the old reason is false: X/q -> 1/2π (B.7, last sentence of the
  comparison).
- Ledger: "X/q -> 0 at λ < 1" is retained in B.7 (I2c), class (d).

### I2c. Appendix B.7 (l. 3116-3118)
- Old: "At fixed $\lambda < 1$ both ratios are $o(1)$ with a
  power-of-$q$ margin, which is the \textup{(R1)} claim
  ``$o(\mathrm{main})$ since $X/q \to 0$''."
- New: "At fixed $\lambda < 1$ both ratios are $o(1)$ with a
  power-of-$q$ margin, since $X/q \to 0$."
- Why: the quotation no longer exists after I2b; the fact stays.
- Ledger: the quotation is class (c); the fixed-λ fact is retained (d).

### I3. Proof of Lemma 4.3 (l. 1419-1420)
- Old: "... remarks that ``the reader loses nothing by taking
  $w = 1$''. The exact finite-$L$ taper factor".
- New, inserted between the two sentences: "The upper bound
  $w \le L/8$ is not in the list of its \S7.1. The proofs of its
  \S\S2--5 use it at two places: for $C_2L/(4w) \ge 1$ in the
  computation of its (2.18), where $C_2 \ge 4$ is the constant of its
  (2.13) (Appendix~B.6), and for the remainder of
  $(L-2w)^3 = L^3 - 6wL^2 + O(w^2L)$ in the proof of its
  Proposition~5.6. At $w = 1$ both hold for $L \ge 4$, so condition A3
  suffices."
- Choice: A3 stays L >= 4. The authors preferred L >= 8 unless two
  lines show that 4 suffices; they do. (i) The hypothesis list under
  which the article imports Sections 4-5 of the source is the source's
  Section 7.1 ("Nothing in Sections 4-5 used that φ is flat-topped,
  only: ..."), which contains no relation between w and L. (ii) In the
  source text, "(2.11)" and "L/8" occur at: the definition; "note
  c_ϱ L/4w >= 1 by (2.11)" before (2.18); "with 1 <= w <= L/8" at the
  end of the proof of Proposition 5.6; the hypothesis line of
  Theorem 5.8; and "take w := 1 in (2.11) (so L >= 8 ...)" in Section
  6. Every other occurrence of w in Sections 2.3-5 (grep)
  uses w >= 1 or 1 - 2w/L <= a, b only. The first use needs L >= w
  because c_ϱ >= 4 (the source prints "(>= 4)"; here C_2 = 31.26); the
  second is an O-statement valid for 2w <= L. The article's own uses
  of A3 are a >= 1/2 and D_0 >= 9/4 (Lemma 3.4, Step 1; Corollary 3.5).
- Notation: the source's c_ϱ is written C_2, as in B.6, because c_ϱ is
  the Gevrey exponent in Section 3.
- Consequence: no number moves. "A1-A4 hold for q >= 10^5.5" stays
  true. Largest roots at ε_0 = 0.5, 1, 2, recomputed as exponents of
  10: A2 none, 1.9702, 3.7407 (printed 1.98, 3.75); A3 3.4845, 4.0516,
  5.4361 (printed 3.49, 4.06, 5.44); A4 1.3559, 2.0192, 3.7412
  (printed 1.36, 2.02, 3.75). Had A3 been
  L >= 8 the roots would be 10^5.26, 10^5.78, 10^7.05 (5.2558, 5.7747,
  7.0495) and D.7's "Condition A3 is restated as L >= 6" would have
  needed rewriting.
- Table 2, recomputed with the exact C_ϱ^2: A7 roots 10^313.009,
  10^147.503, 10^70.513, printed 313.01, 147.50, 70.51; A8 roots
  10^8.976, 10^9.198, 10^13.213, printed 8.98, 9.20, 13.21. No
  threshold changes.
- Ledger: nothing removed.

### I4. Montgomery-Taylor theorem, last sentence of the statement (l. 3618-3621)
- Old: "The error terms are those of Theorem~1.1 with one change: the
  coefficient of the $C\log\log q/\log q$ term is ...".
- New: "The error terms are those of Theorem~1.1 with the functional
  and the taper constants of D.5 and the window constants of D.1(v),
  D.4 and D.7; in particular the coefficient of the
  $C\log\log q/\log q$ term is ...".
- Why: Section 5 already lists what moves: Proposition 5.1(e) with
  C_ϱ^MT of D.4, (f) with C_2 <= 32.6 of D.1(v), (g) with H^* of D.5,
  (h) with the limits of a, b of D.7 and the taper constant 0.704570/L
  of D.5 against 0.6429136/L. "One change" contradicted that list.
- This edits a theorem statement (not one of the four mirrored ones);
  the display and the constants are unchanged.
- Ledger: "with one change" withdrawn.

### I5. Appendix A.5 (l. 2435-2437)
- Old: "the one \texttt{sorry} is an intentional specification, the
  main theorem, pending the full \S3--\S6 formalization. Among them,
  27".
- New: "the one \texttt{sorry} is an intentional specification,
  pending the full \S3--\S6 formalization. It states the simple-zero
  clause of Theorem~1.1 without the rate: for every
  $\varepsilon_0 > 0$ and $\varepsilon > 0$ there is $Q_0$ such that,
  for every prime $q \ge Q_0$ and $T = (\log q)^{2+\varepsilon_0}$, the
  inequality of Theorem~1.1 holds with $2/3 - \varepsilon$ in place of
  $2/3 - O(\cdot)$. It does not contain the $5/6$ clause. Among the
  163, 27".
- Why: `family_averaged_two_thirds (ε₀ : ℝ) (hε₀ : 0 < ε₀) : ∀ ε > 0,
  ∃ Q₀ : ℕ, ∀ q, Nat.Prime q → Q₀ ≤ q → (2/3 - ε) * Σ_{χ ≠ 1}
  Ncount q χ T 2T ≤ Σ_{χ ≠ 1} N0simple q χ T 2T`, T = `height ε₀ q` =
  (log q)^{2+ε₀}; `Ncount` counts the zeros in the open strip with
  T < Im ρ <= 2T with multiplicity, `N0simple` those with Re ρ = 1/2
  and multiplicity 1. The sums are not divided by q - 2, which is
  equivalent. No rate, no distinct zeros.
- "Among them" became "Among the 163" because the inserted sentences
  separate it from its antecedent; 27 of the 163 are in `HeightAxis`
  (grep: 163 declarations, 27 there, the one `sorry` in
  `FamilyTheorem`).
- Ledger: "the main theorem" withdrawn (the specification is weaker
  than Theorem 1.1).

### I6. Appendix D.1(v) (l. 3412-3413)
- Old: "the $C_2 \le 31.3$ of the B.6 envelope
  $\psi = \min\{L, 2/|r|, C_2/(wr^2)\}$."
- New: "the $C_2 \le 31.3$ of the branch $C_2/(wr^2)$ of the B.6
  envelope."
- Why: B.6 defines ψ as a minimum of four terms, with ||φ||_1 in place
  of L and the Gevrey branch.
- Ledger: the three-term formula is withdrawn as a description of the
  B.6 envelope; as the source's (2.17) it is cited in B.6 (a).

### I7. Section 1, error display paragraph (l. 407-408)
- Old: "the trace error, $O(1/T)$ by Lemma~4.1". New: "the trace
  error, $O(l/T)$ by Lemma~4.1".
- Why: Lemma 4.1, Step 4 and Proposition 5.1(a) state
  T_q << l/T + q^{-1/2+o(1)}, and "two powers of log q below the trace
  error" (after Lemma 4.4 and in Section 5) is true for l/T against
  (log q)^{-3-ε_0}.
- Ledger: the sharper O(1/T) is a true fact (the remainder is O(l)
  against avg N of order Tl). It is recorded where it is derived:
  Lemma 4.1, Step 4 ("the O(log qT) remainder ..., converted lossily to
  O(l/T)") and Appendix E ("convert its O(l) remainder lossily to
  l/T"); class (a).

### I8. Section 8 (l. 2154-2158)
- Old: "The audit that preceded this version read every statement
  against its proof, recomputed every printed constant, and verified
  every external citation at its source. Two further instances read
  the zero side and the prime side blind."
- New: "The audit of 4--5 September 2026, on Versions 2.4.2 to 2.4.5,
  read every statement against its proof, recomputed every printed
  constant, and checked the external citations at their sources where
  these could be obtained; the theorem numbers cited from the books of
  Montgomery--Vaughan and Iwaniec--Kowalski have not been checked. Two
  further instances read the zero side and the prime side blind. The
  batches of changes from Version 2.4.6 to the bandwidth and the rate
  of the present version were each read by an instance that had not
  written them. The text of 21 November 2026 was then read end to end
  by one instance that had not seen it; it recomputed the thresholds of
  Table~2 and the roots of conditions A1--A8 and checked the imports
  against the source at statement level, and the corrections it
  prompted were made afterwards. Remark~3.6 was written after the
  batch readings; one reader, the same, has checked it against
  Connes's text."
- Why, sentence by sentence. (1) `audit-242/README.md`: four phases on
  4-5 September 2026; Phase 1 on the 2.4.2 text (hypotheses used
  against hypotheses stated, every statement), Phase 3 on 2.4.3 (133
  distinct constants recomputed by independent code), Phase 2 on 2.4.4;
  closed with 2.4.5. `audit-242/PHASE0-citations.md`, item 6: the
  numbers of Iwaniec-Kowalski and Montgomery-Vaughan "UNVERIFIABLE";
  item 5 partial; items 2 and 9 at one remove. The old "verified every
  external citation at its source" was therefore false before
  Remark 3.6 existed. `PLAN-HUMAN.md` l. 219-222 keeps the book check
  open. (2) `PHASE2-hostile-read-A1.md`, `-A2.md`. (3) Records of a
  reader other than the writer: `audit-242/prose246/REFEREE-R1..R3`
  (2.4.6), `audit-247/` (2.4.7: four chain audits and a cold read),
  `audit-247/VERIFY-248.md`, `audit-25/VERIFY-25.md`,
  `audit-25/CHANGES-251.md` with `REVIEW-251-BATCH2.md`,
  `REVIEW-J1-BATCH.md`, `REVIEW-HYC-CERT-BATCH.md`. (4)
  `audit-25/COLD-READ-26.md`, its verdict paragraph and its table of
  what was recomputed. (5) `audit-25/CHANGES-251.md`, section "Connes
  remark", and the reader's table for Remark 3.6.
- The sentence about the present batch says only that corrections
  followed; whether they are read by a second instance is not asserted.
- Ledger: "verified every external citation at its source" withdrawn;
  "the audit that preceded this version" made specific, class (c).

### I9. Section 5, opening (l. 1584)
- Old: "($\theta_0 \ll_{K,\varepsilon_0} (\log q)^{-K}$ for every
  fixed $K$)". New: "(... for every fixed $K$, uniformly in
  $\lambda \ge 1/2$)".
- Why: the paragraph begins "Fix λ < 1", so no threshold q_0 protects
  the statement, and the constant depends on λ: θ_0 <= c l^4
  (qT/2π)^{-λε_0/8}. For λ >= 1/2 the exponent is at most -ε_0/16 and
  L <= l, D_0 <= (3/8)^2(1+ε_0/4)^2 l^2, which is the last display of
  the proof of Corollary 3.5; the constant then depends on K and ε_0
  only. The reader's "depends on C" is this dependence read at λ(q).
- Proposition 5.1(e) is unchanged (see "Verdicts without an edit").

### M2. Remark 3.6 (l. 1122-1124, 1134-1136, 1144)
- Old: $h$, $W(h)$, $\widehat h$, $h_F$, $W(h_F)$,
  $W(h_{f_k * f_{k'}^\sharp})$. New: the same with $\eta$.
- Why: within Section 3, h is the bump e^{-1/t} (proof of Lemma 3.3)
  and the lattice spacing 2π/L (Lemma 3.4, Step 3). η does not occur in
  Section 3. One display changes by the renaming only. No other clash
  (C, ψ, F) was touched, by the authors' decision.

### M7. Lemma 3.2, Step 2 (l. 752-753)
- Old: "By Lemma~3.1, $c^{*}\widehat A_\chi c$ is the pull-back ...".
- New: "By the proof of the source's Proposition~4.1, run per
  character as in Lemma~3.1, $c^{*}\widehat A_\chi c$ is the pull-back
  ...".
- Why: the statement of Lemma 3.1 gives ranks, traces and positive
  indices only. The decomposition is in the proof of the source's
  Proposition 4.1: "c^*Ac = Q(Ac), where A ... is the evaluation map
  c -> (ℓ_{γ_ρ}(c)) and Q is the orthogonal direct sum of the 1 × 1
  forms m_ρ|x|^2 ... and of the 2 × 2 forms ... of signature (1,1)".
  It uses the invariance of the zero multiset under ρ -> 1 - conj ρ and
  hat φ real on R, the two facts Lemma 3.1 states per character.
- Ledger: nothing removed.

### M8. Proof of Proposition 5.1, (h) (l. 1755-1756)
- Old: "(h) is $1 - 2w/L \le b \le a \le 1$ (Lemma~3.4, Step~1; the
  notation of Section~4)".
- New: "(h) is $1 - 2w/L \le b \le a \le 1$ (the source's (2.14); the
  outer bounds are in Lemma~3.4, Step~1 and the notation of
  Section~4)".
- Why: the chain is the source's (2.14) verbatim; the two places
  formerly cited give 1 - 2w/L <= a <= 1 and b in [1 - 2w/L, 1].
- Ledger: nothing removed; b <= a is kept.

### M10. Introduction (l. 119)
- Old: "$O(1)$ to $\Frob{\Ghat_\chi}^2$". New: "$O(1)$ to the family
  average of $\Frob{\Ghat_\chi}^2$".
- Why: Lemma 4.4 bounds the class contribution to the averaged second
  moment: 4πbL(L+2)/(a^2L^2) = O(1). Per character nothing of the kind
  is proved (Lemma 3.2, Step 4 explains why). Words are used because
  the symbol for the average is defined in Section 1.

### M11. Appendix A.3 (l. 2419-2420)
- Old: "Numerically, $|\int_0^1\varrho_B'(y)\e^{-i\beta y}\,dy|$ fits
  $\e^{2.88 - 1.53\sqrt\beta}$".
- New: "Numerically, the local maxima of $|\int_0^1 ...|$ fit
  $\e^{2.89 - 1.53\sqrt\beta}$".
- Why (`fit26.py`, 160 000-node Gauss-Legendre): the function
  oscillates; the least-squares fit of log|J| on all sampled points of
  [20, 400] is 2.30 - 1.535 sqrt β with R^2 = 0.980, and at β = 50
  log|J| = -9.44 against -7.94 from the printed formula. Over the 53
  local maxima the fit is 2.8877 - 1.5288 sqrt β, R^2 = 0.99987, with
  the maxima located on a grid of step 0.05 (2.8874 at step 0.1,
  2.8865 at 0.25, 2.8818 at 0.5). The printed 2.88 is the value on the
  coarse grid; 2.89 is the rounding of the converged value. 1.53,
  0.9999 and the factor 2.3 (1.5288/(2/3) = 2.293) stand.
- Ledger: the pointwise claim is withdrawn.

### M13. Table 3, row of Appendix C (l. 3696-3697)
- Old: "its window is the Gallagher boxcar, unrelated to $\varphi$".
- New: "used by Section~10 only, not by Theorem~1.1 or the variant;
  its window is the Gallagher boxcar, unrelated to $\varphi$".
- Why: the table lists what "the variant uses as written". Appendix C
  is referred to from Section 10 (l. 2376-2379) and from itself only.
- Ledger: nothing removed.

## Mechanical state of the working copies

- `scripts/math_freeze_check.py base work`, article: 118 blocks before,
  119 after; four changed (the display of Remark 3.6 by the renaming of
  M2; Table 1 by G4b; Table 3 by M13; the statement of the
  Montgomery-Taylor theorem by I4) and one new (the display of E1c).
  Package: 14 and 14, none changed. The four mirrored environments and
  the statements of Theorem 1.1, Corollary 1.2, Lemma 3.2 and Lemma 4.4
  are byte-identical to the baseline in both files. No theorem-like
  environment was added or removed.
- `scripts/prose_lint.py`: output identical to the baseline for both
  files (compared with `diff`).
- Not run: `scripts/check_consistency.py` (it reads the repository
  paths) and the builds.

## Flagged for the author's decision

1. **M12, statement of Corollary 1.2** (mirrored; not edited). The
   statement of an asymptotic result carries "requires
   $Q > q_0(\varepsilon_0)$" with a q_0 that Section 1 and Appendix E
   call nominal. Proposed replacement of the last sentence, in both
   files (the package has `\ref{sec:stmt}` where the article has
   `\ref{sec:setup}`):
   old: "Throughout, $\varepsilon_0$ and $C$ of Section~\ref{sec:setup}
   are fixed and enter via $T_q$, $\lambda$ and the threshold $q_0$:
   the $W$-weighted form requires $Q > q_0(\varepsilon_0)$, since $W$
   is supported in $[1,2]$ and hence $q \ge Q$ on the support, while
   the unweighted form, which splits at $\sqrt Q$, requires
   $Q > q_0(\varepsilon_0)^2$."
   new: "Throughout, $\varepsilon_0$ and $C$ of Section~\ref{sec:setup}
   are fixed and enter via $T_q$ and $\lambda$; the implied constants
   depend only on them."
   Ledger for the proposal: both threshold facts stay in the proof
   ("$Q > q_0$ already puts every modulus in the support above the
   threshold"; "$q > \sqrt Q > q_0$ for $Q > q_0^2$") and in Appendix E
   ("Corollary 1.2 inherits these thresholds ..."), class (a). The new
   clause is true: Theorem 1.1's constants depend on ε_0 and C only,
   and the proof adds the factor max(2, 2^{ε_0}).
2. **G1, the theorem numbers.** Montgomery-Vaughan Thm. 14.5 and
   Iwaniec-Kowalski Thm. 5.24 could not be read (books; already open in
   `PLAN-HUMAN.md`). To check: that each is the zero-counting formula
   for L(s,χ) with remainder uniform in χ, and whether it counts
   |γ| <= T or 0 < γ <= T. If it is two-sided, the trace site
   (l. 1248-1250) needs the one-sided form, which the same proof gives.
   Proposed wording there once the number is known: "the second by the
   Riemann--von Mangoldt formula for the zeros of $L(s,\chi)$ with
   $0 < \gamma \le t$, whose remainder $O(\log q(t+2))$ is uniform in
   $\chi$ ([reference])". The clause added at l. 1032 is true for
   either form.
3. **I3, second half.** Appendix E says that it "collects the
   smallness and positivity conditions the proof uses". Appendix B.6
   and Proposition 7.1 also use l >= 63 (for the explicit
   B_I^2 <= l^2/4; only << l^2 is consumed). Not edited, because the
   authors' decision on I3 concerns A3 only. If the condition is to be
   named, a sentence after the roots of A5 would be: "The explicit
   majorant of Appendix~B.6 uses in addition $l \ge 63$, which holds
   from $q > 10^{23.82}$, $10^{22.99}$ and $10^{21.39}$ on, below the
   thresholds of Table~2." (roots 23.8113, 22.9877, 21.3891). Section 1
   (l. 362) says "uses eight ... conditions", without "the", and needs
   no change.
4. **E1, a new display** in Appendix E. If no display is wanted there,
   the inequality can be set inline; its content should stay.
5. **M11, the constant 2.88 -> 2.89.** A fitted intercept; the change
   follows from naming the fitted object. If the authors prefer to keep
   the coarse-grid value, the sentence should say "about".

Observed outside the 29 findings and not edited:

- Package l. 97: the lattice states are printed
  $\varphi(u)\e^{-i\tau_k u}$, the article has $\e^{i\tau_k u}$ (with
  hat φ(ξ) = ∫ φ(u) e^{-iuξ} du, the article's sign gives
  hat f_k(ξ) = hat φ(ξ - τ_k)).
- Package l. 227 and l. 941 ("$\theta_0 \le (\log q)^{-K}$ for every
  $K$") and l. 946 (the ratio "$\asymp$" for the (R2) end effects)
  predate the 2.5.1 corrections of Proposition 5.1(e) and (f), which
  print $\ll_{K,\varepsilon_0}$ and $\ll$. They are not restatements
  of a sentence corrected in this batch and were left.
- Package l. 188-189 and 1318: "run-in robustness paragraph before the
  corollary" as the place of the T-range material, which is now
  Appendix E.
- Article l. 2318: "9/64 = 0.14" (0.140625; Appendix E prints the
  exact value).
- Lemma 3.4: N_χ(t), with one argument, is not defined in Section 1.

## What I did not verify

- The theorem numbers in Montgomery-Vaughan and Iwaniec-Kowalski
  (item 2 above), and the T-ranges of Sono and of
  Conrey-Iwaniec-Soundararajan quoted in Remark 1.3 (M5 uses the range
  as printed).
- The source's proofs. For I3 the claim "two places" rests on a text
  search of the `pdftotext` output for "(2.11)", "L/8" and every
  occurrence of w in Sections 2.2-5, and on the source's own sentence
  in its Section 7.1; a use hidden in a formula that the text
  extraction broke would have been missed.
- Connes beyond Theorem 1, Corollary 2 and the opening of Section VIII:
  the trace identity for the lift and the normalisation of the measure
  are the cold reader's check, not mine.
- For I8: the audit records were read at their heads and summaries
  (README files, verdict sections), not in full; "each" batch from
  2.4.6 on rests on the list of records given in the entry.
- The Lean build; the Lean statement was read as text.
- G4: the reader's estimate 600 A_0/L^2 of the hidden constant of
  Lemma 3.4 was not recomputed; no sentence now depends on it.
- M6 for parameters outside the lemma's hypotheses; the closed-form
  argument covers every q >= 5 with X < q/2, T >= 1 and L <= l.
- The compiled output: no build, so line breaks, the new display and
  the longer table cells of Tables 1 and 3 were not seen on the page;
  `check_consistency.py` was not run on the working copies.
- Hua-Yang's papers were not opened; no finding required them.

## Addendum by the coordinator (Claude), 21 November 2026, 17:04

The corrector's notes above describe its 31 hunks. What was applied to
the repository is audit-25/batch-26-applied.diff: those hunks, ten
hunks of mine, the second reader's six fixes
(audit-25/REVIEW-26-BATCH.md) and five of the nine sites it found
missed. Where this addendum and the notes above disagree, the addendum
is the later state.

### My ten hunks (read by the second reader, all OK)

- Appendix B.7: the clause "since X/q -> 0" dropped after "with a
  power-of-q margin". Ledger: (a), the fact is the first sentence of
  B.4; the margin follows from X/(qT) <= q^(lambda-1) in the sentence
  before.
- Section 10: "9/64 = 0.14" -> "9/64 = 0.140625" (Appendix E prints the
  exact value).
- Lemma 3.4 (statement) and its proof: N_chi(t+1) - N_chi(t) ->
  N_chi(t, t+1), the notation Section 1 defines; the one-argument
  N_chi(t) was undefined. Same in the package (site 1 of the reader's
  missed list).
- Appendix E: one sentence naming l >= 63 (used by the explicit
  majorant of B.6), with roots 10^23.82, 10^22.99, 10^21.39 (reader:
  23.8112, 22.9876, 21.3891).
- Package: the lattice states carry e^{+i tau_k u} as in the article;
  theta_0 "<= (log q)^-K for every K" -> "<<_{K,eps0} (log q)^-K for
  every fixed K" at two sites and "ratio asymp" -> "ratio <<" (both
  withdrawn in the article by the 2.5.1 corrections of Proposition
  5.1(e), (f)); two pointers to a "run-in robustness paragraph before
  the corollary" -> "Appendix E". Ledger: the pointer is (c).

### The second reader's fixes, applied with its replacement texts

1. I3 (proof of Lemma 4.3): "use it at two places" was false; the
   source's Proposition 4.2 also uses a >= 1/2. The sentence now says
   "name it at two places" and adds the third use, which is Lemma 3.4,
   Step 1 here. The reader read the source's Sections 2-6 and 7.1 in
   full (three pages as images) and confirms the conclusion: L >= 4
   suffices at w = 1. Condition A3 stays L >= 4.
2. G3b (Remark 1.3): the variant with C >= A is for the W-weighted
   form; "Granted the extension of Appendix E".
3. I8 (provenance): "Versions 2.4.2 to 2.4.4" and "every printed
   constant that the text determines" (133 constants: 115 match, 6
   mismatch, 12 not recomputable, in audit-242/PHASE3-constants.md).
   I also replaced "the corrections it prompted were made afterwards"
   by "were read by a further instance that had not written them",
   which is this review.
4. M13 (Table 3): the row of Appendix C removed from the table of
   objects inherited by the variant; one sentence after the table.
   Ledger: C_HLS = 16 is in Appendix C, (a); independence of phi
   relocated, (d).
5. E1c: "once T > 2 pi and lambda > 0".
6. Package: "that derivation" -> "that step".

### Missed sites: applied

- Package, N_chi(t, t+1) (site 1).
- Package: "(Since 17 August 2026 the Article also records, in its
  Appendix E, ...)" -> "(The Article also records, in its Appendix E,
  the outcome of the dedicated T-range audit of 17 August 2026: ...)"
  (site 4; the dated location was an artefact of my own hunk).
- Lemma 4.1, Step 1: the source's Proposition 2.1 with Section 7.3(i)
  is now the primary citation and AF26 (2.2) the even case (site 5).
- Corollary 3.5, proof: "(recall lambda = lambda(q) -> 1)" (site 7).
- Package: "endgame specialisation" -> "specialisation" (site 8;
  fixed vocabulary of the style contract; the assertion is unchanged).
- Package, the reconciliation term: "3.7e-3 at log q = 100 against an
  endgame margin 0.217" -> "less than 3.0e-3 at log q = 100", the
  article's figure at the present bandwidth (reader: 2.945e-3). Ledger:
  the margin 0.217 belongs to the bandwidth of the versions through
  2.5; I could not reproduce it at either bandwidth and did not
  recompute a replacement, so it is withdrawn, not relocated (site 9).

### Left open, on purpose

- G1: the theorem numbers in Montgomery-Vaughan and Iwaniec-Kowalski,
  and whether the count is one-sided (site 6). Needs the books; open in
  PLAN-HUMAN.md.
- M12: the last sentence of Corollary 1.2 (mirrored statement). The
  proposal is queued in repositioning/SANCTIONED-EDITS.md; the second
  reader found it true and its ledger right.
- Package, two historical sentences (sites 2 and 3): "The window half
  of this question closed 17 August 2026" and, in the scope note for
  2.3, "the T-range audit closed, extending Theorem 1.1 to every ...".
  Both say more than the conditional variant after G3. They are
  records of what was said at the time; whether to annotate them is
  the author's decision.
- M9: already queued on 7 September (Lemma 4.4, mirrored).
- Presentation: two overfull vboxes (1.4 pt and 2.6 pt) in the article
  build; no overfull hbox. For the presentation pass before release.

### Mechanical state after application

check_consistency.py: PASS (0 failures, 3 warnings, the same three as
before the batch). Both documents build: 53 and 22 pages. prose_lint:
no blocklist hit. Changed statement-level blocks: Remark 3.6 (the
letter h -> eta), Lemma 3.4 (notation of the zero count), Table 1 (row
A7), Table 3 (one row removed), the Montgomery-Taylor theorem (last
sentence), and one new display in Appendix E. Theorem 1.1, Corollary
1.2, Lemma 3.2 and Lemma 4.4 are unchanged and token-identical with
the package (checker rule 1e; the reader's mirrors.py).

