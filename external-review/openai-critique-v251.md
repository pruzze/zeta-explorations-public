# Assessment of the ChatGPT review of Version 2.5.1-draft (16 Nov 2026)

The review answers external-review/openai-review-prompt-v251.md. It is
archived unchanged as external-review/openai-report-v251.md (md5
674c1b1a28965d17ccab2e8946471935; Fredrik saved it as
openai-critique-v251.md, the name this project uses for its own
assessments). Read and checked on 16 November, 23:53, by Claude: each
finding that asks for a change was looked up in
latex/family-theorem.tex and each number it turns on was recomputed
(mpmath, 20 to 30 digits, floating point). Its verdicts of CORRECT
were not re-derived here.

## Its result

Of 24 items, 20 CORRECT, 3 INCORRECT (R2, B5, C4; the last two are one
finding), 1 NOT VERIFIED (C3). No obstruction to Theorem 1.1 from the
corrections; no threshold has to move (D2). It says that it did not
verify the main theorem.

## Findings in the changed text

1. **R2, Section 4: CONFIRMED.** The corrected sentence still says
   that b = L^{-1} int phi^4 is "q- and chi-independent". Since
   L = lambda l (Section 1), b depends on q through L. To be reworded:
   independent of chi, dependent on q only through L, 1 + O(1/L).
2. **B5 and C4, Appendix D.7: CONFIRMED.** "a = 0.7636 at L = 6,
   lambda = 1" is a truncation printed as an equality; recomputed
   a = 0.763627450... The lower bound a >= 0.7636 used in A8 holds by
   the monotonicity of the same paragraph. To be printed as
   0.7636....

## Findings in unchanged text

3. **Appendix D.7, condition A8: CONFIRMED, and the one of substance.**
   The text prints H*(lambda(q)) = 0.6725007 - 0.684755/log log q and
   H(lambda(q)) = 0.6666667 - 0.6666667/log log q with equality signs
   and no remainder, and says the variant's budget is the larger
   "exactly when" log log q > 3.1005, "and not below it". That is the
   crossing of the two linearisations. With
   m*(lambda) = lambda/2 + cot(lambda/sqrt 2)/sqrt 2 (checked:
   2 - m*(1) = 0.6725007037) one has
   m - m* = (1/theta - theta/3 - cot theta)/sqrt 2 > 0 for
   theta = lambda/sqrt 2 in (0, 1/sqrt 2], because every further
   Laurent coefficient of cot is negative. Recomputed: H* - H is
   +0.00070 at log log q = 2 and +0.00168 at 3, where the linearised
   difference is negative. The crossover is quoted nowhere else. It
   bears on no theorem. To be corrected: the exact budget of the
   variant is the larger for every lambda in (0, 1].
4. **Appendix D.7, condition A7: ACCEPTED as wording.** "namely
   Delta l = 16 log kappa_MT/(lambda eps_0)" is a first-order shift
   (lambda, L, D_0 and log(qT) move with q); the review's own roots of
   A7 with the constant multiplied by 1.1025 (362.168, 169.879,
   77.353) agree with the printed 362.17 and the thresholds as quoted.
   Its roots were not recomputed here.
5. **Appendix E, "The proportion it delivers at a given q is
   H(lambda(q)) less the explicit errors of Section 1": ACCEPTED.**
   The appendix says elsewhere that the constants are not all
   discharged; the sentence should speak of the budget.
6. **Decimals printed with equality signs: ACCEPTED in part.**
   m(0.9) = 1.4111 (Section 1; 127/90), I_b^{-1} e^{-4} = 2.6054
   (D.1; recomputed 2.605406...), 1.7276 10^29 = 10^{29.238}
   (Appendix E): truncations, to be marked. B.3 Step 6,
   "1/2pi = 0.15916 and 1/pi = 0.31831": **the review is wrong about
   the direction of the second.** 1/pi = 0.3183098..., so 0.31831 is
   rounded up, like 0.15916 (1/2pi = 0.1591549...). Both are upper
   bounds, which is the direction the proof of Lemma F(iv) needs; the
   sum 0.47747 <= 0.4775 stands. To be printed with <=.
7. **D4, status clause of the Montgomery-Taylor theorem: ACCEPTED.**
   "as stated, with the window constants of D.6" is accurate only
   because D.1-D.5 and D.7 are excepted in the same sentence; adding
   "the profile functional of D.5" removes the other reading. This is
   a statement-level edit of a block already changed in 2.5.1.

## Not taken over

- **D2, its interval argument** that A2, A3, A5 and A7 by themselves
  force l > 63: not checked here and not needed. What was checked: at
  the three tabulated thresholds l = 848.51, 407.51, 198.53, and l
  increases with q.
- **C3:** the supremum 0.02981 stays numerical, as the text says; the
  review's value at tau = 1, kappa = 0 (0.0298048) agrees with the
  second reader's.
- **C1, C4:** its quadratures agree with ours to the digits printed
  (I_b to 30 digits; a(6, 1) to 10). None is interval-certified, here
  or there.

## Status

Nothing has been changed in the text. Items 1 to 7 are a proposed
last batch for 2.5.1; item 3 introduces a new sentence of mathematics
and, like every correction, is to be read against the source by a
reader who did not write it.
