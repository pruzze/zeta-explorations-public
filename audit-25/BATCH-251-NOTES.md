# Correction batch 2.5.1: notes

Target: `latex/family-theorem.tex` (Version 2.5-draft as deposited). Patch:
`batch251.diff` (29 hunks, 144 insertions, 92 deletions; `git apply --check`
passes from the repository root). Edited copy: `ft-251.tex`. Line numbers
below are those of the deposited file. Every number introduced is checked
in `code/verify251.py` (mpmath, 30 digits); values and rounding direction
are given per entry. No repository file was modified.

Ledger classes (math-prose skill): (a) duplicated elsewhere, (b) standard
derivation suppressed, (c) process history, (d) retained fact. A fifth
label is used here, **withdrawn**: the deleted assertion was false or
unproved as printed, so there is nothing to retain.

## Changes

### 1. Defining display of I_b (l. 229-233). Scope (a). DISPLAY
- Old: `I_b = 7.0299\cdot 10^{-3}` inside a one-line `\[ \]`.
- New: `gather*`; second line `I_b := \int_0^1 h(t)h(1-t)\,dt = 7.02985840661\ldots\cdot 10^{-3}`.
- Evidence: I_b = 0.007029858406609656... (30 digits). The printed
  7.0299 was a rounding up; the new decimal is a truncation, marked by
  the dots. `gather*` because the one-line form would not fit the
  measure; no overfull hbox in the build.
- Ledger: nothing mathematical removed.

### 2. Lemma 3.4, Step 2 (l. 909). Scope (k)
- Old: "On the range r >= D_0 >> 1 it is (1+w)^2 r^2 (1+O(1/D_0))".
- New: "On the range r >= D_0 >= 1 it is at most (1+w)^2 r^2".
- Reason: (1+wr)^2 = w^2 r^2 (1+O(1/(w D_0))), not (1+w)^2 r^2 (...);
  at w = 1 the printed identity is off by a factor 4. The conclusion
  F(r) <= (1+w)^2 exp(-2 c sqrt(wr)) uses only 1+wr <= (1+w) r for
  r >= 1, and D_0 >= 1 is the lemma's hypothesis.
- Ledger: the asymptotic identity is withdrawn (false). Inside a proof;
  no statement or display touched.

### 3. "= 6.56e8" and "= 7.24e8" (l. 1054, 3354-3355, 3569-3570, 3691). Scope (a)
- Old: `C_\varrho^2 = ... = 6.56\cdot10^8` (three sites);
  `(C^{MT})^2 = \kappa^2 C^2 = 7.24\cdot10^8, a factor 1.1025`.
- New: `\le` at all four sites; "a factor at most 1.1025".
- Evidence: C_rho^2 = 655869104.03 (rounded up to 6.56e8);
  1.05^2 C_rho^2 = 723095687.2 <= 7.24e8; kappa_MT^2 <= 1.048722^2 =
  1.09982 <= 1.1025.
- Touches Table 2 (l. 3691, one symbol). The A7 roots do not move:
  recomputed with the exact C_rho^2, 10^361.318, 10^169.447, 10^77.136.
- Not changed: `2.6054` (l. 3234) is a correct 4-decimal rounding of
  2.605407 and the bounds 10.43, 31.3 that use it hold (10.4216, 31.2649).

### 4. b is not L-independent (l. 1341-1343). Scope (b)
- Old: "It is L-, q- and chi-independent and equals 1 + O(1/L)".
- New: "It is q- and chi-independent and equals 1 + O(1/L)".
- Reason: b = 1 - (2w/L)(1 - int_0^1 rho_B^4). No new constant is
  introduced (the value 2 int(1-rho_B^4) = 1.287203 is verified but
  not printed).
- Ledger: scope word "L-" withdrawn (false).

### 5. theta_0 quantifier (l. 1494; Prop. 5.1(e), l. 1608). Scope (h). STATEMENT (Prop. 5.1(e))
- Old: `\theta_0 \le (\log q)^{-K}` "every K" / "for every fixed K".
- New: `\theta_0 \ll_{K,\varepsilon_0} (\log q)^{-K}` for every fixed K.
- Reason: under q >= q_0(eps_0) alone the inequality with constant 1
  fails for large K (at the root of A7, theta_0 is nominally 1).
  Corollary 3.5 proves the O_K form: theta_0 << l^4 (qT/2pi)^{-eps_0/16}.
  The uses (l. 797, 1503) need one fixed K.

### 6. Section 5, the Montgomery-Taylor sentence (l. 1550-1553). Scope (f)
- Old: "nothing in ... or in Proposition 5.1(a)-(f) and (h) does, and
  (g) holds with H*(1), (H*)'(1)".
- New: (a)-(d) hold as stated; (e) with C_rho^MT of D.4; (f) with
  C_2 <= 32.6 of D.1(v); (g) as before; (h) with the limits of a, b
  and of the moment functional of D.5 and D.7.
- Reason: (h) asserts a, b = 1 - O(1/L) and J_T = 1/3 + O(1/L), false
  for phi_MT (a -> 0.9187, b -> 0.8492); (e) and (f) carry window
  constants that move.
- Ledger: "(a)-(f) and (h) unchanged" withdrawn.

### 7. Prop. 5.1(f) (l. 1610-1613). Scope (d). STATEMENT
- Old: `\mathcal E_1 + \mathcal E_2 \ll ...`, "a relative error \asymp".
- New: `|\mathcal E_1| + |\mathcal E_2| \ll ...`, "a relative error \ll".
- Reason: see entry 12.

### 8. Prop. 5.1, proof: the remaining inputs (l. 1643-1648). Scope (i)
- The proof says "The remaining inputs of the chains ... are", which
  claims the list is complete. Added one sentence: the (R3) and (R4)
  errors O(l^2 log L) and O(L^2 log L) against M-bar (source Props 5.5,
  5.6) are O(log L/(LT)) relative, and the (R3) factor
  1 + O(ell_{1,chi}^{-2}) is 1 + O(l^{-2}).
- Check: l^2 log L/(L T l^2) = log L/(LT); L^2 log L/(L T l^2) =
  lambda^2 log L/(LT). Both are below the O(1/log q) of the statement,
  which is unchanged. The enumerated list (a)-(h) is not renumbered.

### 9. (R2), Section 6 (l. 1699-1712). Scope (c), (d), (g)
- l. 1700: "absorbed by the stretched-exponential Gevrey envelope" ->
  "absorbed by the r^{-2} branch of the envelope". The source's E_2
  treatment uses psi <= c r^{-2}; so does B.6 (old l. 2747-2748).
  Ledger: withdrawn; the correct statement was already printed in B.6 (a).
- l. 1705: `|E_2| \ll L^3 \bar B_I^2 \Psi_0 \log T` -> `L^3 l^2 \Psi_0 \log T`
  (entry 13).
- l. 1706-1707: sup over |tau| <= 2T -> 4T; "(l >= 60, Lemma F(iv))" ->
  "(l >= 63, Appendix B.6)"; `\Psi_0 \asymp \log L` -> `\ll` (entry 14).
- l. 1711: relative error `\asymp` -> `\ll`.

### 10. The majorant sentence (l. 1715-1717). Scope (c)
- Old: "The majorant B-bar(tau)^2 << l^2 is proved in Appendix B
  (Lemma F), fully uniform in tau and with no input from Lemma 4.4."
- New: "The majorant B-bar(tau) << l + log(2+|tau|/T), tau in R, is
  Lemma F(iv) of Appendix B, proved with no input from Lemma 4.4; its
  prime part, Lemma F(iii), is uniform in tau."
- Evidence: Lemma F(iv) (l. 2441-2449) proves exactly this, and
  B-bar^2 <= l^2/4 only on |tau| <= 2T; l. 1701-1702 already says the
  bound << l^2 does not hold on all of R.
- Ledger: "fully uniform in tau" withdrawn for the full majorant; the
  true uniformity statement (prime part) is retained (d); "B-bar^2 << l^2"
  on windows is duplicated at l. 1697-1699 (a). The footnote is kept.

### 11. Prop. 7.1, statement and proof outline (l. 1796-1811, 1821). Scope (d), (g). STATEMENT + DISPLAYS
- `|E_2| \ll L^3 \bar B_I^2 \Psi_0 \log T` -> `L^3 l^2 \Psi_0 \log T`
  (statement display and outline).
- "(Lemma F(iv), l >= 60)" -> "(Appendix B.6, l >= 63)".
- `\Psi_0 := \int_0^\infty\psi \asymp \log L` -> `\ll \log L`.
- Ratio display: `\frac{E_1 + E_2}{L^2 \bar M} \asymp` ->
  `\frac{|E_1| + |E_2|}{L^2 \bar M} \ll`.

### 12. Why every end-effect \asymp becomes \ll (l. 1612, 1711, 1806-1808, 2766, 3793; also 2690, 2731-2735)
- Only upper bounds are proved. E_1 is signed, so a two-sided
  statement for E_1 + E_2 is not even well posed without a lower bound.
- Model computation (nu = 1, the article's window, L = 16..128, T = 30
  and 60, float64; `code/esize.py`): E_1 = -(7..15) L^2 log L,
  E_2 = +10 L^2 log L, no log T growth; |E_1|/(L^3 Psi_0) falls from
  0.16 to 0.015, like 1/L. The printed two-sided sizes are false in
  this model by a factor of order L.
- l. 2690: "inflate both end effects by a factor \asymp L/log L" ->
  "inflate both end-effect bounds by a factor \gg L/log L" (the split
  envelope has mass >= 2||phi||_1, against Psi_0 << log L).
- l. 2731-2735: "each carries envelope mass \asymp Psi_0 over I. The
  lattice tail is therefore of size \asymp L^3 l^2 Psi_0" -> "where the
  decay of psi gives no saving: only int_I psi(tau - tau_k) <= 2 Psi_0
  is used there. The bound is therefore of size L^3 B-bar_I^2 Psi_0".
  Ledger: two-sided size withdrawn (unproved; false in the model);
  retained (d): the omitted points lie within h of I and the bound is
  not exponentially small.
- l. 2753: `\mathcal E_1 + \mathcal E_2 \ll` -> `|E_1| + |E_2| \ll`;
  the \asymp to its right compares two explicit quantities and stays.
- l. 3793 (Appendix E): "Appendix B.6's ratio \asymp (log T)(log L)/T"
  -> "the bound \ll (log T)(log L)/T ... for Appendix B.6's ratio".
- \asymp left in place where two-sided is proved: M-bar, avg N, D_0,
  the trace and congruence rates.

### 13. B.6, the E_2 accounting (l. 2711-2751). Scope (g). DISPLAYS
- l. 2713-2714: "absorbed by the stretched-exponential envelope exactly
  as in Lemma 3.3" -> "absorbed by the C_2/(w r^2) branch of psi, as in
  the source's treatment of E_2". Ledger: withdrawn; correct statement
  duplicated at old l. 2747-2748 (a).
- l. 2720-2721: B-bar_I := sup over |tau| <= 4T. The source's proof
  bounds nu on |tau| <= 4T (its (5.4)); the regions Delta <= 2T and
  |tau' - tau_k| <= 2T reach |tau| = 4T. New text: on |tau| <= 4T the
  M(tau) bound of Lemma F(iv) carries log(4 + 2/T) <= log 6 in place of
  log(2 + 2/T) <= log 4, so B-bar_I <= 0.4775 l + 1.34 + log(3/2)/2pi
  <= 0.4775 l + 1.41; for l >= 63, B-bar_I^2 <= l^2/4 and
  B-bar(tau) <= l/2 + log^+(|tau|/4T) for all tau.
  Numbers: log(3/2)/(2 pi) = 0.0645318; 1.34 + that = 1.404532, rounded
  up to 1.41; 1.41/(0.5 - 0.4775) = 62.67, so l >= 63
  (0.4775*63 + 1.41 = 31.4925 <= 31.5). Outside 4T:
  (2+|tau|)/(2+4T) <= |tau|/4T and 1/2pi <= 1. The new constant
  inherits the validity of the printed 1.34 and adds no condition on q.
- The missing integration is added (17 lines of prose and one display):
  the source's proof with l/2 + log^+(|tau|/4T) in place of its (5.4).
  Each step was rechecked: K_d^2 <= a L^2 |K_d| <= L^2 sum psi psi;
  first factor <= Psi_0 l + 2 C_2 int_{2T}^infty (l/2 + log(r/T)) r^{-2} dr
  = Psi_0 l + C_2 (l/2 + 1 + log 2)/T; sigma <= psi(Delta) +
  (L/2pi) min(Psi_0, C_2/Delta) (psi is a minimum of nonincreasing
  functions) and sigma <= d C_2 Delta^{-2}; the range Delta <= 2T gives
  l (Psi_0 + (L/2pi) C_2 (1 + log^+(2T Psi_0/C_2))), the range
  Delta > 2T gives d C_2 (l/2 + 1 + log 2)/T <= (L/2pi) C_2 (l/2 + 2).
  Psi_0 >= 2 is the mass of the constant branch (printed at
  l. 2669-2671); Psi_0 << L from the printed upper bound.
- E_2 is now stated with l^2, not B-bar_I^2: outside |tau| <= 4T the
  majorant is bounded in terms of l, and B-bar_I >> l (true) is not
  proved in the text. With B-bar_I^2 <= l^2/4 the collected display
  and the ratio are unchanged in size. E_1 keeps B-bar_I^2 (it lives
  on I x I).
- l. 2745-2748: "The two unbounded-range envelope integrals ...
  converge with size << C_2 l/T" -> "The two unbounded ranges ... are
  r > 2T and Delta > 2T above". Reason: C_2 l/T is the size per lattice
  point; the k-summed Delta > 2T piece is << C_2 L l. Both sizes are
  now in the text. Ledger: retained and corrected (d).
- l. 2749-2751: `\Psi_0 \asymp \log L` -> `\ll`; `\log\Psi_0 \asymp
  \log\log\log q` -> `\log\Psi_0 \le \log\log L + O(1)`.
- "l >= 60" and admissibility: the condition is not one of A1-A8 and
  enters no table; at every q_0 of Table 2, l > 180. Lemma F(iv)
  itself (l. 2445-2449, the range |tau| <= 2T, l >= 60) is unchanged
  and remains true. Sites changed from 60 to 63: l. 1707, 1798, 2721.

### 14. Psi_0 \asymp log L -> \ll (l. 1707, 1800, 2749)
- Printed proof: Psi_0 <= 4 + 2 log(C_2 L/4w) only. The lower bound is
  true (psi = 2/r on [2/||phi||_1, C_2/2], since the Gevrey branch
  exceeds 2/r there) but is not printed and is not used.
- Ledger: lower bound withdrawn as unproved in print; not needed.

### 15. Prop. 7.3(b), statement and proof (l. 1900-1903, 1939-1943). Scope (l). STATEMENT
- Statement: "of modulus at most 0.02981 tau^{-2} for |tau| >= 1" ->
  "and is O(tau^{-2}) for |tau| >= 1 with an absolute implied constant".
- Proof: the bound is derived from the Stirling asymptote
  -tau^{-2}/(48 pi) (both parities) and continuity; 0.02981 and its
  location are labelled numerical, with "this value is not used"; the
  sentence "the explicit form <= tau^{-2} that B.3, Step 6 uses
  follows" is replaced by "B.3, Step 6 proves the explicit bound it
  needs".
- Evidence: asymptote checked analytically (2a^2 - 2a + 1/3 = -1/24 at
  a = 1/4, 3/4) and numerically (tau^2 f * 48 pi = -1.0000011 at
  tau = 400, both parities). Recomputed supremum 0.0298048 at tau = 1,
  kappa = 0 (grid on [1, 400]), so 0.02981 is a rounding up. 0.02981
  occurs nowhere else in the file.
- Ledger: "supremum attained at tau = 1" retained as a numerical
  statement (d); "<= tau^{-2} follows" withdrawn: it rested on the
  computed value, and it does not give the Step 6 use (next entry).

### 16. B.3, Step 6 (l. 2556-2560). Scope (l). New mathematics, 8 lines
- Old: "From the explicit Stirling remainder of Proposition 7.3(b) ...
  |mu_kappa - (1/2pi) log(q|tau|/2pi)| <= tau^{-2} for |tau| >= 1."
- New: Binet's second formula psi(z) = log z - 1/(2z) -
  2 int_0^infty u du/((u^2+z^2)(e^{2 pi u}-1)) at z = a + i tau/2,
  a = 1/4 + kappa/2, with |u^2+z^2| >= |Im z^2| = a|tau| and
  int_0^infty u/(e^{2 pi u}-1) du = 1/24, gives
  |Re psi(z) - log(|tau|/2)| <= 2a^2/tau^2 + 1/|tau| + 1/(12a|tau|)
  <= 2.24, hence |mu_kappa - (1/2pi) log(q|tau|/2pi)| <= 0.36.
- Why: the displayed bound M(tau) <= (1/2pi)(log(q(2+|tau|)/2pi) + 5)
  of Lemma F(iv) needs a remainder <= (5 + log 3)/(2 pi) = 0.9706 at
  |tau| = 1; "<= tau^{-2}" gives 1 there, and it was itself only a
  consequence of a computed value. The new bound is proved and
  suffices (0.36 <= 5/2pi = 0.7958).
- Checks: the three terms are Re log z - log|tau/2| =
  (1/2) log(1 + 4a^2/tau^2), |Re 1/(2z)| <= 1/|tau|, and the integral.
  At |tau| = 1: 1.4583 (a = 1/4), 2.2361 (a = 3/4), rounded up to 2.24;
  2.2361/(2 pi) = 0.35589, rounded up to 0.36. Binet's formula agrees
  with digamma to 4e-32 at z = 1/4 + i/2; the integral is 1/24 to 15
  digits; on a grid of [1, 2000] the true left side is at most 0.13 of
  the bound.
- Lemma F's statement is unchanged. The Lean hypothesis `hstirling`
  carries the "+5" form of the M(tau) bound, which is what Step 6
  still proves, so the A.5 description stands. The preamble's
  "Stirling for Gamma'/Gamma" (l. 2455) and Table 3's "Stirling" were
  left; Binet's formula is the form of it now used.
- Ledger: "<= tau^{-2}" withdrawn (see 15); the O(tau^{-2}) rate is at
  Prop. 7.3(b) (a).
- Alternative, if new mathematics is unwanted in this batch: keep
  Step 6 and cite the numerical 0.02981; Lemma F(iv)'s explicit
  constants then rest on a computed value and should say so.

### 17. D.4 (l. 3359-3363). Scope (f)
- Old: "transfers with that one substitution and no other: ..., the
  psi-envelope of Appendix B.6, and condition A7."
- New: "transfers with that one substitution: ..., the Gevrey branch of
  the psi-envelope of Appendix B.6, and condition A7. The C_2-branch of
  that envelope moves by D.1(v)."
- Ledger: scope words "and no other" withdrawn (false: C_2 moves from
  31.3 to 32.6 by D.1(v)).

### 18. D.5 Remark, the rate constant (l. 3464-3467). Scope (m)
- Deleted: "At finite L, optimising the plateau at fixed ramp gains
  only O(1/L^2), and the O(1/L) convergence rate constant 0.704570 is
  not improvable by any profile change."
- Reason: not proved in the text. The 1/L coefficient is
  lambda cot^2(theta) int_0^1 (1 - rho_B^2)^2 (integral = 0.514468467),
  which depends on the ramp; the claim holds for L-independent plateau
  changes at fixed ramp only, and the argument for that is not printed.
- Ledger: both assertions withdrawn. The constants 0.704570, 0.847935
  and 0.6429136 stay at l. 3410-3411 as computed values; recomputed:
  0.7045698, 0.8479355, 0.6429136, and by direct finite-L evaluation
  0.70461, 0.84798, 0.64296 at L = 25600. Neither claim is used by
  Theorem 1.1 or Theorem 1.1-MT.

### 19. D.6, head and Table 3 row for Prop. 7.1 / B.6 (l. 3475-3477, 3507-3513). Scope (f). TABLE
- Head. Old: "The following are profile-free and are used by the
  variant exactly as written, with no re-derivation and no change of
  constant." New: "The following are used by the variant as written,
  with no re-derivation. Within them the window constants C_rho (D.4),
  C_2 (D.1(v)) and a, b (D.7) take their values for phi_MT."
  Ledger: "no change of constant" withdrawn; "profile-free" survives
  as the table's column heading (a).
- Row. `L^3 \bar B_I^2 \Psi_0 (1+\log T)` -> `L^3 l^2 \Psi_0 (1+\log T)`;
  "through A.3, i.e. through D.4" -> "through D.1(iv)-(v) and D.4";
  "a, b, which cancel" -> "a <= 1 and the factor b of M-bar";
  "Psi_0 = 4 + 2 log(C_2 L/4w) ... and is unchanged" ->
  "Psi_0 <= 4 + 2 log(C_2 L/4w) ...; with C_2 <= 32.6 the bound rises
  by 2 log(32.6/31.3) < 0.09, and C_2 enters no admissibility condition".
- Evidence: 2 log(32.6/31.3) = 0.0813884 (rounded up to 0.09). A1-A8
  contain neither C_2 nor Psi_0. The equality held for the source's
  three-branch envelope, not for the article's (B.6 prints <=).
- Ledger: "= ... unchanged" and "which cancel" withdrawn.

### 20. D.7, the bound 1/a <= 2 (l. 3546-3548). Scope (j)
- Added: "For L >= 6 and lambda <= 1 this holds: c >= cos(1/sqrt 2) on
  the support and rho = 1 on |u| <= L/2 - 1, so
  a >= (1 - 2/L) cos(1/sqrt 2) >= 0.5068." The sentence on 1/a <= 1.31
  now begins "Numerically".
- Evidence: (2/3) cos(1/sqrt 2) = 0.506829731 (truncated to 0.5068, a
  lower bound). Recomputed a = 0.76362745 at L = 6, lambda = 1
  (1/a = 1.30954) and a = 1/2 at L = 2.37447.

### 21. D.7, the use of b (l. 3563-3566). Scope (f)
- Old: "As the paragraph before Lemma 4.4 states, every use of b is as
  a factor common to the diagonal main term and to the congruence
  terms, so it cancels in the ratio. Nothing consumes its value."
- New: "It enters the upper bounds of Lemma 4.4, Proposition 7.2 and
  Appendix B.7 as the factor b <= 1, and the main term through
  int v^2 in D.5."
- Ledger: withdrawn. The limit of b is int v^2, the first term of the
  numerator of m_lambda(v) in D.5, so m*(lambda) consumes it.

### 22. D.7, Condition A8 (l. 3583, 3596). Scope (f)
- Old: "Its left-hand side is window-free and unchanged"; "moves the
  budget H by less than 0.02 for q >= 10^4".
- New: "Its left-hand side changes only in the congruence term, where
  a >= 0.7636 (L >= 6) replaces a = 1 - 2/L"; "... and the congruence
  term by a factor at most 1.72 for q >= 10^4".
- Evidence: A8 (l. 3658-3659) carries a = 1 - 2/L, a flat-top bound.
  a_MT >= 0.763627 at L >= 6, lambda <= 1 (value at L = 6, lambda = 1;
  in s = u/L the factor rho is nondecreasing in L and cos(sqrt2 lambda s)
  nonincreasing in lambda); 1/0.7636^2 = 1.71502, rounded up to 1.72.
  A8 roots recomputed with a = 0.7636 and H*: 10^7.83, 10^5.31,
  10^4.39 (flat: 7.84, 5.32, 4.40). No threshold of Table 2 moves;
  the A7 roots for the variant reproduce as printed (362.17, 169.88,
  77.35).

### 23. Appendix E, the q_0 sentence (l. 3747-3750). Scope (e)
- Old: "At q_0 itself the effective proportion is therefore far below
  2/3: ... what q_0 provides is that the statement is non-vacuous."
- New: "At q_0 itself H(lambda(q)) is therefore far below 2/3: ... q_0
  marks the point from which conditions A1-A8 hold under the constants
  as they stand; it certifies no positive lower bound there."
- Reason: the appendix states that the thresholds are nominal and that
  A8 omits the O(1/L) taper terms, the (R2) constant and the tail
  (l. 3601-3613, 3660-3663); "effective" and "non-vacuous" contradict it.
- Ledger: both words withdrawn.

## Statements and displays touched
Prop. 5.1 (items (e), (f)); Prop. 7.1 (E_2 bound, the l-threshold,
Psi_0, the ratio display); Prop. 7.3 (item (b)); displays: I_b
(Section 1), E_2 and the collected and ratio displays of B.6, one new
display in B.6; Tables 2 and 3. Unchanged: Theorem 1.1, Corollary 1.2,
Lemmas 3.2 and 4.4, Lemma F, Theorem 1.1-MT, abstract, Introduction,
Section 2, Sections 9-10, version stamps, labels, numbering.

`scripts/math_freeze_check.py` (old against new) reports 11 changed
blocks and 12 new ones (115 against 116 frozen blocks): exactly the
items above. `scripts/prose_lint.py` output is identical for both files.

## Not done, and why
- Prop. 5.1 is not restated for a range of lambda (queued for the next
  edition, by instruction).
- l. 1752-1753, "Lemma F supplies the majorant B-bar^2 << l^2 of (R2)":
  left; it does not assert uniformity in tau and is true on windows.
- l. 1356-1360, the remark "That b cancels is not [a property of the
  flat profile]": left; vague, not consumed. Entry 21 no longer cites
  the neighbouring paragraph.
- l. 1647, "O((log q)^{-K}), uniformly": left (O-form; the uniformity
  meant is in lambda).
- l. 3246-3248 describes the B.6 envelope with three branches and L in
  place of ||phi||_1: left; a valid coarser envelope.
- D.7, "a is increasing in L" and the shift formula
  Delta l = 16 log kappa/(lambda eps_0): left. The first is true (one
  line, see entry 22); the second is approximate, the printed roots
  are correct.
- The footnote at l. 3412-3418 names repository files, against the
  audit-log rule of the skill: pre-existing, outside this batch.
- Layout: the build has one new warning, an overfull vbox of 1.97pt at
  the page carrying l. 2165 (pagination shift). The presentation pass
  was not re-run.
- `scripts/check_consistency.py` resolves paths from its own location,
  so it was not run against the edited copy (building a mirror tree
  was not permitted). It passes on the repository as it stands; the
  four mirrored statements are outside every hunk.

## review-package.tex: passages to change in step
The mirrored environments thmE (l. 118-127), corbridge (l. 144-166),
lemRT (l. 316-328) and lemOD (l. 414-430) quote statements this batch
does not touch; checker rule 1e is unaffected. Quotations of changed
text:
- l. 83-86: the I_b display, with `I_b = 7.0299\cdot 10^{-3}` (entry 1).
- l. 676-678: "absorbed by the stretched-exponential Gevrey envelope
  exactly as in the paper's own E_2 treatment" (entries 9, 13).
- l. 681-684: E_1, E_2 bounds with B-bar_I^2, B-bar_I := sup over
  |tau| <= 2T, `\Psi_0 \asymp \log L` (entries 11, 13, 14). It also
  prints B-bar_I^2 <= 0.229 l^2, which is Lemma F(iv)'s bound on
  |tau| <= 2T for l >= 2700; on |tau| <= 4T the same constant needs
  l >= 1.41/(sqrt(0.229) - 0.4775) = 1356.5, so 2700 still suffices.
- l. 687: "the relative error is \asymp" (entry 12).
- l. 718-719: "give B-bar(tau)^2 << l^2 ... fully uniform in tau"
  (entry 10).
- l. 745-750: the same E_1, E_2 bounds, and "the two unbounded-range
  integrals converge with size << c_rho l/T" (entry 13).
- l. 1216-1218: the same bounds and ratio, offered to reviewers.
- l. 1593: 0.229 l^2 "matching Lemma F(iv) as proved" (true on
  |tau| <= 2T; see above).
No quotation of 0.02981, of "l >= 60", of 6.56e8, of the rate constant
0.704570, of "non-vacuous" or of the Appendix D wording was found.

## Build
`tectonic` on the edited copy in `build/`: exit 0, 49 pages (as the
deposited file), no errors, no undefined or multiply defined
references, no overfull hbox; warnings as in the baseline build plus
the one overfull vbox noted above.
