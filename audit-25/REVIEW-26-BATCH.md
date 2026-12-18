# Second reading of correction batch 2.6 (36 hunks)

Sat 21 November 2026, 16:58 CET. Reader: a session that wrote neither the
manuscript, nor the cold read, nor the corrections. Object:
`batch-26.diff` (29 hunks in `family-theorem.tex`, 7 in
`review-package.tex`), read against `base/`, `work/`, the notes
`BATCH-26-NOTES.md`, the coordinator's `extra-claude.diff`, and the
referee report `audit-25/COLD-READ-26.md`. Line numbers are those of the
files in `work/` unless marked. Nothing in `work/`, `base/` or the
repository was edited.

Read for this review: the whole diff; the notes in full; of the
manuscript, Section 1, Remark 1.3, Lemmas 3.1-3.4 with Corollary 3.5 and
Remark 3.6, Lemmas 4.1, 4.3, 4.4 with Scope, the opening of Section 5
and Proposition 5.1 with its proof, (R1)-(R6), the provenance paragraph,
Lemma F(iv) with B.3 Step 6, B.4, B.6, B.7, D.1, D.4-D.7 with the
Montgomery-Taylor theorem and Table 3, Appendix E in full; of the
source preprint (`claude-2026-more-than-two-thirds.pdf`, pdftotext
-layout, identical to the corrector's extraction), Sections 2, 3, 4, 5
and 6 in full, Sections 7.1 and 7.3, and pages 8, 12 and 18 as page
images; AF26 version 1, Section 2 and the proof of Theorem B, version 2
for (2.1)-(2.2) and (2.10); `FamilyTheorem.lean` (statement and
definitions); the audit records named under mandate 5; the style
contract.

Scripts and outputs are in `review-scripts/`: `recompute_roots.py`
(roots of l >= 63 and of L >= 4, 6, 8; the E1 display against the direct
margin; failure points; M3 and M6), `fit_m11.py` (M11), `mirrors.py`
(mandate 9). They read no third-party file. Run with `/usr/bin/python3`
(mpmath 1.3.0, numpy 2.0.2). The repository checker, lint and freeze
scripts were run on the working copies from a shadow tree in the
scratchpad (symlinks; the repository itself was not touched).

## Overall verdict

**ACCEPT WITH FIXES.** No hunk damages Theorem 1.1, no number of the
batch is wrong, and Table 2 is byte-identical. The new error of this
round is in the I3 hunk: the sentence "The proofs of its Sections 2-5
use it at two places" is false as a count (a third use, a >= 1/2 in the
source's Proposition 4.2, is the one that binds exactly at L = 4), and
it contradicts the manuscript's own Lemma 3.4, Step 1. Its conclusion
(A3 = L >= 4 suffices) is right. Five further fixes are local: the
scope of "when C >= A" in Remark 1.3, two unsupported phrases in the
provenance paragraph, a row of Table 3 that now contradicts the table's
own heading, one corner of "every c <= pi", and a dangling "that
derivation" in the package. The notes need three ledger and freeze
corrections because the coordinator's ten extra hunks were added after
they were written.

## Hunk table

| # | location (work) | finding | verdict | reason |
|---|---|---|---|---|
| 1 | article l. 119, Introduction | M10 | OK | Lemma 4.4 bounds the classes in the averaged second moment; O(1) after division by a^2 L^2 |
| 2 | l. 222, 227-228, Section 1 | E1a, I2a | OK | B.4 proves X < q/2 at T = (log q)^{2+eps0} only; the exceptions named are of the three kinds (mandate 4) |
| 3 | l. 254-256, Section 1 | G2a | OK | AF26 (2.1)-(2.2), both versions: "for F in C_c^2 even", for zeta; source Prop. 2.1 has no evenness hypothesis and its Section 7.3(i) gives the chi form with the printed P_{X,chi} |
| 4 | l. 372, 378-379, Section 1 | G3a, G4a | OK | Appendix E calls the range an observation; the lemma states L where its proof gives L^{-1} |
| 5 | l. 410, Section 1 | I7 | OK | Lemma 4.1 Step 4 and Prop. 5.1(a) state l/T; "two powers below the trace error" is now consistent |
| 6 | l. 541-552, Remark 1.3 | G3b, M5, G3c, M4 | FIX | "the corollary admits a common-window variant when C >= A" is established for the W-weighted form only; the unweighted form needs C > A (the text itself then asks C >= A + 1) |
| 7 | l. 757-758, Lemma 3.2 Step 2 | M7 | OK | the pull-back decomposition is in the proof of the source's Prop. 4.1, verbatim |
| 8 | l. 894, statement of Lemma 3.4 | extra (iii) | OK | N_chi(t, t+1) is the notation of Section 1 for (t, t+1]; a statement edit without a notes entry (see Notes) |
| 9 | l. 1038-1040, Lemma 3.4 adaptations | G1, extra (iii) | OK | the local bound follows from the counting formula with uniform remainder, one- or two-sided; theorem numbers remain unverified |
| 10 | l. 1130-1132, Remark 3.6 | M2 | OK | renaming only |
| 11 | l. 1142-1144, Remark 3.6 | M2 | OK | renaming only (one display) |
| 12 | l. 1152, Remark 3.6 | M2 | OK | renaming only |
| 13 | l. 1200, Lemma 4.1 Step 1 | G2b | OK | Section 7.3(i) is what "applies to L(s, chi)"; residual: see missed sites |
| 14 | l. 1428-1434, proof of Lemma 4.3 | I3 | REJECT as printed | "use it at two places" is false; replacement text below (mandate 2) |
| 15 | l. 1598, Section 5 opening | I9 | OK | for lambda in [1/2, 1) the exponent is at most -eps0/16 and L <= l; constant depends on K, eps0 only |
| 16 | l. 1769-1770, proof of Prop. 5.1(h) | M8 | OK | source (2.14) reads 1 - 2w/L <= b <= a <= 1 (page image) |
| 17 | l. 1803, (R1) | I2b | OK | O_1/M, O_2/M << X/(qTl); true at fixed lambda and at lambda(q) |
| 18 | l. 2169-2183, Section 8 | I8 | FIX | "on Versions 2.4.2 to 2.4.5" and "recomputed every printed constant" are not what the records say (mandate 5) |
| 19 | l. 2340-2343, Section 10 | E3, extra (ii) | OK | (3/4)^2 = 0.5625 <= 0.57, (3/8)^2 = 0.140625 <= 0.141; 9/64 = 0.140625 |
| 20 | l. 2444-2445, A.3 | M11 | OK | 53 local maxima, 2.8875 - 1.5288 sqrt(beta), R^2 = 0.99987 (recomputed) |
| 21 | l. 2461-2467, A.5 | I5 | OK | agrees with `family_averaged_two_thirds` (mandate 6) |
| 22 | l. 3146-3147, B.7 | I2c, extra (i) | OK | the reason is the preceding X/(qT) <= q^{lambda-1}; ledger entry now stale (see Notes) |
| 23 | l. 3441, D.1(v) | I6 | OK | B.6's envelope has four branches; C_2 is the constant of the branch C_2/(w r^2) |
| 24 | l. 3646-3648, Montgomery-Taylor theorem | I4 | OK | true against D.1(v), D.4, D.5, D.7 and consistent with D.6 and the Status clause (mandate 10) |
| 25 | l. 3726-3729, Table 3 | M13 | FIX | the row now says "not used by ... the variant" inside a table headed "Objects inherited verbatim by the Montgomery-Taylor variant" and introduced by "The following are used by the variant as written" |
| 26 | l. 3893-3894, Table 1 row A7 | G4b | OK | A7 as printed is theta_0 <= 1 with the absolute constant of Lemma 3.4 set to 1 |
| 27 | l. 3915-3917, Appendix E | extra (iv) | OK | roots 23.8112, 22.9876, 21.3891; printed values follow the round-up convention |
| 28 | l. 4019, Appendix E | E1b | OK | take A in (2 + eps0, C] and eps < eps0; true asymptotically |
| 29 | l. 4059-4071, Appendix E | E1c | OK, one optional FIX | display rederived; "for every c <= pi once T > 2 pi" needs lambda > 0 when c < 1 |
| 30 | package l. 75, 80-83 | E1a, I2a | OK | same words as the article; "only" removed with a ledger entry; "endgame" kept (style note) |
| 31 | package l. 99 | extra (v) | OK | with hat phi(xi) = int phi e^{-iu xi}, f_k = phi e^{i tau_k u} gives hat f_k(xi) = hat phi(xi - tau_k) |
| 32 | package l. 191-195 | G3, extra (v) | OK | describes Appendix E and Remark 1.3 as they now read; dating clause: see missed sites |
| 33 | package l. 229 | extra (v) | OK | the "<=" for every K was false as an inequality; Prop. 5.1(e) prints <<_{K,eps0} |
| 34 | package l. 664 | I2b | OK | same words as the article's (R1) |
| 35 | package l. 943, 948 | extra (v) | OK | Prop. 5.1(e), (f) print << ; B.6 proves no lower bound for the ratio |
| 36 | package l. 1320-1325 | G3, extra (v) | FIX (minor) | "that derivation" lost its referent when "derives" became "states ... conditional on it" |

## Replacement texts

### Hunk 14 (I3), article l. 1428-1434

Printed:

> The upper bound $w \le L/8$ is not in the list of its \S7.1. The
> proofs of its \S\S2--5 use it at two places: for $C_2L/(4w) \ge 1$ in
> the computation of its (2.18), where $C_2 \ge 4$ is the constant of
> its (2.13) (Appendix~B.6), and for the remainder of
> $(L-2w)^3 = L^3 - 6wL^2 + O(w^2L)$ in the proof of its
> Proposition~5.6. At $w = 1$ both hold for $L \ge 4$, so condition A3
> suffices.

Replacement, if A3 stays L >= 4 (recommended; no number moves):

> The upper bound $w \le L/8$ is not in the list of its \S7.1. The
> proofs of its \S\S2--5 name it at two places: for $C_2L/(4w) \ge 1$ in
> the computation of its (2.18), where $C_2 \ge 4$ is the constant of
> its (2.13) (Appendix~B.6), and for the remainder of
> $(L-2w)^3 = L^3 - 6wL^2 + O(w^2L)$ in the proof of its
> Proposition~5.6. Its Proposition~4.2 uses in addition $a \ge 1/2$,
> which is Lemma~\ref{lem:tail}, Step~1 here. At $w = 1$ all three hold
> for $L \ge 4$, so condition A3 suffices.

Alternative, if A3 is raised to L >= 8: delete the three sentences (the
preceding sentence on (2.11) then matches A3) and change the sites
listed under mandate 2.

### Hunk 6 (G3b), article l. 541-543

Printed: "Granted that extension, the corollary admits a common-window
variant when $C \ge A$: fix one"

Replacement:

> Granted the extension of Appendix~\ref{app:adm}, the $W$-weighted form
> of the corollary admits a common-window variant when $C \ge A$: fix
> one

The rest of the remark stands as printed, including "In the unweighted
form the same holds above the $\sqrt Q$ split with the upper exponent
$A + 1$ in place of $A$, since $(\log Q)^A \le (2\log q)^A$ there, so
that the extension is used with $C \ge A + 1$."

### Hunk 18 (I8), article l. 2169-2171

Printed: "The audit of 4--5 September 2026, on Versions 2.4.2 to 2.4.5,
read every statement against its proof, recomputed every printed
constant, and checked"

Replacement:

> The audit of 4--5 September 2026, on Versions 2.4.2 to 2.4.4, read
> every statement against its proof, recomputed every printed constant
> that the text determines, and checked

### Hunk 25 (M13), article l. 3726-3729 and l. 3736

Delete the row

> Appendix~\ref{app:hls}, $C_{\mathrm{HLS}} = 16$ & used by
> Section~\ref{sec:stripthm} only, not by Theorem~1.1 or the variant; its
> window is the Gallagher boxcar, unrelated to $\varphi$ \\

and insert, as the first sentence of the paragraph after the table
(before "What is \emph{redone} is exactly:"):

> Appendix~\ref{app:hls}, which only Section~\ref{sec:stripthm} uses,
> does not involve $\varphi$: its window is the Gallagher boxcar.

Ledger for the deletion: $C_{\mathrm{HLS}} = 16$ is the title and the
theorem of Appendix C, class (a); the independence of $\varphi$ is
relocated to the new sentence, class (d).

### Hunk 29 (E1c), article l. 4068, optional

Printed: "it holds for every $c \le \pi$ once $T > 2\pi$"

Replacement:

> it holds for every $c \le \pi$ once $T > 2\pi$ and $\lambda > 0$

(For c < 1 the left side lambda log c is negative only when lambda > 0;
at eps0 = 2 condition A2 fails up to q = 10^{3.75} while T > 2 pi from
q = 5 on.)

### Hunk 36 (package l. 1325)

Printed: "The reviewer is asked to attack that derivation --- in"

Replacement:

> The reviewer is asked to attack that step --- in

### Notes and ledger (no text of the manuscript)

1. Notes, entry I2b: "'X/q -> 0 at lambda < 1' is retained in B.7
   (I2c), class (d)" is no longer true: extra (i) removed the clause
   from B.7. The fact is in B.4, first sentence ("For fixed lambda < 1,
   X/(q/2) = ... -> 0"). Correct class: (a), B.4. The same for entry
   I2c.
2. Notes, "Mechanical state": after the coordinator's hunks the freeze
   script reports five changed blocks in the article, not four (the
   fifth is the statement of Lemma 3.4, extra (iii)), one new, and one
   changed block in the package (its Table 1, extra (v)), not none.
3. The coordinator's ten hunks have no ledger. Entries needed:
   "theta_0 <= (log q)^{-K} for every K" withdrawn (false as an
   inequality); "ratio asymp" withdrawn (no lower bound is proved);
   "run-in robustness paragraph before the corollary" class (c);
   B.7's "since X/q -> 0" class (a), B.4; "N_chi(t+1) - N_chi(t)"
   notation only.
4. Two statements outside the mirrored four are edited (Lemma 3.4,
   extra (iii); the Montgomery-Taylor theorem, I4). The style contract
   asks that statement edits be recorded in
   `repositioning/SANCTIONED-EDITS.md`; so should the outcome of I3
   (the entry of 7 September, "raise A3 to L >= 8", executed or
   withdrawn with the reason).

## Mandates

### 1. E1

Derivation. Let T = (log q)^{2+eps0}, lambda = 1 - C loglog q/log q,
l = log(qT/2pi), and replace T by cT, so X_c = exp(lambda(l + log c)).
X_c < q/2 iff lambda(l + log c) < log q - log 2 iff
lambda log c < (1 - lambda) log q - log 2 - lambda log(T/2pi)
= C loglog q - log 2 - log(T/2pi) + (1 - lambda) log(T/2pi)
= (C - 2 - eps0) loglog q + log pi + (C loglog q/log q) log(T/2pi),
using log(T/2pi) = (2 + eps0) loglog q - log 2pi. This is the printed
display; at c = 1 it is the display of B.4. Numerically the display and
the directly computed log(q/2X_c) agree to 4.8e-28 on 441 points.

"For C > 2 + eps0 this holds for all large q at every fixed c": true;
the first term tends to infinity and the left side is at most
max(log c, 0). For C close to 2 + eps0 "large" is very large: at
eps0 = 0.5, C = 2.6, c = 10 the inequality fails from q = 10^201.7 to
beyond 10^3000 and holds again only when 0.1 loglog q > log(10/pi),
that is beyond q = 10^46000. The printed sentence does not say
otherwise ("The thresholds are not recomputed here").

"At C = 2 + eps0 ... it holds for every c <= pi once T > 2 pi": true for
1 <= c <= pi (lambda log c <= log pi < right side, the last term being
positive once T > 2 pi); for c < 1 it needs lambda > 0 (optional fix
above). "fails for all large q when c > pi": true, the right side tends
to log pi and the left to log c. Recomputed failure points at
C = 2 + eps0: c = 10 from 10^58.49, 10^104.29, 10^245.42; c = 100 from
10^11.00, 10^21.07, 10^53.04 (eps0 = 0.5, 1, 2), no return up to
10^3000; c = 4 from 10^562.6, 10^934.5, 10^2025.5.

"covered when C > 2 + eps0" against the rest of Appendix E: consistent.
The paragraph covers (log q)^{2+eps} <= T <= (log q)^A under C >= A;
c_1 (log q)^{2+eps0} <= T <= c_2 (log q)^{2+eps0} lies in such a range
for large q exactly when one can take eps < eps0 and
2 + eps0 < A <= C. Gate (b) ("controlled at the lower endpoint, which is
where the constants of a asymp-class are absorbed") concerns c_1 only;
gate (c) is where c_2 > 1 costs C > 2 + eps0. The closing sentences add
that at C = 2 + eps0 condition A5 survives a factor c <= pi; they do not
claim that this class is covered, and nothing else in the appendix
does. The sentence lists A7, A8 and A5; A4 and A6 also contain T, and
the sentence does not claim to be complete.

### 2. I3: NOT CONFIRMED as printed; the conclusion is confirmed

Read in full: the source's Sections 2-5 (and 6, 7.1); page images of
pages 8, 12, 18. Every place where the upper bound of (2.11), or a
consequence of it, is used:

| place (source) | text | what is needed | at w = 1 |
|---|---|---|---|
| (2.12)-(2.14), definition of the taper | "phi = 1 on [-L/2 + w, L/2 - w]", "1 - 2w/L <= b <= a <= 1" | L >= 2w (silent) | L >= 2 |
| before (2.18) | "note c_rho L/4w >= 1 by (2.11)" | L >= 4w/c_rho, c_rho >= 4 (named) | L >= 1 |
| Prop. 4.2, statement and last line of proof | "||E^||_1 <= theta_0/(aL) <= 2 theta_0/L", "and a >= 1/2" | a >= 1 - 2w/L >= 1/2, i.e. L >= 4w (silent; it follows from nothing but (2.14) and (2.11)) | L >= 4, with equality |
| Prop. 4.2, proof | "(as D >= 1, L >= 2)" | L >= 2 (silent) | L >= 2 |
| Prop. 5.6, last line of proof | "(L - 2w)^3 = L^3 - 6wL^2 + O(w^2 L) with 1 <= w <= L/8" | 2w <= L for the O-term (named) | L >= 2 |
| Prop. 5.6, last display | (5.2) at x = X e^{-2w} | nothing: for L - 2w < log 2 the sum is empty and the claim is trivial | - |
| Theorem 5.8 | hypothesis line "1 <= w <= L/8" | statement, not a use; its proof uses 1 - 2w/L <= b <= 1 and l^{-2} <= w/L | - |

Every other occurrence of w in Sections 2-5 is w >= 1, 1 - 2w/L <= a, b
<= 1 or an O(w/L). Uses through (2.18) (Prop. 5.3, Lemma 5.4,
Prop. 5.5, the D-term of Prop. 5.6) need only what (2.18) needs. The
statements the manuscript imports: Remark 5.9 is an exact identity and
the source itself evaluates it "for w = 1 ... at L = 4.4"; (2.13)-(2.17)
need L >= 2w; (2.18) as above; Props. 5.5, 5.7 and Lemma 5.4 use (2.18)
only; Prop. 5.6 as above. Section 7.1's list indeed contains no relation
between w and L.

So: (i) "is not in the list of its Section 7.1": confirmed. (ii) "use it
at two places": false. The proofs name it at two places and use it
silently at least once more, for a >= 1/2 in Proposition 4.2; that use
is the binding one (equality at L = 4w) and the manuscript itself
records it at Lemma 3.4, Step 1 ("and L >= 4, which is what the factor 2
requires ... (condition A3)"), which the new sentence contradicts.
(iii) "At w = 1 both hold for L >= 4, so condition A3 suffices":
confirmed, and it remains true with the third use added.

Which resolution is right on the evidence. Mathematically A3 = L >= 4
is sufficient: no step of the source's Sections 2-5 needs more than
L >= 4w, and the reason given in the queue entry of 7 September
("under which Remark 5.9 and (2.16)-(2.18) are imported") does not
stand, since none of these three needs L >= 8w and the source evaluates
Remark 5.9 at L = 4.4. The three sentences as printed must go; with the
replacement text above A3 can stay and no number moves. Raising A3 to
L >= 8 is the alternative that needs no statement about the source's
proofs; it is safe and costs the following sites (all in the article;
the package has none):

1. l. 931-933, Lemma 3.4 Step 1: "and L >= 4 ... (condition A3)" (the
   factor 2 would follow from A3 with room: a >= 3/4).
2. l. 1071-1072, proof of Corollary 3.5: "D_0 >= (3L/8)^2 >= 9/4 > 1 by
   condition A3" (9 in place of 9/4).
3. l. 1426-1434, proof of Lemma 4.3: the three sentences removed.
4. l. 3866-3868, Table 1 row A3 (condition and its reason).
5. l. 3882, Table 1 row A6: "D_0 >= (3L/8)^2 >= 9/4".
6. l. 3908-3911, the roots sentence: A3 roots 10^{3.49}, 10^{4.06},
   10^{5.44} become 10^{5.26}, 10^{5.78}, 10^{7.05} (recomputed:
   5.2558, 5.7747, 7.0494), and "so A1--A4 hold for q >= 10^{5.5}"
   becomes false at eps0 = 1 and 2.
7. l. 427 and l. 429 (Section 1) and l. 3961 (Appendix E): three
   comparisons stated "for q >= 10^{5.5}"; they stay true but their
   lower end is the old point from which A1-A4 hold.
8. l. 3769-3771, D.7: "Condition A3 is restated as L >= 6" with its
   roots 10^{4.39}, 10^{4.93}, 10^{6.25} would be a weakening of A3 and
   has to be rewritten; the hypotheses "L >= 6" of D.1, D.3, D.7
   (l. 3398, 3487, 3758-3767, 3806, 3830) stay true as weaker
   hypotheses.
9. The footnote of Section 1 (roots "recomputed in audit-25/scripts")
   and the provenance sentence "it recomputed ... the roots of
   conditions A1--A8": the script and the sentence would refer to the
   new A3 root.
10. `repositioning/SANCTIONED-EDITS.md`: the queue entry marked
    executed.

### 3. G3 and Remark 1.3

Referent of "Granted that extension": it exists, the sentence
"Appendix E argues that Theorem 1.1 extends to every T with ... when
C >= A", two sentences earlier. The sentence in between ends on "where
2 + eps is required here", so "that extension" can be misread for a
moment; the replacement above names Appendix E.

W-weighted form, "when C >= A": right. On the support of W, Q <= q <=
2Q, so T <= (log Q)^A <= (log q)^A, and T >= (log Q)^{2+eps} >=
(log q - log 2)^{2+eps} >= (log q)^{2+eps'} for large Q. Appendix E then
needs C >= A (gate (c): log T <= A loglog q <= C loglog q < (1 -
lambda) l).

Unweighted form: above the split sqrt Q < q <= Q, so log Q < 2 log q,
T <= (log Q)^A < (2 log q)^A <= (log q)^{A+1} once log q >= 2^A, and the
lower end is unchanged because log q <= log Q. With the range
[(log q)^{2+eps}, (log q)^{A+1}] Appendix E asks C >= A + 1: right as a
sufficient condition; any C > A would do (take A' in (A, C]). C = A
does not: for q just above sqrt Q, T can be (2 log q)^A (1 - o(1)), a
factor c = 2^A >= 4 > pi above (log q)^A, and the E1 computation at
C = A gives log(q/2X) -> log pi - log c < 0. Hence the first sentence,
"the corollary admits a common-window variant when C >= A", is true for
the W-weighted form only, and the fix above restricts it.

Consistency with Appendix E as corrected under E1: yes, with that fix.
The W-weighted variant has no constant factor at the top of the range;
the unweighted one has the factor 2^A, which is exactly the case
"c > pi needs C > 2 + eps0" of the appendix, transposed to the exponent
A.

### 4. I2a, the sites the cold reader listed

| site | evaluated at lambda(q)? | says so? |
|---|---|---|
| Corollary 3.5, proof (l. 1081-1123) | yes: q^{-eps0/9} needs lambda >= 8/9 | through C: "i.e. log q >= 9C loglog q; at C = 2 + eps0", "lambda >= 1/2 as soon as log q >= 2C loglog q". The first display says only "(recall lambda -> 1)"; the symbol lambda(q) is not written |
| Lemma 3.4, Step 4 (l. 1007-1009) | D_0/T -> 0 | "automatic at the parameter choice of Theorem 1.1" |
| Lemma 4.1, Step 4 (l. 1306-1308) | uniformity | "uniformly in lambda = lambda(q)" |
| Lemma 4.3, proof (l. 1413-1420) | H(lambda_1(q)), 3.0e-3 | "at C = 2 + eps0", "holds as for lambda(q)" |
| Scope of Lemma 4.4 (l. 1485-1509) | yes | "at the parameter choice of Theorem 1.1, lambda = lambda(q)", "at the parameter choice" |
| (R2) (l. 1808-1838) | no: the rate depends on T (log T = (2 + eps0) loglog q) and on l >= 63, not on lambda | not applicable |
| (R6) (l. 1883-1886) | no: it assumes X < q/2 | names "condition A5", which Appendix E formulates at the choices of Section 1; at fixed lambda the same hypothesis holds for large q by B.4, first sentence |

The new clause is therefore true. Optional, three words at l. 1081:
"(recall $\lambda = \lambda(q) \to 1$)".

### 5. I8, sentence by sentence

| sentence | record | supported? |
|---|---|---|
| "The audit of 4--5 September 2026" | `audit-242/README.md`: four phases, 4-5 September | yes |
| "on Versions 2.4.2 to 2.4.5" | Phases 0 and 1 read 2.4.2 (`PHASE0-citations.md`, `PHASE1-statements.md`), Phase 3 read 2.4.3 (`PHASE3-constants.md`), the two blind readers read 2.4.4 (`PHASE2-hostile-read-A1.md`, `-A2.md`); 2.4.5 is the baseline in which their findings were executed (`PHASE2-adjudication.md`, "The 2.4.5 baseline"; WORKLOG 5 September 01:03) and was read by no phase | no: 2.4.4 |
| "read every statement against its proof" | `PHASE1-statements.md`, table A: every statement of 2.4.2, hypotheses used against hypotheses stated | yes, for the statements of 2.4.2 (Propositions 5.1, 7.1-7.3 date from 2.4.6) |
| "recomputed every printed constant" | `PHASE3-constants.md`: 133 constants and numerical claims, 115 MATCH, 6 MISMATCH, 12 NOT RECOMPUTABLE (literature values, Lean and process counts, and one measured gain whose setup the text did not determine) | not literally |
| "checked the external citations at their sources where these could be obtained; the theorem numbers cited from the books of Montgomery--Vaughan and Iwaniec--Kowalski have not been checked" | `PHASE0-citations.md`: items 1-12; item 6 UNVERIFIABLE (the two books), item 5 partial, items 2 and 9 at one remove; `PLAN-HUMAN` keeps the book check open | yes |
| "Two further instances read the zero side and the prime side blind" | README; A1 and A2 on 2.4.4 | yes (they are Phase 2 of the same audit) |
| "The batches of changes from Version 2.4.6 to the bandwidth and the rate of the present version were each read by an instance that had not written them" | 2.4.6: `prose246/REFEREE-R1..R3`; 2.4.7: `audit-247/CHAIN-A..D`, `COLD-READ.md`; 2.4.8: `VERIFY-248.md`; 2.5: `VERIFY-25.md`; 2.5.1: `REVIEW-251.md`, `CHANGES-251.md` ("Verification of the batch"), `REVIEW-251-BATCH2.md`; rate and bandwidth: `REVIEW-J1-BATCH.md`; the batch of 20 November: `REVIEW-HYC-CERT-BATCH.md` | yes at the level of batches. `CHANGES-251.md` also records that corrections written by a second reader were checked by the coordinator and "have not been read by a third reader"; that is still one reader other than the writer |
| "The text of 21 November 2026 was then read end to end by one instance that had not seen it" | `COLD-READ-26.md` header; WORKLOG 21 November 15:44 ("who had not seen the text") | yes |
| "it recomputed the thresholds of Table 2 and the roots of conditions A1--A8 and checked the imports against the source at statement level" | `COLD-READ-26.md`, verdict and table "What was verified" | yes |
| "and the corrections it prompted were made afterwards" | this batch; E2 and I1 at 15:44 | yes; it does not say they were read, which is right until this review is recorded |
| "Remark 3.6 was written after the batch readings; one reader, the same, has checked it against Connes's text" | `CHANGES-251.md`, "Connes remark"; cold read, section on Remark 3.6 | yes |

Two fixes, given above.

### 6. I5 against the Lean statement

`family_averaged_two_thirds (eps0) (h : 0 < eps0) : forall eps > 0,
exists Q0, forall q, NeZero q -> q prime -> Q0 <= q ->
(2/3 - eps) * sum_{chi in nonprincipal q} Ncount q chi T 2T <=
sum_{chi in nonprincipal q} N0simple q chi T 2T`, with
T = `height eps0 q` = (log q)^{2+eps0}; `zerosIn` is T < Im rho <= 2T in
the open strip, `Ncount` counts with multiplicity, `N0simple` counts
the points with Re rho = 1/2 and multiplicity 1; `nonprincipal` is
chi != 1. The new sentence states exactly this: quantifiers in the same
order, prime q >= Q_0, the same T, the inequality of Theorem 1.1 (the
unnormalised sums are equivalent to the averaged ones), 2/3 - eps in
place of the rate, no distinct-zero clause, no C and no lambda. Correct.

### 7. Numbers

- l >= 63: roots 10^23.8112, 10^22.9876, 10^21.3891 (eps0 = 0.5, 1, 2);
  printed 23.82, 22.99, 21.39 under the round-up convention of the
  appendix. Correct; all below 10^70.51.
- 0.57 and 0.141: (3/4)^2 = 0.5625, (3/8)^2 = 0.140625. Correct as
  bounds for (3 lambda/8)^2 at lambda < 2 and lambda < 1.
- M11: trapezoid rule on 2^18 nodes, checked against mpmath at four
  beta to six decimals of log|J|; 53 local maxima on [20, 400]; fit
  2.8875 - 1.5288 sqrt(beta), R^2 = 0.99987, stable under grid steps
  0.5, 0.1, 0.02 with parabolic refinement (2.8886, 2.8876, 2.8875).
  All sampled points: 2.32 - 1.536 sqrt(beta), R^2 = 0.980. Printed
  2.89, 1.53, 0.9999 and the factor 2.3 (1.5288/(2/3) = 2.293) are
  correct.
- Table 2: byte-identical between `base/` and `work/` (sha1 of the
  tabular block equal). No root of A1-A8 printed in Appendix E changed;
  the only numbers added there are the three roots of l >= 63.

### 8. M3, M6, M9

- M3 (no edit): agreed. Under A5, L < log q - log 2, hence
  log L < loglog q; with log T <= A loglog q and 1/T <=
  (log q)^{-(2+eps)} the printed "<=" holds. Minimum of
  loglog q - log L on my grid where A5 holds: 2.8e-4 > 0. The inequality
  uses A5, which the paragraph establishes only in gate (c), after it;
  not an error.
- M6 (no edit): agreed. (q - 2) - log(q/2)(log(q/2) + 2) >= 0.3278 for
  q >= 5, so (1 + 1/(q-2)) L(L+2) <= (L+1)^2 for L <= log(q/2), and
  M(tau) + (L+1)/pi <= 0.47747 l + 1.33472 on |tau| <= 2T. The printed
  0.4775 l + 1.34 is true with the factor absorbed. It uses L <= l,
  which holds when X < q/2 and T >= pi.
- M9 (no edit): agreed. L(L+2)/(Tl) -> 0 iff T/log q -> infinity; the
  Scope paragraph gives the scale. The first site is inside the
  mirrored Lemma 4.4, and `repositioning/SANCTIONED-EDITS.md` has
  queued the rewording of that clause since 7 September.

### 9. Mirrored statements

`mirrors.py`: the bodies of Theorem 1.1, Corollary 1.2, Lemma 3.2 and
Lemma 4.4 in the article, and of thmE, corbridge, lemRT, lemOD in the
package, are byte-identical between `base/` and `work/`. Article against
package: thmE, corbridge and lemOD are token-identical; lemRT differs
only where the article has `Section~\ref{sec:setup}`,
`Section~\ref{sec:assembly}` and the package "Section~1", "Section~5",
which rule 1e resolves. The repository checker, run on the working
copies from a shadow tree, reports rule 1e ("4 mirrored statements
compared token by token") and rules 1a-1d, 3 without failure; its three
failures there are file pointers that the symlinked tree cannot resolve
and are not failures in the repository.

### 10. Flagged items

M12 proposal ("Throughout, eps0 and C of Section 1 are fixed and enter
via T_q and lambda; the implied constants depend only on them."): true.
Theorem 1.1's constants depend on eps0 and C only; the W-weighted bound
takes a supremum over q >= Q and is independent of W; the unweighted
form adds the factor max(2, 2^{eps0}) and a relative loss Q^{-1+o(1)}.
Its ledger is right: both threshold facts are in the proof ("Q > q_0
already puts every modulus in the support above the threshold";
"q > sqrt Q > q_0 for Q > q_0^2") and in Appendix E ("Corollary 1.2
inherits these thresholds ..."), class (a). It must be made in both
files in the same tokens and recorded as a sanctioned statement edit.

I4 (the sentence inside the Montgomery-Taylor theorem): true. D.5 gives
the functional m*, H* and the taper constants 0.704570/L against
0.6429136/L; D.1(v) gives C_2 <= 32.6 for the end-effect term; D.4
gives C_rho^MT for the tail; D.7 gives the limits of a and b, hence the
factor at most 1.72 of the congruence term. (H*)'(1) = 0.6847550854 is
printed as 0.684755... Consistent with D.6 ("the window constants
C_rho (D.4), C_2 (D.1(v)) and a, b (D.7)"), with the Status clause and
with the list after the assembly in Section 5.

### 11. Style contract

- Blocklist: no hit in any added line; `prose_lint.py` output for both
  working copies equals that of the baseline.
- Scope words introduced: "at two places" (false, hunk 14); "each"
  (hunk 18, supported at batch level); "every c <= pi" (hunk 29, corner
  above); "only" in the Table 3 row (true: Appendix C is cited from
  Section 10 and from itself); "for every fixed K, uniformly in
  lambda >= 1/2" (true).
- Restatement: the l >= 63 sentence of Appendix E is the fourth mention
  of that condition ((R2), Proposition 7.1, B.6); it adds the roots and
  is acceptable. The closing clause "so a constant factor c > pi needs
  C > 2 + eps0" and "is covered when C > 2 + eps0" twenty lines earlier
  make one point twice, once as sufficient and once as necessary;
  acceptable.
- Vocabulary: the package sentence rewritten in hunk 30 keeps "the
  endgame specialisation"; the contract's fixed replacement is "the
  parameter choice of Theorem 1.1" (here simply "the specialisation").
- Audit-log rule: the dates and version numbers of hunk 18 are in the
  methodology section, which is their place.
- Deleted-fact ledger: complete for the corrector's edits; stale or
  missing for the coordinator's (Notes, items 1 and 3 above).

## Sites the batch missed

1. `review-package.tex` l. 1062: "conductor-uniform
   $N_\chi(t+1) - N_\chi(t) \le A_0\log(q(t+3))$"; extra (iii) changed
   the two article sites to $N_\chi(t, t+1)$ and left this one.
2. `review-package.tex` l. 1318-1319: "The window half of this question
   closed 17 August 2026 --- what is asked there is now a check of a
   closure." After G3 the variant is conditional on an observation that
   the article does not state as a theorem; "closed" and "closure" say
   more.
3. `review-package.tex` l. 1627-1630 (scope note for Version 2.3): "the
   $T$-range audit closed, extending Theorem~1.1 to every ... with a
   common-window variant of the bridge corollary". Left as a record by
   the corrector; it is the one remaining sentence that says the
   theorem was extended.
4. `review-package.tex` l. 190-194: "Since 17 August 2026 the Article
   also records, in its Appendix E, ... when $C \ge A$": the date now
   governs a location that exists since 2.4.6 and a condition that
   exists since 19 November.
5. `family-theorem.tex` l. 1199-1200 (Lemma 4.1, Step 1): the first
   citation for the formula applied to L(s, chi) and to the non-even
   f_k * f_k~ is still AF26 (2.2), which Section 1 now describes as the
   case of zeta and even test functions; the source's statement stands
   second, as "v1:".
6. `family-theorem.tex` l. 1256-1258 (Lemma 4.1, Step 2): the one-sided
   count N_chi(T, 2T) = (T/2pi) l_1 + O(log qT) is still cited to
   "Thm. 14.5" without saying that the count is one-sided (G1); the
   corrector flagged it pending the book.
7. `family-theorem.tex` l. 1081 (Corollary 3.5, proof): "(recall
   $\lambda \to 1$)" is at lambda(q) without the symbol (mandate 4).
8. Remark 1.3, the scope of "when C >= A" (hunk 6, fix above).
9. Table 3 lead sentence and caption against the new row (hunk 25, fix
   above).

Observed outside the 29 findings, not caused by the batch:
`review-package.tex` l. 855-856 prints the reconciliation term as
"$3.7\cdot10^{-3}$ at $\log q = 100$ against an endgame margin $0.217$";
the article prints "less than $3.0\cdot10^{-3}$ ... ($3.1\cdot10^{-3}$
at $\varepsilon_0 = 1$), at $C = 2 + \varepsilon_0$" (recomputed:
2.945e-3 at eps0 = 0.5). The package figure is that of the bandwidth of
the versions through 2.5.

## What I did not verify

- The theorem numbers in Montgomery-Vaughan and Iwaniec-Kowalski, and
  whether those theorems count one-sidedly.
- Sono's and Conrey-Iwaniec-Soundararajan's T-ranges at the source;
  mandate 3 uses them as quoted in `audit-242/PHASE0-citations.md`,
  item 8.
- The source's proofs for correctness; they were read for their uses of
  (2.11) only. Pages other than 8, 12 and 18 were read as extracted
  text.
- The audit records beyond their headers, summaries and the sections
  quoted in the table of mandate 5.
- The Lean build and the declaration counts 163, 27, 1063.
- Connes's text (hunks 10-12 are a renaming).
- The compiled output of the working copies; no build was run.
