# VERIFY-248: hostile verification of the 2.4.8 correction batch

Date: 6 September 2026. Object: `latex/family-theorem.tex` (2.4.8-draft in
progress) against the 2.4.7 state (`ft-247.tex`, 319-line diff). Sources
read: the source preprint (`claude-2026-more-than-two-thirds.pdf`, text
extracted: (2.11)-(2.19), (5.5)-(5.13), Prop. 5.6 proof, Remark 5.9,
para. 7.1), AF26 v1/v2 (not needed for this batch). Constants recomputed
with `audit-242/scripts/common.py` in the venv (scripts `v248.py`,
`v248b.py` in the session scratchpad). Consistency checker run: PASS,
rule 1e compares 4 mirrored statements. No file of the repository edited.

Verdicts: (1) CORRECT (four wording defects, none numerical);
(2) DEFECT x3 (definition of C_2, a factor 2 in the tail bound, one stale
sentence), all numerically harmless; (3) CORRECT; (4) CORRECT except
"all three losses" (J_T is a gain) and one surviving "density l" in (R4).

---

## (1) The scale correction: CORRECT

### (a) Scale assignment: verified

Chain, each link read at source or in the manuscript:

- Source (2.20): G_kl = W(f_k,f_l), Gtilde := G/L. Source (5.6):
  L^2 tr Gtilde^2 = sum G_kl^2 = iint K^2 nu nu'. Lemma 5.4's proof:
  iint_{I x I} K_inf^2 nu nu' = L^2 M with M := iint_{I x I} Phi(tau-tau')^2
  nu nu' (K_inf = L Phi). So sum G_kl^2 = L^2 M + end effects.
- Manuscript Section 6 opening: (aL^2)^2 tr Ghat^2 = iint K^2 nu nu' with
  Ghat = G/(aL^2) (Section 1). Hence ||Ghat||_F^2 = L^2 Mbar/(a^2 L^4)
  + ... = Mbar/(a^2 L^2). Consistent with tr Ghat = aL^2 N/(aL^2) = N.
- Source (5.10): M[P,P] = (1/2pi^2) Re sum a_n a_m int Phi(x)^2 n^{ix}
  [int (n/m)^{i tau'} + int (nm)^{i tau'}] dx. Per pair, with
  int Phi^2 = 2 pi b L: (1/2pi^2)(2 pi b L) min(T, 2/|log(m/n)|)
  = (bL/pi) min(...). This is on the M-scale. Manuscript Prop. 7.2 states
  the weight "enters the reduced second moment" and reproduces (5.10)
  with the outer 1/(2pi^2): M-scale. Lemma 4.4's statement and proof
  ("the outer structure contributes 2 pi b L", total 4 pi b L(L+2)) are
  on the same scale.
- B.6: main term on the (5.6)-scale L^2 Mbar with archimedean part
  (b/2pi) L^3 T l^2: 2 pi b L * T * (l/2pi)^2 = bLTl^2/(2pi), times L^2.
  B.7: "the iint-scale of (5.6) divided by L^2 ... Mbar ~ (b/2pi) L T l^2".
  Both consistent.
- Lemma 4.3's "after normalization ... lambda/3": D = (T/pi) sum a_n^2
  g(y_n) ~ T L^3/(6 pi) on the M-scale; divided by a^2 L^2 and by
  avg N = Tl/2pi it is L/(3 a^2 l) = lambda/(3a^2) -> lambda/3. Same
  a^2 L^2 passage; the archimedean part likewise gives b/(a^2 lambda)
  -> 1/lambda. Note: Lemma 4.3 never writes "a^2 L^2"; it says only
  "after normalization". Lemma 4.4's new Scope sentence "the passage
  Lemma 4.3 makes for the diagonal" points to something the reader will
  not find spelled out there (nit, see N1.3).

So 4 pi b L(L+2) is a bound on Mbar and the pre-2.4.8 division by avg N
alone was short by the factor a^2 L^2. The correction is right.

### (b) Algebra of the new Scope display: verified

4 pi b L(L+2)/(a^2 L^2 avg N), avg N ~ Tl/2pi:
= 8 pi^2 b (L+2)/(a^2 L T l) <= 8 pi^2 (L+2)/(a^2 L T l) [b <= 1]
= 8 pi^2 (lambda l + 2)/(a^2 lambda l^2 T) [L = lambda l]
~ 1/(lT) ~ (log q)^{-1} (log q)^{-(2+eps0)} = (log q)^{-3-eps0}. Correct.
(The "<=" absorbs the (1+o(1)) of avg N = T ell_1/2pi + O(l) >= Tl/2pi;
Prop. 5.1(c) carries it explicitly.)

### (c) Consequences: verified, with recomputed numbers

Section 1 display 2/3 - avg N_0^s/avg N <= (2/3 - H) + 6 D_0/T
+ O(1/log q): every term now inside the O(1/log q) is O(1/log q) or
smaller (taper 1/L; congruence (log q)^{-3-eps0}; trace O(1/T); (R2)
(log q)^{-(2+eps0)} (loglog q)^2; buffer's O(1/l) correction
(log q)^{-1-eps0}; X/q-terms super-polylog). The buffer identity
6 D_0/T = (27/32) lambda^2 (1+eps0/4)^2 (l/log q)^2 (log q)^{-eps0} is
exact. The distinct-clause display and 5/6 - H_dist = (1/2)(2/3 - H) are
exact (H_dist = (1+H)/2).

Recomputed (a = 1 - 2/L, b = 1, q >= 10^4, grid to 10^400):

| eps0 | max cong/buffer | max cong/((2/3)/LL) | max buffer/((2/3)/LL) | max D_0/T |
|---|---|---|---|---|
| 0.5 | 0.282 (at 10^4) | 0.196 (at 10^4) | 0.789 (at 10^7.25) | 0.0349 (at 10^4.19) |
| 1 | 0.165 | 0.055 | 0.334 | 0.0167 |
| 2 | 0.065 | 0.0046 | 0.070 | 0.0035 |

So "the congruence term lies below the buffer term and below
(2/3)/loglog q for every q >= 10^4" holds; "the buffer term lies below
(2/3)/loglog q throughout" holds (checked down to 10^1.5 as well). At
q = 10^4, eps0 = 0.5 the congruence term is 0.059 (old form: 1.53).

A8 largest roots (log10 q), nominal trace terms 4l/T + 4q^{-1/2}:
7.84, 5.32, 4.40 -- match. With the fourth term 8 pi lambda (T^{1/2}+1)
q^{-1/2}: 8.56, 7.72, 8.80 -- match. Under the MT budget H*: 7.81, 5.31,
4.39 (restored: 8.54, 7.72, 8.80). A7 roots 361.32, 169.45, 77.14
unchanged. D.7's "more than seventy orders of magnitude": 353.5, 164.1,
72.7 with the nominal roots -- holds (tight at eps0 = 2; with the
restored root 8.80 it would be 68.3, but the sentence names the nominal
roots). Prop. 5.1(c), the Section 5 rate paragraph and the T-gate (b)
sentence carry the new rate consistently.

### Defects in the surrounding prose (none numerical)

D1.1 (Section 1, the O(1/log q) list). "the autocorrelation factor
J_T = 1/3 - O(1/L) of the diagonal ... all three losses". J_T < 1/3
makes the prime part of the second moment smaller than lambda/3, hence
the certificate larger: a gain, in the safe direction. Numerically
(script v248b.py, L = 18, w = 1, rho_B): J_T = 0.2661 against 1/3, the
ramp correction being -2 alpha/L = -0.0643 with alpha = int_0^1
(1 - rho_B^2) = 0.579 (g(y) = L - |y| - 2 w alpha for w <= |y| <= L - 2w);
even with (L-|y|)_+ in place of g the value is 0.3257 < 1/3 (the prime
sum 160.4 lies below L^2/2 = 162). The two genuine losses are b/a^2 > 1
(b/a^2 - 1 ~ (2w/L) int (1-rho^2)^2 = 0.5145 (2w/L) > 0) and
m(lambda_1) - m(lambda) > 0. Fix: "the first and third losses, the
second a gain" (or drop "all three losses").

D1.2 (Section 1, twice: the "not effective bounds" sentence and the
list). "the (R2) end-effect term, << C_2 Psi_0" / "with an implied
constant << C_2 Psi_0" attached to the size (2+eps0)(loglog q)^2
(log q)^{-(2+eps0)}. B.6 gives E_1 + E_2 << C_2 L^3 l^2 (log L)(log T)
against (b/2pi) L^3 T l^2, i.e. relative error << C_2 Psi_0 log T/T with
Psi_0 ~ log L ~ loglog q; the (loglog q)^2 already contains Psi_0. As
printed, Psi_0 is counted twice. Fix: "implied constant << C_2" (or
state the size as (2+eps0) Psi_0 (loglog q)(log q)^{-(2+eps0)}).

D1.3 (Section 5 rate paragraph; Prop. 5.1 proof). "All are
exp(-(1+o(1)) log q/loglog q)" for O_1, O_2, the prime part of the trace
and the (R6) cross terms. True for O_1, O_2 (B.7: (qT)^{lambda-1}); the
trace's prime part is q^{-1/2+o(1)} (Lemma 4.1, Step 4) and the (R6)
remainder is << l sqrt X/(q-2) on the moment scale, i.e. q^{-1/2+o(1)}:
far smaller. Correct as an upper bound only. Fix: "All are
<< exp(...)". (Same paragraph: "The factors q^{(lambda-1)/2}" is the
pre-existing sqrt X/q exponent, not the X/q one; harmless.)

N1.1 (nit). Prop. 5.1(c) and the Introduction: "... times avg N to
||Ghat_chi||_F^2" / "O(1) to ||Ghat_chi||_F^2". The congruence classes
exist only after the family average; write avg_chi ||Ghat_chi||_F^2.

N1.2 (nit). "two powers of log q below the trace error" (Lemma 4.4
Scope, Section 5) measures against the budgeted 4l/T ~ (log q)^{-1-eps0};
Section 1's list calls the trace error O(1/T) (one power above the
congruence term). Both are defensible (Lemma 4.1 Step 4: O(l) absolute,
"converted lossily to O(l/T)"), but the two sentences use different
conventions.

N1.3 (nit). Appendix E: "with the prime part's factor 2 pi lambda T^{1/2}
restored". Lemma 4.1 Steps 3-4 give, for the four traces,
8 lambda (2 T^{1/2} + 1) q^{-1/2} (roots 8.37, 7.35, 8.35), not
8 pi lambda (T^{1/2}+1) q^{-1/2}. The printed term is larger, hence
conservative, but its factor 2 pi is not derived anywhere in the text.

---

## (2) The B.6 envelope: DEFECT (three items), numerically harmless

At source. (2.13): ||phi'||_1 = 2, ||phi''||_1 = 2||rho''||_1/w,
||(phi^2)'||_1 = 2, ||(phi^2)''||_1 <= c_rho/w, c_rho := 4||rho'||_inf
+ 4||rho''||_1. (2.17): max(|phihat(r)|, |Phi(r)|) <= psi(r) :=
min{L, 2/|r|, c_rho/(w r^2)} -- an envelope for BOTH phihat and
Phi = (phi^2)^hat. (2.18): Psi_0 = int_0^inf psi = 4 + 2 log(c_rho L/4w)
(split at 2/L and c_rho/2w). Lemma 5.4's proof: int_Delta^inf psi <=
min(Psi_0, c_rho/(w Delta)) -- ONE-SIDED.

What B.6 needs is an envelope of phihat (K is built from phihat): (2.17)
supplies it. The branch 2/|r| is valid for this window (|phihat| <=
||phi'||_1/|r|, ||phi'||_1 = 2 for the monotone ramps): correct.

D2.1 (definition of C_2). "C_2 := ||(phi^2)''||_1 <= 31.3, valid for
this window by the source's (2.13)" together with "The constant C_2 is
the source's c_rho". These conflict. Recomputed for rho_B at w = 1:
||rho_B'||_inf = 2.6054, int|rho_B''| = 2*2.6054 per ramp, so
c_rho = 4*2.6054 + 4*5.2108 = 31.265 -- this is the 31.3 (D.1(v)'s
triangle-inequality bound 2||rho'||_inf int|rho'| + 2 int|rho''| =
31.26 and PHASE3-constants line 183 compute exactly c_rho). The true
||(phi^2)''||_1 = 13.21 and ||phi''||_1 = 10.42. The branch C_2/(w r^2)
as a bound on |phihat| needs C_2 >= w ||phi''||_1; (2.13) gives that for
C_2 = c_rho, not for C_2 = ||(phi^2)''||_1 (for rho_B it happens to hold,
13.2 >= 10.4, by the ramp-specific identity ||(phi^2)''||_1 = 8 max(rho
rho') >= 4||rho'||_inf = ||phi''||_1, which the text does not give).
Also ||(phi^2)''||_1 already scales as 1/w, so "C_2/(w r^2)" with that
C_2 double-counts w. Fix: "C_2 := c_rho = 4||rho_B'||_inf +
4||rho_B''||_1 = 31.27 <= 31.3, so that ||phi''||_1, w||(phi^2)''||_1
<= C_2 by the source's (2.13)"; in D.1(v): "||(phi^2)''||_1 <= c_rho =
C_2 <= 31.3".

Mass bound: correct. For min{aL, 2/|r|, C_2/(w r^2)} the split points are
2/(aL) and C_2/(2w) (ordered iff C_2 a L/4w >= 1), giving 2 + 2 log(C_2 a
L/4w) + 2 <= 4 + 2 log(C_2 L/4w); the fourth (Gevrey) branch only
lowers the minimum. 4 + 2 log(31.3*86/4) = 17.02: "17.0 at L = 86"
correct.

D2.2 (tail bound). "int_{|r| >= Delta} psi <= min(Psi_0, C_2/(w Delta))".
Two-sided integral, one-sided bound: int_{|r|>=Delta} psi = 2 int_Delta^inf
psi <= 2 min(Psi_0, C_2/(w Delta)). Fix: write int_Delta^inf (as the
source does; that is also the form the E_1 lattice sum consumes, each
omitted lattice point lying on one side of I), or insert the factor 2.
The later "<< min(log L, Delta^{-1})" is unaffected.

D2.3 (stale sentence). "The constant branch is active only on |r| <~
C_rho/||phi||_1 ~ C_rho/L, so it repairs the |r|^{-1}-singularity of the
Gevrey form at the origin at a cost of O(C_rho) in mass" describes the
old two-fold minimum {||phi||_1, Gevrey}. With 2/|r| in the minimum the
constant branch is active on |r| <= 2/||phi||_1 ~ 1/L and costs exactly
2 in mass (the first "2" of 4 + 2 log). Fix: "The constant branch is
active only on |r| <= 2/||phi||_1 ~ 1/L, where it caps the 2/|r| branch
at a cost of 2 in mass".

Rest of B.6 agrees with the new definition: the "C_2/r^2 branch absorbs
it" sentence now refers to an existing branch (before 2.4.8 it did not);
Psi_0 ~ log L follows from (2.18); the E_1 display's (3/pi) C_2 Psi_0 L
is the source's 6 c_rho Psi_0/h at h = 2 pi/L. Harmless: D.1(v) still
prints "the B.6 envelope psi = min{L, 2/|r|, C_2/(w r^2)}", the source's
three-fold form, not B.6's four-fold one.

---

## (3) Lemma 3.2: CORRECT

Statement now carries both inequalities; Step 3 derives the second:
||Ahat||^2 >= 4 tr Ahat - 3 s_1 - 4 s_2 - 4 p and 3 s_1 + 4 s_2 + 4 p =
2(s_1+s_2+p) + (s_1 + 2 s_2 + 2p) <= 2(s_1+s_2+p) + N(I'), whence
s_1 + s_2 + p >= (1/2)(4 tr Ahat - N(I') - ||Ahat||^2). Both are linear
in tr and ||.||^2 with chi-free coefficients (Step 2's a L^2 and lattice
are archimedean), so they average termwise. Section 5 now cites "the
second inequality of Lemma 3.2" instead of a variant "proved with" it:
consistent. A.5's Lean pointer (ranktrace_certificate,
ranktrace_certificate_distinct) is a claim about the Lean files, not
checked here.

Mirror: `review-package.tex` lemRT (lines 316-328) is token-identical
in content to `family-theorem.tex` lines 552-566; the only textual
differences are `Section~1`/`Section~5` in place of
`Section~\ref{sec:setup}`/`Section~\ref{sec:assembly}`, which resolve
identically. Checker rule 1e: PASS (4 mirrored statements).

---

## (4) Smaller items

4.1 Height convention: rho = 1/2 + i gamma gives Im rho = Re gamma;
"gamma in I" := Im rho in I for off-line zeros. CORRECT.

4.2 N_d(I') = s_1 + s_2 + 2p: the zero set of L(s,chi) is symmetric under
rho -> 1 - conj(rho) (functional equation with L(conj s, conj chi) =
conj L(s, chi)), the two members share Im rho, are distinct off the line
and have equal multiplicity; p counts unordered pairs. CORRECT.

4.3 Distinct-clause display, identity 5/6 - H_dist = (1/2)(2/3 - H),
Section 5's buffer 3 D_0/T (D_0/T through (1/2) N(I'), 2 D_0/T through
the return): CORRECT. Wording nit: "every term on the right is halved"
holds for the H-term and the buffer total (6 -> 3) but not termwise for
the return, which is 2 D_0/T in both chains.

4.4 H_dist(1) = (1 + 0.6725007037)/2 = 0.83625035 (printed 0.8362503 is
a truncation; rounds to 0.8362504; pre-existing). H_dist'(1) =
(1/2) H*'(1) = (1/4) cot^2(1/sqrt2) = 0.34237754: CORRECT, and
H*'(1) = 0.68475509 confirms the 0.684755.

4.5 Lemma 4.3 without "with density l": CORRECT (D carries no density
factor; the substitution lives in mu). DEFECT (residual): Section 6,
(R4), line 1659 still reads "and the paper's D appears with density
l"; contradicts the corrected statement and line 1890 ("D itself
carries no density factor"). The proof's own "the source paper's
evaluation of D with log(T/2pi) replaced by the family density l"
(line ~1189) has the same tension, pre-existing. Fix: delete "with
density l" in (R4) (the diagonal's density enters only through avg N
in the normalization).

4.6 J_T := 2 L^{-3} sum_{n<=X} Lambda(n)^2 n^{-1} g(log n): matches the
source's Remark 5.9 (a_n^2 = Lambda(n)^2/n, y_n = log n). Derivation:
the sandwich on phi^2 gives (L - 2w - |y|)_+ <= g <= (L - |y|)_+
(source (2.16)); partial summation against S(y) = sum_{n <= e^y}
Lambda(n)^2/n = y^2/2 + O(y) sandwiches sum a_n^2 g(y_n) between
(L-2w)^3/6 + O(L^2) and L^3/6 + O(L^2). Lemma F(iii) is the right
citation: its sharp form is derived in B.3, Step 3 by partial summation
from Mertens, with an UNSIGNED O(L). Hence what the derivation yields is
J_T = 1/3 + O(1/L); the printed "1/3 - O(1/L)" asserts a direction the
sandwich does not give (it is true, by the ramp computation and
numerically, see D1.1, but that direction is a gain). Minor: write
"1/3 + O(1/L)" or add the ramp identity.

4.7 Prop. 5.1(d) "2 avg N(I') = 2 avg N (1 + (2 D_0/T)(1 + O(1/l)))":
CORRECT (avg N(I') = avg N + avg N(I'\I)). (h) with J_T: CORRECT modulo
4.6.

4.8 Section 1's O(1/log q) list: each named term is O(1/log q) or
smaller (checked in (1)(c)); "all three losses" is wrong for J_T
(D1.1); "trace error O(1/T) by Lemma 4.1" rests on Step 4's remark, the
lemma's display saying l/T (N1.2).

4.9 Table 1 A6 and Cor. 3.5: D_0 = (3 lambda/8)^2 (1+eps0/4)^2 l^2 >=
(3 lambda l/8)^2 = (3L/8)^2 >= (3/2)^2 = 9/4 > 1 under A3 (L >= 4).
CORRECT.

4.10 Table 1 A7 row: the passage costs are 4 theta_0 (trace, four
times) and 2 theta_0 (avg ||Ghat||^2)^{1/2} + theta_0^2 with
avg ||Ghat||^2 ~ m avg N; A7 is theta_0 <= 1 with C_rho^2 restored
(Cor. 3.5(i)); the T-gate (b) sentence's relative forms 4 theta_0/avg N
and 2 theta_0 (m/avg N)^{1/2} agree. CORRECT.

4.11 Section 9: 9/64 = 0.140625 (eps0 -> 0 limit of D_0/T); the computed
maxima over q >= 10^4 are 0.0349, 0.0167, 0.0035 at eps0 = 0.5, 1, 2:
"at most 0.035" CORRECT (attained near 10^4.19 at eps0 = 0.5).

4.12 Appendix E "half the deficit at every q": 2/3 - H(1-x) = (2/3)x +
x^2 + O(x^3), so 5/6 - H_dist(lambda(q)) = (1/3)/LL + (1/2) LL^{-2} +
O(LL^{-3}). CORRECT. The root (9 - sqrt 69)/2 = 0.34669 unchanged.

---

## Recomputed numbers (one place)

- Rate: 4 pi b L(L+2)/(a^2 L^2 avg N) = 8 pi^2 b (L+2)/(a^2 L T l);
  at q = 10^4: 0.0589, 0.0165, 0.00137 (eps0 = 0.5, 1, 2); old form
  1.53, 0.54, 0.066.
- A8 roots: nominal 10^7.84, 10^5.32, 10^4.40; restored fourth term
  10^8.56, 10^7.72, 10^8.80; Lemma-4.1 form 8 lambda (2 T^{1/2}+1)
  q^{-1/2}: 10^8.37, 10^7.35, 10^8.35; MT budget nominal 10^7.81,
  10^5.31, 10^4.39. A7: 10^361.32, 10^169.45, 10^77.14.
- Ratios (max over q >= 10^4): cong/buffer 0.28, 0.16, 0.065;
  cong/((2/3)/LL) 0.20, 0.055, 0.0046; buffer/((2/3)/LL) 0.79, 0.33,
  0.070; D_0/T 0.0349, 0.0167, 0.0035.
- Envelope: c_rho(rho_B) = 31.265; true ||(phi^2)''||_1 = 13.21;
  ||phi''||_1 = 10.42; Psi_0(L = 86) <= 17.02.
- Taper: alpha = int(1 - rho_B^2) = 0.579, beta = int(1 - rho_B^4) =
  0.644, 2 alpha - beta = 0.515 > 0 (b/a^2 > 1, loss); J_T(L = 18) =
  0.2661 < 1/3 (gain).
- H*(1) = 0.67250070, H*'(1) = 0.68475509, H_dist(1) = 0.83625035,
  H_dist'(1) = 0.34237754.
