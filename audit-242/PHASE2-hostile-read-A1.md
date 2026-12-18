# PHASE 2 hostile read, referee A1: Section 1, Section 3, Appendix A, Appendix C

Date: Saturday 5 September 2026, 00:26 CEST.
Document: latex/family-theorem.tex, Version 2.4.4-draft (3815 lines).
Referee: hostile specialist (Dirichlet L-functions, explicit formulae,
Levinson-Montgomery methods). Mandate: break the setup (Section 1) and
the zero side (Section 3), plus Appendices A and C; Sections 2, 4-7 and
Appendix B belong to referee A2 and are assumed as stated where my half
consumes them.

Method. The tex is read in blocks of at most 150 lines, blind to every
other repository file except the two AF26 PDFs (pdftotext -layout to
scratchpad, grepped) and, for footnote claims about formalization,
files under lean/ZetaGap/ZetaGap/. Findings are appended after each
numbered statement or block, each with tex line numbers, a short
verbatim quote, the defect, a severity (FATAL / SERIOUS / MINOR /
TASTE) and a fix. A finding without quote and argument is not recorded.
Numerical claims are recomputed with short Python scripts where the
mandate asks for it.

Severity key: FATAL = false assertion or gap that breaks the theorem;
SERIOUS = gap a referee requires filled before acceptance; MINOR =
imprecision with a local fix; TASTE = register only (short list at the
end, at most eight).

## 1. Section 1 (lines 195-656): conventions, Theorem 1.1, Tables 1-2, error display, T-range audit, Corollary 1.2, Remark 1.3

### 1.0 Numerical recomputation (pure-Python Simpson + bisection; script a1_numerics.py in scratchpad)

All numerical claims of the paragraphs after Table 1 were recomputed from
the definitions of lines 199-205 and Corollary 3.5's D_0 =
(3 lambda/8)^2 (1+eps_0/4)^2 l^2, with l = log(qT/2pi), T = (log q)^{2+eps_0},
lambda = 1 - 1/loglog q, C_rho = 2e^{9/2}/I_b:

- I_b = 7.02986e-3 (line 216: 7.0299e-3, agrees); C_rho^2 = 6.559e8 (line 397: 6.56e8, agrees).
- A7 largest root: eps_0 = 2 -> log10 q = 77.1356 (Table 2: 10^77.14, agrees);
  eps_0 = 1 -> 169.447 (10^169.45, agrees); eps_0 = 0.5 -> 361.3 (below A8, so A8 binds, agrees).
- A8 largest root: eps_0 = 0.5 -> 3356.953 (10^3356.95, agrees); eps_0 = 1 -> 47.418 (10^47.42, agrees); eps_0 = 2 -> 6.770 (10^6.77, agrees).
- A5 size half at eps_0 = 2: root log10 q = 13.975 (10^13.98, agrees); no root above e^3 at eps_0 = 1.50981, a root at eps_0 = 1.51 (agrees with the 1.50981 claim).
- A5 X >= 2 half: exact roots log q = 3.28, 3.21, 3.11 at eps_0 = 0.5, 1, 2; the quoted 3.37 is a valid sufficient bound uniform in eps_0 <= 2.
- A6: max D_0/T over q in [10^4, 10^1004] = 0.0349, 0.0167, 0.0035 (line 386: <= 0.035, agrees); the eps_0 = 0 limit 9/64 is right.
- Crossover roots 10^6.137, 10^200.961, 10^477768.96 (lines 452-454, agree).
- H(lambda(q)) >= 0.5 at LL >= 5.37 (log10 q >= 93.53), >= 0.6044 at LL >= 12.15 (log10 q >= 81904.13), >= 2/3 - 0.01 at LL >= 68.16 (log10 q = 1.7276e29): all agree with lines 472-482.
- Corollary 1.2 squares 10^6713.91, 10^338.89, 10^154.27 are 2x the exact roots (agree to rounding).
- The 5/6 vacuity point (9 - sqrt 69)/2 = 0.3467 is the root of H_dist = 3/2 - 1/(2 lambda) - lambda/6 = (H+1)/2, consistent with the displayed rate (1/3)/LL.

No numerical defect found in Section 1.

### 1.1 The conventions (lines 197-289)

Every hypothesis Theorem 1.1 needs is fixed: q prime >= 5, T, l, lambda(q), L, X, w = 1, the lattice with d = floor(LT/2pi) (so tau_{d-1} < 2T), D_0 by Corollary 3.5, I and I'. Two objects are used but never defined in the article: the "Weil Hermitian form" (line 220) and the support of phi (line 210-217 give the ramp, never the interval). Lemma 3.1 needs "phi is real and even" (line 712), so the support is a symmetric interval of length L; X = e^L then matches a convolution support [-L, L] on the prime side. The reader has to reconstruct this.

FINDING S1-A (SERIOUS, together with S3-E below: the central object is undefined and the printed modulation sign puts each per-character window at (-2T, -T]). Lines 219-221, "the d x d Gram matrix of the Weil Hermitian form against the lattice states f_k = phi(u) e^{-i tau_k u}". Neither the form nor supp phi is written anywhere in Sections 1 or 3; both are consumed by Lemma 3.1 (evenness, reality), Lemma 3.2 (the entries G_chi(j,k) as sums over zeros), Lemma 3.3 (the strip bound on hat phi) and Appendix C (the prime-side length X). Fix: one display after line 221, "W_chi(f,g) := sum_rho hat f(gamma) conj(hat g(gamma)), the sum over the nontrivial zeros rho = 1/2 + i gamma of L(s,chi) [with the convention actually used for off-line zeros], and phi is supported in [-L/2, L/2], equal to 1 on [-L/2 + w, L/2 - w]" — whichever is the convention the proofs use.

### 1.2 Table 1 (lines 328-373)

A1-A2, A4, A5, A8: the "where it is used" column is consistent with the text (A5's equivalence X < q/2 <=> lambda l < ell - log 2 and the sufficient condition ell > (2+eps_0) LL^2 are verified: the residual constant (2+eps_0) + log pi - log(2pi)/LL is positive for LL > 0.6). A3, A6, A7 point into Lemma 3.4 Steps 1 and 4 and Corollary 3.5; verified below in Section 3 of this report (A3: Step 1 uses a >= 1/2 and the flat top L - 2w; A6: Step 4's split at T/4; A7: Corollary 3.5 (i)). No defect.

### 1.3 The explicit error display (lines 436-460)

FINDING S1-B (MINOR, but the display is false as written). Lines 441-445:
"2/3 - avg s_1/avg N <= (2/3)/loglog q + 16 pi/(log q)^{eps_0} + O((log q)^{-1-eps_0})".
Two positive terms of the assembled error are missing and are not covered by the O-term.
(i) The buffer charge 4D_0/T of condition A8 (line 368) and of Section 5 (line 1615, "the third is charged as the 4D_0/T of condition A8"): 4D_0/T = (9/16) lambda^2 (1+eps_0/4)^2 l^2/T = (9/16)(1+eps_0/4)^2 (log q)^{-eps_0}(1+o(1)), the same order as the 16 pi term (at eps_0 = 2: 1.27 (log q)^{-2} against 50.3 (log q)^{-2}), not O((log q)^{-1-eps_0}).
(ii) The remainder of 2/3 - H(lambda(q)): with lambda = 1 - 1/LL, 1/lambda = 1 + 1/LL + 1/LL^2 + ..., so 2/3 - H = (2/3)/LL + 1/LL^2 + 1/LL^3 + ..., and the +1/LL^2 is positive and far larger than (log q)^{-1-eps_0}. The paragraph's own line 439 says O((loglog q)^{-2}) and then drops it from the display.
Fix: replace the display by
  2/3 - avg s_1/avg N <= (2/3 - H(lambda(q))) + 16 pi (log q)^{-eps_0} + 4 D_0/T + O((log q)^{-1-eps_0}),
  with 2/3 - H(lambda(q)) = (2/3)/LL + LL^{-2} + O(LL^{-3}),
and adjust the crossover sentence (the coefficient 16 pi becomes 16 pi + (9/16)(1+eps_0/4)^2; at eps_0 = 2 the root moves from 10^6.137 by a negligible amount). The theorem's O(1/loglog q) is unaffected.

FINDING S1-C (MINOR). Lines 455-460, the eps_0 = 0 aside: "the second is constant, and the buffer return ... degrades the bound from 2/3 to 2 - 9/16 - 4/3 = 0.104 and makes it vacuous once D_0/T >= 1/6". At eps_0 = 0 the off-diagonal term is 16 pi (1+o(1)) = 50.3 > 2/3, so the certificate is vacuous from that term alone; the arithmetic 0.104 is what the buffer would do if the off-diagonal term were absent. Fix: "even with the off-diagonal term ignored, the buffer alone degrades ...".

### 1.4 Paragraphs after Table 2 (lines 391-424, 462-490)

Line 421-423 "charges the buffer four times through 2N_chi(I')/avg N = 2(1 + 2D_0/T)": N_chi(I')/N_chi(I) = 1 + 2D_0/T + O(1/T) by Riemann-von Mangoldt; the O(1/T) is below the trace error 4l/T. Consistent. Line 466 "H(lambda(q)) = 2/3 - (2/3)/loglog q + O((loglog q)^{-2})": correct (the O-term is -1/LL^2 - ...). No defect.

### 1.5 The T-range audit (lines 492-542)

The audit is asserted ("The audit behind this paragraph (in the repository)"), and the theorem itself is stated at the exact T. Gate (a) for the zero side is checked in my Section 3 below (Lemma 3.4 reads T only through l, the hypothesis D_0 <= T/4 and, in the j > T block, through T itself as the block boundary — see finding S3-? there); gate (b)'s inequality 2 pi (log qX)^3/(Tl) <= 16 pi (1+o(1)) (log q)^{-eps} is right (log qX <= 2 l); gate (c)'s "exactly log T < l/loglog q + log pi" is the correct rewriting of X < q/2, and sqrt X / q <= q^{-1/2} T^{1/2} is right since X <= qT/2pi.

FINDING S1-D (MINOR). Lines 495-505 claim a uniform theorem over (log q)^{2+eps} <= T <= (log q)^A "with the same O(1/loglog q) rate", and Remark 1.3 (lines 631-645) builds a common-window variant of Corollary 1.2 on it; but the article proves the theorem at the exact T and delegates the range to a repository audit. A referee cannot accept a stated uniformity on a citation to an unpublished audit. Fix: either (a) add the one-line reason at each of the three gates in the text (they are short: (a) every zero-side constant is a function of l and of D_0/T; (b) the three ratios are decreasing in T; (c) A5 holds throughout the range once ell > A (LL)^2), and say the theorem holds in the range, or (b) demote the paragraph and the common-window variant to a remark explicitly labelled unproved here. The displayed corollary is unaffected either way.

### 1.6 Corollary 1.2 and its proof (lines 544-604)

The split at sqrt Q: sum over primes q <= sqrt Q of q (log q)^{3+eps_0} << Q (log Q)^{2+eps_0}, the total over q <= Q is >> Q^2 (log Q)^{2+eps_0}; since A_q, B_q >= 0 the discarded moduli cost a relative O(Q^{-1+o(1)}) on the B-side only, and the inequality sum A >= (2/3 - eps) sum_{q > sqrt Q} B >= (2/3 - eps)(1 - O(Q^{-1+o(1)})) sum B is correct. loglog sqrt Q = loglog Q - log 2 keeps the rate. The W-form needs only q >= Q on the support. The uniformity claim ("a single function eps(q) -> 0 with no hidden dependence on lambda or the character") is exactly what Theorem 1.1's O(1/loglog q) means; the reference to Table 3 is to Section 5 (referee A2). No defect.

TASTE: line 570 "with implied constant uniform in the weight" — the displayed aggregation inequality is exact, there is no implied constant.

### 1.7 Remark 1.3 (lines 605-655)

T_q/T_Q = (log q/log Q)^{2+eps_0} = 1 + O(1/log Q) on the support of W: right. The common-window variant's range bookkeeping is right ((log Q)^A <= (2 log q)^A <= (log q)^{A+1} above sqrt Q once log q >= 2^A), but it rests on the T-range audit (finding S1-D). No further defect.

## 2. Section 3 (lines 706-1168): Lemmas 3.1-3.4, Corollary 3.5

### 2.1 Lemma 3.1, block structure (lines 708-728)

The composite symmetry rho -> 1 - conj(rho) preserves the zero multiset of one L(s,chi) with multiplicities, keeps the ordinate gamma (so a pair lies in I' together, which rho -> 1 - rho would not give), and with phi real and even gives u_{1-conj rho} = conj(u_rho), hence real symmetric G_chi. AF26 Prop 4.1 (v1 line 356, v2 line 354 of the pdftotext) is per-L-function linear algebra and ports. The rank bound "rank P_chi <= s_1 + s_2" is AF26's "rank P <= N_0^*(I')" (number of DISTINCT on-line zeros).

FINDING S3-A (MINOR; a false step under the literal definition). Line 224 defines s_2(chi) as the count of "double on-line zeros". With that reading Lemma 3.1's "rank P_chi <= s_1(chi) + s_2(chi)" (line 719) and Lemma 3.2 Step 2's "n_+(Q') <= s_2(chi) + p(chi)" (line 828) are false whenever L(s,chi) has an on-line zero of multiplicity >= 3 (each such zero is one more positive 1x1 block); nothing excludes such zeros. AF26 defines s_2 := #on_{>=2}, and the article's Step 3 (line 843, N_chi(I') >= s_1 + 2s_2 + 2p) and the 5/6 distinct-zero variant (s_1 + s_2 + p = number of distinct zeros) also need s_2 = number of distinct on-line zeros of multiplicity >= 2. Fix: line 224, "simple resp. multiple (multiplicity >= 2) on-line zeros, each counted once"; also define S_1(chi), S_2(chi) (used at lines 811, 816, 825 and never introduced) as the corresponding sets, and p(chi) as the number of distinct pairs {rho, 1 - conj rho}.

FINDING S3-B (MINOR, attribution). Lines 723-728: "What we add here is only that it survives the passage from zeta to a single L(s,chi) under the composite involution rho -> 1 - conj(rho)." Both arXiv versions state this in the proof of Theorem B: "The functional equation still pairs rho <-> 1 - conj(rho)" (v1 line 836, v2 line 833 of the pdftotext). Fix: "as [AF26, proof of Thm. B] notes".

### 2.2 Lemma 3.2, rank-trace (lines 730-903)

Step 1 (general c). Verified line by line: Q = Q_+ - Q_- with Q_+Q_- = 0 kills the cross term; tr(P Q_+) >= 0; von Neumann's trace inequality needs no hypothesis beyond square matrices and, for PSD P, Q_-, pairs the decreasingly ordered eigenvalues, giving sum_i (p_i - n_i)^2; x^2 >= cx - c^2/4 on i <= r, (p_i - n_i)^2 = n_i^2 on i > r (p_i = 0 there), -c n_i >= -2c n_i and n_i^2 >= 0 >= -2c n_i; x^2 >= 2cx - c^2 on the <= b positive eigenvalues of Q_+. Sum: ||P+Q||^2 >= c tr P - c^2 r/4 + 2c tr Q - c^2 b. Equality case P = (c/2) Pi_1, Q = c Pi_2, Pi_1 perp Pi_2: LHS = rc^2/4 + bc^2 = RHS. Correct. The c = 2 case is AF26 (3.1) verbatim.

FINDING S3-C (MINOR, citation). Lines 760-763 and the closing notes (lines 3714-3716) attribute the general-c form to [paper, Lemma 3.2] "(v1 only in this form)". The two PDFs available to me (arXiv v1 and v2) both state Lemma 3.2 at c = 2 only, with the equality case P = Pi_1, Q = 2 Pi_2 (v1 line 328-331, v2 line 326-329); "v1" in the article means the unreleased source preprint, which a reader cannot consult. Since the article proves the general-c form in full, fix by owning it: "The c = 2 case is [AF26, (3.1)]; the general-c form below is proved here."

Step 2. P_1 >= 0, rank <= s_1, tr P_1 <= s_1 by Lemma 2.1 of AF26 (sum over k in Z of hat-phi(tau - tau_k)^2 = L ||phi||_2^2 = aL^2 at real tau; the Poisson proof needs only that hat-phi(z - s) hat-phi(z' - s) decays, which the Gevrey window gives, and that the convolution phi_z * phi_{z'} is supported in [-L, L] and continuous, so only the m = 0 dual-lattice term survives); truncation drops squares of real numbers. Q' = hat A - P_1 is the pull-back of the remaining blocks under the same linear map, so n_+(Q') <= s_2 + p by inertia under pull-back. Correct.

FINDING S3-D (MINOR). Line 827-828, "Sylvester's law together with the pull-back bound of Lemma 3.1": the article's Lemma 3.1 states no pull-back bound; the bound n_+(A^* Q_0 A) <= n_+(Q_0) is AF26's Lemma 3.1 (inertia under pull-back). Fix: cite it, or add the two-line proof (if Q_0 o A is positive definite on U then A|_U is injective).

FINDING S3-E (MINOR, sign convention; combine with S1-A). Line 220 defines f_k = phi(u) e^{-i tau_k u}; Step 2 uses u_rho = (hat-phi(gamma_rho - tau_k))_k (line 809) and Lemma 3.4 the same. With the only convention in sight (AF26 (1.7), hat f(xi) = int f(u) e^{-iu xi} du, the article never states one) one has hat f_k(xi) = hat-phi(xi + tau_k), which probes zeros of L(s,chi) near -tau_k, i.e. the window (-2T, -T]; that is (T, 2T] for L(s, conj chi). The family average is conjugation-closed, so the theorem is unaffected, but every per-character statement of Section 3 has the wrong window under the printed convention. Fix: f_k = phi(u) e^{+i tau_k u} (AF26's alpha_k modulation), or state hat f(xi) = int f(u) e^{+iu xi} du.

Step 3. With c = 2, r = s_1, b = s_2 + p: ||hat A||^2 >= 2 tr P_1 - s_1 + 4(tr hat A - tr P_1) - 4(s_2 + p) = 4 tr hat A - 2 tr P_1 - s_1 - 4s_2 - 4p >= 4 tr hat A - 3s_1 - 4s_2 - 4p (using -2 tr P_1 >= -2 s_1). Then 3s_1 + 4s_2 + 4p <= s_1 + 2 N_chi(I') from N_chi(I') >= s_1 + 2s_2 + 2p. Correct; the distinct-zero regrouping 3s_1 + 4s_2 + 4p = 2(s_1+s_2+p) + (s_1+2s_2+2p) is AF26's Theorem A(ii) step (v2 line 813-816). The distinct-zero variant needs "distinct zeros" = s_1 + s_2 + p, again finding S3-A.

Step 4. |tr hat E| <= ||hat E||_1 <= theta_0; ||hat A||^2 - ||hat G||^2 = -2<hat G, hat E> + ||hat E||^2 gives the polarization bound with ||hat E||_F <= ||hat E||_1; Cauchy-Schwarz in the family average against avg ||hat G_chi||_F^2 = O(Tl) (the prime-side second moment, Sections 4/6, assumed). No cycle: the second moment of the FULL Gram matrix hat G_chi is computed on the prime side through the explicit formula and uses neither this lemma nor the tail split; the certificate is proved for hat A and transferred. Correct. The return from I' to I costs N_chi(I' \ I) << D_0 log(qT) per character (Riemann-von Mangoldt on two intervals of length D_0 >= 1). Correct.

Step 1's closing sentence (lines 796-799), "an on-line zero of multiplicity m_rho contributes eigenvalue m_rho": in the truncated lattice it contributes a rank-one block of trace <= m_rho, not an eigenvalue m_rho. TASTE.

### 2.3 Lemma 3.3, Gevrey strip bound (lines 905-940), with Appendix A.1-A.4 (lines 2381-2412)

What is proved. A.1: on |z - t| = t/2 one has Re z >= t/2, |z| <= 3t/2, so Re(1/z) >= 2/(9t) and |h(z)| <= e^{-2/(9t)}; Cauchy gives |h^{(k)}(t)| <= k! (2/t)^k e^{-2/(9t)}; the maximum of (2/t)^k e^{-2/(9t)} over t > 0 is at t = 2/(9k), value (9k)^k e^{-k} <= 9^k k!. So ||h^{(k)}||_inf <= (k!)^2 9^k. Verified; the scalar chain is exactly Lean's cauchy_envelope_bound (statement checked: k!(2/t)^k e^{-2/(9t)} <= (k!)^2 9^k for t > 0, k >= 1; no sorry in CauchyEnvelope.lean), and the two footnoted lemma names exist. The remark that the true supremum e^{-2/(3t)} would give base 3 is right. A.2: Leibniz on h(x)h(1-x) gives sum_j C(k,j)(j!)^2 9^j ((k-j)!)^2 9^{k-j} = 9^k k! sum_j j!(k-j)! <= (k+1)(k!)^2 9^k. Verified. A.4: for z = r - iy, integrating by parts k times against e^{-izu} leaves |e^{-izu}| <= e^{|y|L/2} on |u| <= L/2 and puts all derivatives on phi, so the strip factor multiplies the integration-by-parts bound (not the final |hat-phi(r)|, which is what line 936 literally says). Verified in that reading.

What is asserted. (i) The integration-by-parts "shape". Lemma 3.3 (line 929) writes "|hat-phi(r)| <= 2 ||rho_B^{(k)}|| (w|r|)^{-k} |r|^{-1}-shape"; A.3 (line 2399) writes "2 w ||rho_B^{(k)}|| (w|r|)^{-k} |r|^{-1}-shape" (a factor w apart from each other). The bound integration by parts actually gives is |hat-phi(r)| <= |r|^{-m} ||phi^{(m)}||_1 = 2w (w|r|)^{-m} ||rho_B^{(m)}||_{L^1(0,1)} for every m >= 1 (the ramp's derivatives all vanish at its ends), i.e. with m = k+1: 2 |r|^{-1} (w|r|)^{-k} ||rho_B^{(k+1)}||. Both printed shapes carry ||rho_B^{(k)}|| where ||rho_B^{(k+1)}|| belongs. (ii) The optimization and the rounding of k are not in the article; they are in Lean: gevrey_optimize (GevreyOptimize.lean line 150, no sorry) proves for x >= 1 the existence of k >= 1 with (k+1)(k!)^2 9^k / x^k <= e^{9/2} (1+x) e^{-(2/3) sqrt x}, with k = floor(sqrt x / 3) + 1, and its docstring states the correct chain (the (k+1)-fold bound with A.2's (k+1)(k!)^2 9^k). Chaining (i)-(ii) with x = w|r| gives |hat-phi(r)| <= 2 I_b^{-1} |r|^{-1} e^{9/2} (1 + w|r|) e^{-(2/3) sqrt(w|r|)}, which is the lemma. For w|r| < 1 the m = 1 bound 2/|r| suffices since e^{9/2}(1+x)e^{-(2/3)sqrt x} >= 79 > I_b. So the stated bound is TRUE. Independent numerical check (scratchpad a3_check.py): max over x in (0.001, 2e5] of log[min_k (k+1)(k!)^2 (9/x)^k / ((1+x) e^{-(2/3)sqrt x})] = 0.12, so the constant e^{9/2} is conservative by e^{4.38} = 80.

FINDING S3-F (MINOR). Lines 929-931 and 2398-2401: the two "-shape" displays disagree with each other by a factor w and both misstate the derivative order (||rho_B^{(k)}|| for ||rho_B^{(k+1)}||); the exponent-2/3 optimization and the rounding of k are asserted in the article and proved only in Lean, which the footnote at line 918 cites as "(A.1, A.5)" without naming gevrey_optimize. Fix: replace both shapes by the exact "|hat-phi(r)| <= 2 |r|^{-1} (w|r|)^{-k} ||rho_B^{(k+1)}||_inf for every k >= 0", then "with A.2, min over k >= 1 of (k+1)(k!)^2 (9/x)^k <= e^{9/2}(1+x) e^{-(2/3)sqrt x} for x >= 1 (Lean: gevrey_optimize, k = floor(sqrt x/3)+1)", and note that the constant has a factor ~80 of room. The constant C_rho = 2e^{9/2}/I_b <= 2.6e4 is right (2.561e4).

### 2.4 Lemma 3.4, tail (lines 942-1106)

Step 1: ||u u^T||_1 = ||u||_2^2 for complex u (u u^T = u (conj u)^*, one singular value ||u|| ||conj u||); triangle inequality in the trace norm; a >= 1 - 2w/L >= 1/2 at w = 1, L >= 4 (condition A3, as Table 1 says). Correct; the proof yields L^{-1} where the statement has L (lines 973-975 say so; deliberate). Step 2: y = beta - 1/2 in (-1/2, 1/2), gamma_rho = gamma - iy, e^{L|y|} <= X^{1/2}; (1+wr)^2 r^{-2} <= (1+w)^2 for r >= 1. Correct. Step 3: (log F)' = -2/(r(1+wr)) - c sqrt(w/r) < 0; all |gamma - tau_k| >= D on one side of gamma with spacing h; F(D)/F(D+1) <= (1+1/D)^2 e^{c sqrt w} <= 4e^{2/3} = 7.79 <= 8 (sqrt(D+1) - sqrt D <= 1/2); h^{-1} >= 1/pi needs L >= 2; the exact evaluation int_D^inf e^{-2c sqrt(wr)} dr = w^{-1}(sqrt(wD)/c + 1/(2c^2)) e^{-2c sqrt(wD)} is right (r = s^2/w); g decreasing for D > 9/(16w). All correct. Step 4: three blocks, each one unit interval per shell, so 3A_0 log(q(2T+t+3)) suffices and the printed 4A_0 is a safe overcount (harmless). The chi <-> conj(chi) reflection: rho -> conj(rho) maps zeros of L(s,chi) to zeros of L(s, conj chi) with multiplicity (L(conj s, conj chi) = conj L(s, chi)), sends gamma <= 0 to -gamma >= 0, and A_0 is uniform over chi mod q; legitimate. The split at j = T: for j <= T, 2T + D_0 + j + 3 <= 4T once T >= 4 and D_0 <= T/4, so the log is <= 2 log(qT) (needs qT >= 4); for j > T, log(5qj) <= log(qT) + log(5j/T) <= log(qT) + sqrt j holds for T >= 3; sqrt j g(D_0 + j) <= u e^{-2c sqrt(wu)} at u = D_0 + j; the sum over u > D_0 + T is << (D_0+T)^{3/2} e^{-2c sqrt(w(D_0+T))} (the integrand decreases for u > 9/4); sqrt(D_0+T) - sqrt(D_0) >= (1/2) sqrt(D_0+T) iff 3 D_0 <= T; then (D_0+T)^{3/2} e^{-c sqrt(w(D_0+T))} << 1 and e^{-c sqrt(w(D_0+T))} <= e^{-2c sqrt(wD_0)} iff D_0 + T >= 4 D_0. Main block: sum_{j>=0} g(D_0+j) <= g(D_0) + (2/w^{3/2}) int_{sqrt(wD_0)}^inf s^2 e^{-2cs} ds << (D_0/(c sqrt w)) e^{-2c sqrt(wD_0)}. All correct; the polynomial factor D_0 = sqrt(D_0) (Step 3) x sqrt(D_0) (Step 4) as the footnote says.

Every use of the hypothesis 1 <= D_0 <= T/4 accounted for: D_0 >= 1 in Step 3 (F(D)/F(D+1) and g decreasing) and Step 4 (u > 9/4); D_0 <= T/4 in the j <= T block (the constant 2) and in the j > T block (3 D_0 <= T and 4 D_0 <= D_0 + T). Gate (a) of the T-range audit holds for this lemma: T enters through log(qT) <= l + log(2 pi), the ratio D_0/T and the internal split at j = T only.

FINDING S3-G (MINOR, wording). Lines 1046-1048: "Here, and only here, the argument uses the hypothesis D_0 <= T/4 ... without which the block j <= T is not controlled." The j > T block uses it too (lines 1064-1067, explicitly "which under D_0 <= T/4 is ..."), and the j <= T block would be controlled by any D_0 <= cT with a different constant. Fix: "The hypothesis is used twice: here, for the constant 2, and in the j > T block below, for sqrt(D_0+T) >= 2 sqrt(D_0)."

FINDING S3-H (MINOR). Line 945, the density hypothesis "for all t, chi": N_chi(t+1) - N_chi(t) is used only for t >= 0 (the gamma <= 0 block goes through conj chi); and lines 1081-1083 cite "repository draft, Appendix B.4, citing Montgomery-Vaughan Thm. 14.5 and Iwaniec-Kowalski Thm. 5.24" for a textbook fact. Fix: "for all t >= 0 and all chi mod q" and cite the textbooks directly.

### 2.5 Corollary 3.5 (lines 1108-1168)

Exponent bookkeeping: 2c sqrt(D_0) = (4/3)(3 lambda/8)(1 + eps_0/4) l = (lambda/2)(1 + eps_0/4) l; X^{1/2} = e^{lambda l/2}; product e^{-lambda eps_0 l/8} = (qT/2pi)^{-lambda eps_0/8}. Correct. Prefactor C^2 L D_0 log(qT) << l^4. Correct. lambda >= 8/9 iff LL >= 9 iff q >= e^{e^9} = 10^{3519.1} (recomputed). lambda >= 1/2 for q >= e^{e^2} = 1618.2 > 1617. D_0 >= 1 once l >= 16/3 (at lambda >= 1/2). D_0 l = o(Tl) iff l^2 = o(T). All correct.

FINDING S3-I (MINOR). Lines 1145-1150: "theta_0 < 1 ... written out with the constant restored it is exactly condition A7". theta_0 is defined (line 1113) as the right-hand side "with its absolute implied constant restored", and Lemma 3.4's << hides A_0 and the constants of Steps 3-4 (about 10^2 A_0 in all); A7 carries none of them. Section 1 (lines 322-325) already says the table is a boundary audit, not an effective threshold; Corollary 3.5 should not say "exactly". Fix: "is condition A7 up to the absolute constant of Lemma 3.4, which the lemma's lossy L (the proof gives L^{-1}) over-compensates by L^2 at the roots."

## 3. Appendix A (lines 2378-2451) and Appendix C (lines 3082-3236)

### 3.1 Appendix A

A.1-A.4 are checked inequality by inequality in 2.3 above (A.1 Cauchy envelope and its Lean chain: correct; A.2 Leibniz: correct; A.3: the final bound true, the intermediate shape misstated, the optimization in Lean only — finding S3-F; A.4 strip: correct as the integration-by-parts reading). Two further points.

A.1, line 2394-2395: "The exact P_k-recursion (script gevrey_constants.py) shows the final bound holds with margin >= 16x for k <= 16" — a repository script; not verifiable here, and not consumed by the proof. TASTE.

A.5 against the footnotes of my half. Lemma 3.3's footnote (line 918) says "the scalar chain behind this bound is formalized in Lean (A.1, A.5); the Cauchy estimate itself is not": true and correctly scoped (cauchy_envelope_bound is the scalar chain; the analytic Cauchy step is prose). A.1's two footnotes name pow_mul_exp_neg_le, cauchy_envelope_bound, pow_self_le_exp_mul_factorial: all three exist in CauchyEnvelope.lean (lines 48, 88, 26). A.5's "GevreyOptimize (the optimisation step of A.3)": true (gevrey_optimize, gevrey_optimize_factorial, gevrey_optimize_weighted; the first is the one the chain needs). A.5's "163 theorem declarations ... 162 closed; one intentional sorry": the one sorry is right (FamilyTheorem.lean line 372; the other two occurrences of the word are in comments). A line count of declarations opening with theorem/lemma in the fourteen own files gives 165 (HeightAxis 28 against A.5's 27).

FINDING SA-A (MINOR). Line 2414, "163 theorem declarations" and line 2421 "27 of them (HeightAxis)": a plain count of `theorem`/`lemma` declarations gives 165 and 28. Fix: state the counting rule (e.g. exclude private lemmas) or correct the numbers; the number appears again in the front matter (line 55).

### 3.2 Appendix C, Theorem HLS

Step 1. With hat g(t) = int g(x) e^{ixt} dx, hat G_chi(t) = sum_n c_n e^{i nu_n t} (2 sin ht)/t = F_chi(-t) 2h sinc(ht); Plancherel with 2 pi; sinc^2 decreasing on [0, pi]; hT_0 <= pi; the symmetric interval gives int |F(-t)|^2 = int |F(t)|^2. (C.1) with pi/(2h^2 sinc^2(hT_0)) is right. Step 2. N_x <= e^x 2 sinh h + 1 and, since e^{x-h} <= 2X on a window meeting (X, 2X], e^x 2 sinh h <= 2X(e^{2h} - 1). Gauss sums: chi(n) tau(conj chi) = sum_a conj chi(a) e(an/k) for all n (primitive chi), |tau|^2 = k, orthogonality over all characters mod k bounds the primitive sum, giving sum^* (k/phi(k)) |sum b_n chi(n)|^2 <= sum_{(a,k)=1} |S(a/k)|^2. Farey spacing 1/(kk') >= K^{-2}. Selberg's N - 1 + delta^{-1} form (Montgomery BAMS 1978 Thm 3; IK Thm 7.7) with N = N_x. (C.2) right. Step 3. int_R sum_{|log n - x| <= h} |a_n|^2 dx = 2h sum |a_n|^2; the collected bound pi/(h sinc^2(hT_0)) (K^2 + 2X(e^{2h}-1)); h = 1/(5T_0).
Constants recomputed: K^2-coefficient pi(1/5)/sin^2(1/5) T_0 = 15.9191 T_0; X-coefficient 2 pi (1/5)(e^{2/5}-1)/sin^2(1/5) = 15.6588 (article: 15.6589; rounding), using T_0(e^{2/(5T_0)} - 1) <= e^{2/5} - 1 for T_0 >= 1 (u -> (e^{cu}-1)/u increasing). Both < 16. Remark (i): the optimum of max(pi u/sin^2 u, 2 pi u (e^{2u}-1)/sin^2 u) is 15.7103 at u = 0.202733 (recomputed, agrees). Remark (iv): with N + delta^{-1} the derived bound is 15.9191 (K^2 + 1) T_0 + 15.6588 X, which exceeds 16(K^2 T_0 + X) for X small exactly when 15.9191(K^2+1) > 16K^2, i.e. K^2 < 196.8, K <= 14 (recomputed: K = 14 gives 3136.06 > 3136, K = 15 gives 3597.7 < 3600). Instantiation: 16((2 kappa)^2 (2T) + X) = 16(8 kappa^2 T + X) = 128 kappa^2 T + 16X; the dyadic sums 128 kappa T -> 256 K T and 16X/kappa -> 32X/kappa_+ are geometric; correct.

FINDING SC-A (MINOR, wording). Line 3208-3210, remark (iv): "with the weaker N + delta^{-1} the bound fails for K <= 14". What fails is the derivation of the constant 16 (the derived constant is 15.9191(1 + K^{-2}) > 16 for K <= 14 when X << T_0), not the inequality, which is not shown false. Fix: "the derivation gives a K^2 T_0-coefficient 15.9191(1 + K^{-2}), above 16 for K <= 14".

TASTE: the theorem's "k = 1 contributing the trivial character" is consistent with the Gauss-sum step (tau = 1); "the sign of the exponent is immaterial" is right. Appendix C is consumed only by Section 7 (Theorem 7.x, referee A2's half), so its use-site claims (kappa, K_1, tau-twist, RS62 Thm 15 with C_0 <= 2) are not adjudicated here.

## 4. Imports from AF26 used in my half

The two PDFs (arXiv v1, title page August 17; v2, August 21) carry identical numbering for every item below; the article's "v1" labels (Lemma 2.2 = Poisson, Prop. 4.2 = tail, Prop. 4.4, general-c Lemma 3.2, (4.5), Remark 7.2(iii), App. B.1) belong to the unreleased source preprint [paper], which I could not open; the closing notes (lines 3711-3735) map them. Verified against the arXiv PDFs:

- Lemma 2.1 (Poisson-Gabor identity): v1 line 269, v2 line 269. The article uses the z = z' real case, sum_{k in Z} hat-phi(tau - tau_k)^2 = L ||phi||_2^2 = aL^2, and the truncation remark. Archimedean and character-free; the only window-dependent input (decay of hat-phi(z - s) hat-phi(z' - s) in s, and supp(phi * phi) in [-L, L]) holds for the Gevrey window. Justified.
- Lemma 3.2 / (3.1): v1 line 328, v2 line 326, c = 2 only in both (finding S3-C). Pure matrix algebra; the article proves the general-c form. Justified.
- Proposition 4.1 (block structure): v1 line 356, v2 line 354, stated for zeta with "rank P <= N_0^*(I')", "tr P <= N_0(I')", "n_+(Q) <= (1/2) #off"; the Theorem B proof (v1 line 836, v2 line 833) records that the functional equation still pairs rho <-> 1 - conj(rho) for L(s, chi). The article's per-character Lemma 3.1 is this, with s_1 + s_2 for N_0^* (finding S3-A on the definition of s_2, S3-B on the attribution). Justified.
- Proposition 4.3 (tail): v1 line 406, v2 line 404, with the C^2 envelope (2.8) and D_0 = sqrt T, ||E||_1 <<_chi T^{-1/2} (chi there is AF26's cutoff, not a character). The article replaces the envelope and D_0 and adds the conductor-uniform density and the conj(chi) reflection; it does not import the proposition's conclusion, only its scheme. Justified.
- The section 7.2 ceiling 0.6819: v2 line 946 ("below 0.6819"); v1 has "approximately 0.682" (line 65). The article consumes it only at line 3556 (Appendix D), which is outside both referees' halves; it is not used in Sections 1, 3, A or C.
- Theorem A's constants: v1 line 15, v2 line 49 print 0.67250... and 0.83625...; the article's 0.6725007... and 0.8362503... (line 304-305) are 2 - m^*(1) and (3 - m^*(1))/2 with m^*(1) = (cot theta + theta)/sqrt 2, theta = 1/sqrt 2, recomputed as 0.6725007 and 0.83625035. Consistent (the article carries more digits than the source, from its own Appendix D).

## 5. TASTE (register only)

1. Line 570: "with implied constant uniform in the weight" — the aggregation inequality is exact.
2. Lines 796-799: "contributes eigenvalue m_rho" — a rank-one block of trace <= m_rho.
3. Line 993: "The tau_k lie in I" — tau_0 = T is not in (T, 2T].
4. Line 945: "for all t" in the density hypothesis; only t >= 0 is used.
5. Line 1113: "for every chi mod q" includes chi_0, which is outside the family.
6. Lines 2394-2395: the margin claim from a repository script is decoration in a proof appendix.
7. Line 3096, thmHLS: "any support inside [1, 2X] works verbatim" is right but belongs in the statement's hypothesis, not in a parenthesis.
8. Line 936: "multiplies the real-axis bound" should read "multiplies the integration-by-parts bound".

## 6. Verdict on Sections 1, 3, Appendices A and C

No FATAL finding. One SERIOUS finding (S1-A/S3-E): the central object G_chi — the bilinear form sum_rho m_rho u_rho u_rho^T, its Fourier convention and the support of phi — is never written down, and the printed modulation sign puts each character's window at (-2T, -T]; the family average survives, the per-character statements as printed do not. Everything else is MINOR: the explicit error display omits two positive terms and is false as written (S1-B); s_2 must mean multiplicity >= 2 or two steps of Section 3 are false (S3-A); Lemma 3.3's derivation misstates its intermediate shape and outsources the optimization to Lean without saying so (S3-F), though the bound itself is true with a factor 80 of room; the T-range uniformity is asserted on a repository audit (S1-D); citation and wording items (S3-B, S3-C, S3-D, S3-G, S3-H, S3-I, SA-A, SC-A). The rank-trace certificate, the tail lemma with its two adaptations, Corollary 3.5's exponent bookkeeping, the Gevrey constants and the hybrid large sieve constant all check, and every numerical claim of Section 1 and Appendix C was recomputed and agrees.

Counts: FATAL 0; SERIOUS 1 (S1-A, with S3-E folded in); MINOR 13 (S1-B, S1-C, S1-D, S3-A, S3-B, S3-C, S3-D, S3-F, S3-G, S3-H, S3-I, SA-A, SC-A); TASTE 8.
