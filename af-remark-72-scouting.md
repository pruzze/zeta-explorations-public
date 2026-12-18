# Alpöge–Furman Remark 7.2 against Johns's proved statements: scouting note

PRIOR ART FOUND 16 November 2026, 07:50 (after the verification below, which checked correctness and not novelty): Claim A (8/125 at t = 2/5, R_w = 16π²/125) and the identification of Alpöge–Furman's 1.263… are in Di Ye, doi:10.5281/zenodo.24052963, deposited 8 November 2026 (Theorem 3.1, (6.2)); its (6.3) is the 16π⁴/750 = 8π⁴/375 of C4, and its (6.4) proves the π⁴/48 that C4 marks conjectural. The list "New here" in the Verification section is therefore wrong on those two items; what was not found elsewhere is the conditional statement for the two families (rows 2, 3 and 5). Ye's section 7 computes other proportions in another model. Ye cites a preprint of O. D'Souza on the same family problem, not read here. See `extremal-note/README.md`.

STATUS: VERIFIED BY A HOSTILE READER on 16 November 2026 (see "Verification" at the end), conditional on written, unformalised proofs in Johns's paper. Agent-produced. Not cited in the article. Four sentences of the first draft were corrected after the verification and are marked.

16 November 2026. Scripts and logs: `af-remark-72/`. Sources read:
AF = arXiv:2608.13637v2 (`external-review/alpoge-furman-2608.13637v2.pdf`);
J = N. Johns, doi:10.5281/zenodo.23070759, TeX source at commit `42c1fda`
(`paper/main.tex`, `paper/lemmas/*.tex`) and the PDF
`external-review/johns-dirichlet-critical-zeros-42c1fda.pdf`. Johns's
ancillary scripts were read, not executed. Pointers of the form
"J main.tex:741" are line numbers in the TeX source; "J p. 26" is a PDF page.

Rigor labels used below: [J] stated with proof in Johns (written proof,
AI-produced, not formalised unless said); [HERE] proved in this note;
[EXACT] exact rational or outward-rounded interval computation;
[FLOAT] floating point; [CONJ] conjectural or heuristic.

Notation. E = prod_p (1 - p^-2 - p^-3), C_G = 6/(pi^2 E),
w0(u) = (1-u)^2 on (0,1], w_eta = w0 * 1_[eta,1],
J(eta) = int_0^eta u(1-u)^2 du = eta^2/2 - 2 eta^3/3 + eta^4/4,
F_C(a) = a on [0,1] and C on (1,2],
p(beta; F) = 2 - inf { int f^2 + iint f(x) f(y) F(|x-y|) : f >= 0 even, supp f in [-beta/2, beta/2], int f = 1 },
p(C) = p(2; F_C).

## A. Alpöge–Furman, Remark 7.2

AF pp. 14–15, in full as far as it bears on the question:

> "Summing the chain (1.2) over primitive χ mod q, q ≤ Q, with smooth
> modulus weights (1 − q/Q)^2, the Montgomery–Vaughan diagonal bound of
> Proposition 5.4 may be replaced by a weighted large-sieve inequality
> whose constant, for this weight, is 1.263... times the number of
> harmonics (in place of Q^2), valid for X ≤ Q^{2−ε}: the extremal
> configuration for the sharp cut-off is the single Farey spoke
> {1/q}_{q≤Q} near 1/Q, and a weight vanishing at q = Q removes it. The
> effect is to raise the admissible bandwidth (the parameter λ of
> Remark 6.1) to 3/2, and with a Gevrey taper in §2.2 in place of the
> C^2 ramp (so that the analogue of Proposition 4.3 holds for T a power
> of log Q), the resulting family-average proportions are ≥ 0.811 simple
> and on the line and ≥ 0.905 distinct, unconditionally. The weighted
> constant is the sharp form of the Kδ principle of Davenport and Wolke
> [Wol71] for Farey points [...]; we are not aware of it in the
> literature with an explicit constant. We record only the outcomes; the
> details follow the template of §§2–6 with the indicated substitutions
> and are omitted. This has been checked by independent derivations but
> is not included in the Lean formalisation of Appendix A."

The introduction repeats the two numbers (AF p. 3). What the remark fixes:
primitive χ mod q, q ≤ Q; weight (1 − q/Q)^2 per character, no factor
q/φ(q) written; height T a power of log Q; bandwidth 3/2 in the sense of
AF Remark 6.1 (p. 12: L = λ·log-conductor, X = e^L); 0.811 for simple
zeros on the critical line, 0.905 for distinct zeros (0.905 is the floor
of (1 + 0.811)/2 = 0.9055). What it does not fix: the normalisation of
the "family average", what "harmonics" counts (Farey fractions or
characters), the majorant used on (1, 3/2), the window, and whether the
count is over (T, 2T]. No proof is given.

## B. Johns: statements that take a weight as input

**Family and weights.** J Definition 2.1 (main.tex:294, p. 11): w is
admissible if w : (0,1] → [0,∞) has bounded variation, supp w ⊂ [η, 1]
for some η ∈ (0, 1/2), and int_0^1 u w > 0. The character weight is
ω_χ = w(q/Q) q/φ(q) (J (1.1), main.tex:64); the family is the primitive
χ mod q with w(q/Q) > 0. Proportions are ratios of weighted totals
N^s_0/N, zeros with T < γ ≤ 2T counted with multiplicity, (log Q)^{a_0} ≤ T
≤ (log Q)^{A_0} (main.tex:73–77).

**B1. Conditional form.** J Hypothesis 5.15 LS(C) (main.tex:737, p. 26):
Λ_mult(K) ≤ (C + o(1)) H uniformly in K ≤ Q^{2−ε}, where Λ_mult(K) is the
largest eigenvalue of the family form on K consecutive integers and
H = Σ_χ ω_χ. J Theorem 5.16 (main.tex:741, proof 822–828, pp. 26, 44):
for admissible w, LS(C) implies liminf_Q inf_T N^s_0/N ≥ p(C), the same
for N^*_0, and liminf inf N_d/N ≥ (1 + p(C))/2. The convention (1+p)/2
for distinct zeros comes from the per-character inequality
N_{d,χ} ≥ (M_χ − N_χ)/2 (J Proposition 3.3, main.tex:438–443). [J]

**B2. Gauss route.** J Lemma 6.7 (lemma-A.tex:252): x*Δx ≤
Σ_q w(q/Q) Σ*_{b mod q} |S_x(b/q)|^2; the factor q/φ(q) in ω is what
makes the additive weights equal to w(q/Q). J Lemma 6.5
(lemma-A.tex:204, p. 30): for admissible w and K ≤ Q^{2−ε}, the additive
form is ≤ (R_w + o(1)) W ||x||^2, with W = Σ_q w(q/Q) φ(q) and
(lemma-A.tex:46–53)

    P_w(t) = (t^2/c_w) Σ_{k≥1} φ(k) w(kt),  c_w = (6/π^2) int_0^1 u w,  R_w = ess sup_{t>0} P_w(t).

J Lemma 6.1 (lemma-A.tex:58): W/H → C_G. J Corollary 6.8
(lemma-A.tex:267, p. 31): LS(C_G R_w) holds for every admissible w.
J Theorem 1.2, second sentence (main.tex:101–105, p. 3): "for every
admissible w, liminf_{Q→∞} inf_T N^s_0/N ≥ p(C_G R_w)". [J; not
formalised (main.tex:247)]

Hypotheses against w0: w_eta is admissible for every η ∈ (0, 1/2)
(variation 2(1−η)^2, int u w_eta = 1/12 − J(η) > 0). w0 itself is not
(its support is not contained in any [η, 1]). So B1–B2 apply to w_eta
with η fixed before Q → ∞, in the order of limits of J §2.3
(main.tex:316). No smoothness or monotonicity is required.

**B3. Toeplitz route.** J §6.2 keeps "w of bounded variation, supp w ⊂
[η, 1]" (lemma-toeplitz-C.tex:39). Definition 6.18 (l. 166), Lemma 6.20
(l. 241), Propositions 6.21 (l. 306), 6.23 (l. 354) and 6.24 (l. 423) are
stated for such w; Lemma 6.22 (l. 327, C_T^+ → 1) only for
u^2 w(u) = h(log 1/u) with h quasi-concave and I_w → ∞, i.e. log-wide
weights. For w_eta the constant C_T^+(w_eta) is a fixed number ≥
C_T(w_eta) (computed in C3), not close to 1. The statement
"liminf ≥ p(C_T^+(w)) for every admissible w" is not displayed as a
theorem; it is what the proofs of Theorems 1.1 and 1.3 give
(main.tex:832, 838) before the weight is specialised.

**B4. Classical route.** J Theorem 1.4(c) (main.tex:139): C_cl(w) =
w_max/(E I_w). For w_eta this is 12/E ≈ 25; of no use here.

**B5. Polynomial height.** J Theorem 1.4(b) (main.tex:138), Theorem 9.20
(polyheight.tex:428): for admissible w and (log Q)^{a_0} ≤ T ≤ Q^{κ_1},
the bound is p(β_T; F_{C_G R_w}), β_T = log(Q^2 T)/log(QT). J Lemma 9.21
(polyheight.tex:442): p(β; F) is nondecreasing in β. [J]

**B6. Johns §8.6** (main.tex:865–866, p. 46) on AF Remark 7.2: "for the
weight (1−q/Q)^2 per primitive character (without the factor q/φ(q) of
(1.1)), the analogue of the signed Toeplitz constant C_T(w) = sup_{S,t}
R_S of Definition 6.18 is ≈ 2.03 (Table 7), and Theorem 5.16 with
C = 2.03 would give p(2.03) ≈ 0.805. Both are floating-point values, not
certified (2.03 is not a value of C_T^+, and no matching lower bound is
proved) [...] They refer to bandwidth 2 and to our normalisations,
whereas the figure of [AF] refers to bandwidth 3/2, so the two are not
directly comparable". So "differently normalised" covers three things:
(a) the 0.805 is for A(q) ≡ 1 in place of q/φ(q), a family to which no
theorem of the paper applies as stated; (b) bandwidth 2 against 3/2;
(c) 2.03 is a multiplicative constant relative to the number of
primitive characters, 1.263 an additive constant relative to the number
of Farey fractions (C1 below).

§8.6 does not mention that the paper's own Table 5 (constants.tex:71,
p. 69) has a row for (1−u)^2 in his normalisation: R_w = 1.2633,
C_w = 1.603, p(C_w) ≥ 0.841248, with R_w labelled COMPUTED "from
independent computations that are not included" (constants.tex:76–77)
and the p-value an exact rational evaluation at C = 1.603
(`anc/certify.log` l. 11). Table 7 (constants.tex:121–123) has
sup_{S,t} R_S = 1.5653 for (1−u)^2 q/φ(q) and 2.028 for (1−u)^2 with
A ≡ 1, both floating point. Appendix A (main.tex:912) reports that at
Q = 1000–3000 "the additive top eigenvalue reproduces R_w = 1.2633".

## C. The constants

**C1. R_w for the Alpöge–Furman weight.** [HERE + EXACT]

Claim A. sup_{t>0} t^2 Σ_{k<1/t} φ(k)(1 − kt)^2 = 8/125, attained only at
t = 2/5. Since c_{w0} = 1/(2π^2), R_{w0} = 16π^2/125 = 1.2633093...

Proof. For t ∈ [1/(n+1), 1/n] the function is g_n(t) = t^2(A − 2Bt + Ct^2),
A = Σ_{k≤n} φ(k), B = Σ kφ(k), C = Σ k^2 φ(k). Its maximum on the interval
is at an end point or at a root of 2Ct^2 − 3Bt + A, where g_n = t^2(A − Bt)/2.
For n = 2: g_2(t) − 8/125 = (t − 2/5)^2 (5t^2 − 2t − 2/5) ≤ 0 on [1/3, 1/2],
with equality only at 2/5. For 1 ≤ n ≤ 2000, n ≠ 2, exact rational
arithmetic gives g_n < 8/125 on the interval (largest value 1/16, at
t = 1/2). For x = 1/t ≥ 200: Σ_{k≤x} φ(k)(1−k/x)^2 = (2/x) int_0^x Φ(y)(1−y/x) dy
with Φ(y) = Σ_{k≤y} φ(k) = 3y^2/π^2 + r(y), |r(y)| ≤ y(13/8 + (log y)/2)
for y ≥ 1 (from Φ(y) = Σ_{d≤y} μ(d) T(⌊y/d⌋), T(m) = m(m+1)/2,
|T(⌊z⌋) − z^2/2| ≤ z/2 + 1/8, Σ_{d>y} d^-2 ≤ 2/y) and |r(y)| ≤ 3y^2/π^2 for
y < 1; hence |P_{w0}(1/x) − 1| ≤ 4/x^3 + (2π^2/3)(13/8 + (log x)/2)/x
≤ 0.1407 at x = 200, decreasing beyond. `rw_certify.py`, `rw_certify.log`. ∎

Claim B. For 0 < η ≤ 2/5, R_{w_eta} = (16π^2/125)/(1 − 12 J(η)).

Proof. c_{w_eta} = c_{w0}(1 − 12J(η)) and w_eta ≤ w0, so P_{w_eta} ≤
P_{w0}/(1 − 12J) pointwise; at t = 2/5 only k = 1, 2 contribute, kt ≥ η,
and P_{w_eta} is continuous there. ∎

So Johns's tabulated 1.2633 is exact, and it is the number in AF's
remark: 1.263... = 16π^2/125. It is an additive constant: the largest
local density of the weighted Farey measure Σ_q (1−q/Q)^2 Σ*_b δ_{b/q}
relative to its mass W. AF's own description ("sharp form of the Kδ
principle [...] for Farey points") agrees with this reading. With
Claim A, J Lemma 6.5 is a proof of AF's large-sieve sentence for w_eta
(and for w0 after adding the moduli q < ηQ by the classical large sieve,
which costs O(η^2) in the constant), if "harmonics" means Farey
fractions. [FLOAT] check: the Rayleigh quotient of the additive form at
x_n = sin^2(πn/K) e(nθ), θ = 1/(tQ), t = 2/5, is 1.2633 at Q = 2000 and 4000
(`rayleigh_float.log`).

**C2. The multiplicative constant in Johns's normalisation.** [EXACT]

C_G R_{w0} = 96/(125 E). With E ∈ [0.479145339889, 0.479145344681]
(product over p ≤ 10^8 in integer arithmetic with directed rounding,
tail ≥ 1 − 1/P − 1/(2P^2); agrees with J Table 4),

    C_0 := C_G R_{w0} ∈ [1.6028539325, 1.6028539487],   C_G ≤ 1.2687739007,
    C_G R_{w_eta} = C_0/(1 − 12J(η)) ≤ 1.6028924 (η = 1/500), ≤ 1.6028636 (η = 10^-3).

Johns's table value 1.603 is an upper bound for η ≤ 1/500 and not for
η = 1/250 (1.6030071).

**C3. Toeplitz constants for w_eta.** C_T(w_eta) ≥ R_S(1/2) =
3/(4E(1 − 12J(η))) for every S, since only n = 1 contributes at t = 1/2
and f_S(1) = 1 [HERE]; 3/(4E) ≤ 1.5652871 [EXACT]; this is Johns's
1.5653. [FLOAT] (`toeplitz_float.py`, η = 0.01, the 64 sets S ⊂
{2,...,13}, about 6800 values of t ≥ η/40): sup_S sup_t (R_S + R^m) =
1.56621 = 3/(4E(1−12J)), attained at t = 1/2; R^m ≤ 0.044 and R^m = 0 for
t ≥ 0.133. So numerically C_T^+(w_eta) = C_T(w_eta) = 3/(4E(1−12J)); not
certified.

**C4. Weights without q/φ(q).** Let ω'_χ = w(q/Q), H' = Σ_q w(q/Q) φ*(q).
Since ω' ≤ ω termwise, the family form for ω' is ≤ that for ω, so
Λ'_mult(K) ≤ (C_G R_w + o(1)) H [J Cor. 6.8]; and H' = ζ(2)^-2 I_w Q^2 +
O(Q^{3/2}) by the proof of J Lemma 6.1 applied to φ*(q)/q = (1 * g')(q),
g'(p) = −2/p, g'(p^2) = 1/p^2 [HERE, routine]. Hence
Λ'_mult(K) ≤ ((π^2/6) R_w + o(1)) H', and for w0 the constant is
16π^4/750 ≤ 2.0780607 [EXACT]. The local density of the Gauss-transferred
measure Σ_q w(q/Q)(φ(q)/q) Σ*_b δ_{b/q} near rationals with primorial
denominator suggests the sharp value π^4/48 = 2.02936 (t = 1/2, S → all
primes), which is Johns's 2.028 [CONJ; not proved here or in J].

**C5. Is 1.263 a constant for the characters?** [FLOAT] No, at the
sizes tested. For x_n = sin^2(πn/K) e(nθ), θ = 1/v + 2/(vQ), K = 8vQ, the
Rayleigh quotient Σ_χ ω_χ |Σ x_n χ(n)|^2 / (H ||x||^2), computed from the
orthogonality relation (checked against explicit characters to 3·10^-15),
is

| Q | v | K | A = q/φ(q) | A ≡ 1 | additive, /W |
|---|---|---|---|---|---|
| 2000 | 1 | Q^1.27 | 0.751 | 0.753 | 1.233 |
| 2000 | 6 | Q^1.51 | 1.407 | 1.686 | 1.233 |
| 4000 | 6 | Q^1.47 | 1.408 | 1.689 | 1.233 |
| 2000 | 30 | Q^1.72 | 1.472 | 1.815 | 1.233 |
| 4000 | 30 (K = 4vQ) | Q^1.58 | 1.472 | 1.819 | 1.229 |

against the heuristic values (3/4)/prod_{p|v}(1 − p^-2 − p^-3) = 1.409,
1.480 and (3/4)/prod_{p|v}(1 − p^-2)^2 = 1.688, 1.831, and π^2/8 = 1.2337
for the additive form. K is a fixed multiple of Q, so K ≤ Q^{2−ε}
eventually. The multiplicative form normalised by the number of
characters exceeds 1.2633 in both normalisations; a statement
"Λ_mult(K) ≤ (1.263 + o(1)) H for K ≤ Q^{2−ε}" is not supported by these
finite-Q values, which cannot refute an o(1) statement (corrected
after verification). The limits over v would be 3/(4E) = 1.5653 and
π^4/48 = 2.0294 [CONJ].

## D. Proportions

Exact rational lower bounds for p(β; F_C) from explicit step functions,
400 cells, by `johns-assessment/scripts/pc_check.py` driven by
`af-remark-72/pcert.py` (`pcert_400.log`). The first row reproduces
`anc/certify.log`. Whether C is a valid constant for the family named is
the separate question of the last column.

| # | family and weight | C | β | simple, on line ≥ | distinct ≥ | status of the row |
|---|---|---|---|---|---|---|
| 1 | Johns Table 5 row, (1−q/Q)^2 q/φ(q) | 1.603 | 2 | 0.841248 | 0.920624 | [J] p exact; R_w was COMPUTED in J, proved in C1; valid for η ≤ 1/500 |
| 2 | (1−q/Q)^2 q/φ(q), q ∈ [ηQ, Q), η ≤ 1/500 | 1.6029 | 2 | 0.841260 | 0.920630 | [J] Thm 1.2 + [HERE] C1 + [EXACT] |
| 3 | (1−q/Q)^2 q/φ(q), all q < Q | 1.60286 | 2 | 0.841264 | 0.920632 | row 2 + Lemma N [HERE] |
| 4 | as row 3, bandwidth 3/2 (equivalently T ≤ Q by J Thm 1.4(b)) | 1.60286 | 3/2 | 0.823980 | 0.911990 | [J] + [EXACT]; weaker than row 3, shown for comparison |
| 5 | (1−q/Q)^2, no q/φ(q), all q < Q | — | 2 | 0.794203 | 0.897101 | row 3 + Proposition P [HERE] |
| 6 | (1−q/Q)^2, no q/φ(q) | 2.0781 | 2 | 0.801728 | 0.900864 | needs Lemma X (not proved); C from C4 |
| 7 | (1−q/Q)^2, no q/φ(q) | 2.0294 | 2 | 0.804829 | 0.902414 | needs Lemma X and the sharp constant of C4 [CONJ]; Johns's 0.805 |
| 8 | (1−q/Q)^2 q/φ(q), Toeplitz route | 1.5653 | 2 | 0.845541 | 0.922770 | p exact; C_T^+ ≤ 1.5653 is [FLOAT] only (C3) |
| 9 | if 1.2634 were a constant for the characters | 1.2634 | 3/2 | 0.846099 | 0.923049 | hypothetical; contradicted by C5 |
| — | AF Remark 7.2, announced | 1.263 | 3/2 | 0.811 | 0.905 | no proof |
| — | Johns §8.6 | 2.03 | 2 | ≈ 0.805 | — | floating point, A ≡ 1 |

The bandwidth is a parameter of the proof, not of the statement: rows
2–3 are statements about the same zeros as AF's remark (T < γ ≤ 2T,
T a power of log Q), and β = 2 is admissible in J Theorem 5.16.

[FLOAT, CONJ] Which computation gives 0.811? Among the 45 combinations
of majorant (F_C; a on [0,1] and C·a on (1, β], i.e. no flattening;
C·a throughout), constant (16π^2/125, 3/(4E), 96/(125E), π^4/48,
16π^4/750) and β ∈ {3/2, 7/4, 2}, with the discretised optimal window,
one lands in [0.8105, 0.8125): F(a) = a on [0,1], (96/(125E))·a on
(1, 3/2], which gives 0.8116 and (1+p)/2 = 0.9058
(`af_reconstruction_float.log`); quadratic, quartic and cosine windows
give 0.8114–0.8115. This would correspond to the additive constant
16π^2/125, the Gauss-transfer factor C_G of the q/φ(q) normalisation,
time localisation, and the prime density log n (no flattening) on
(1, 3/2). One match in 45 trials at three digits; it is not evidence of
what AF did. With the same majorant β = 2 gives 0.8161, so 3/2 is not
the optimum of that functional.

## E. Verdict

**(i), for the weights (1−q/Q)^2 q/φ(q).** A theorem follows from
Johns's statements as they stand.

> Fix 0 < a_0 < A_0. For primitive χ mod q, q < Q, with weights
> ω_χ = (1 − q/Q)^2 q/φ(q), and zeros with T < γ ≤ 2T counted with
> multiplicity, liminf_{Q→∞} inf_{(log Q)^{a_0} ≤ T ≤ (log Q)^{A_0}}
> N^s_0/N ≥ p(96/(125E)) ≥ 0.841264, the same for N^*_0, and
> liminf inf N_d/N ≥ 0.920632.

Inputs: J Theorem 1.2 (general clause) and Theorem 5.16 for w_eta; Claims
A, B; J Lemma 7.1 (main.tex:776: p is nonincreasing and 1-Lipschitz in C);
the exact evaluation of row 3; Lemma N below for the moduli q < ηQ. For
the truncated family q ∈ [ηQ, Q), η ≤ 1/500, Lemma N is not needed (row
2). The numbers exceed AF's printed 0.811 and 0.905, for a weight that
differs from AF's wording by the factor q/φ(q); AF's remark does not
fix that factor or the normalisation, so no ordering between their
claim and this bound is asserted (corrected after verification). The result rests on Johns's
written proof of the Gauss route, which is not formalised and which this
project has not audited (`johns-assessment/README.md` covers the Lean
theorems 1.1 and 1.4(a) only).

**(i'), for the weights (1−q/Q)^2 as AF write them.** A weaker theorem
follows by positivity (Proposition P): simple on the line ≥ 0.794203,
distinct ≥ 0.897101 (using p ≥ 0.84126449; the six-digit 0.841264
gives 0.794202). These are numerically below AF's printed 0.811 and
0.905, which says nothing about AF's claim (corrected after
verification).

**(ii), to improve (i').** Missing lemma:

> Lemma X. J Theorem 5.16 holds for the family with weights
> ω'_χ = w(q/Q) A(q), 0 ≤ A(q) ≤ q/φ(q), A(q) depending only on q,
> Σ_χ ω'_χ ≫ Q^2, with H replaced by H' = Σ_χ ω'_χ in LS(C).

Every use of the form of ω that I located in J §§3–5 is an upper bound
that survives ω' ≤ ω (main.tex:511 with (4.1); 569; Lemma 5.10,
lemma-B-majorant.tex:217–225; the tail bound in Proposition 5.12,
l. 270; Lemma 4.7, main.tex:595–600) or uses only ω_χ̄ = ω_χ
(Lemma 4.1) or H ≍ Q^2. I did not audit §§3–5 and Appendix B line by
line, so Lemma X is unproved; it looks routine. Given Lemma X and C4,
row 6 holds (0.8017, 0.9009); with the sharp density of C4 in addition,
row 7 (0.8048, 0.9024). Both remain below 0.811 and 0.905, and by C5
[FLOAT, CONJ] a worst-case constant below π^4/48 is not to be expected
for A ≡ 1; p(2; F_C) = 0.811 needs C ≈ 1.96. With the plateau majorant
F_C, AF's numbers would then not be reached for AF's literal weights by
this route; that conclusion rests on a conjectural constant
(corrected after verification).

**Second possible improvement, for the q/φ(q) weights.** Row 8: a
certified bound C_T^+(w_eta) ≤ 1.5653 by the finite reduction of J
Proposition 6.23 would raise 0.8413 to 0.8455. It requires interval
arithmetic over 64 sets S and a far-field bound for h(y) = e^{-2y}(1−e^{-y})^2;
it also requires reading the proof of J Theorem 1.1 as a statement for
general admissible w (B3).

### New statements used above

**Lemma N** [HERE]. Let (ω_χ) be either (1−q/Q)^2 q/φ(q) or (1−q/Q)^2
on primitive χ mod q, 1 ≤ q < Q, and for 0 < η ≤ 1/10 let N(η), N^s_0(η),
N_d(η) be the totals over q ≥ ηQ and N, N^s_0, N_d those over all q. Then,
uniformly for (log Q)^{a_0} ≤ T ≤ (log Q)^{A_0}, N ≤ (1 + cη^2 + o(1)) N(η)
with an absolute constant c, while N^s_0 ≥ N^s_0(η), N^*_0 ≥ N^*_0(η),
N_d ≥ N_d(η).

Proof. For primitive χ mod q, q ≥ 1, the number of zeros with |γ − t| ≤ 1
is ≪ log(q(|t| + 2)) (Davenport, ch. 16; for q = 1, ch. 15), so
N_χ ≪ T log(QT) ≪ T log Q for q ≤ Q. With ω_χ ≤ q/φ(q) and φ*(q) ≤ φ(q),
the moduli q < ηQ contribute ≪ T log Q · Σ_{q<ηQ} q ≤ η^2 Q^2 T log Q. By the
proof of J Lemma 4.1 (main.tex:492–503; it uses only ω_χ̄ = ω_χ and
log q = log Q + O(log 1/η)) and the mass asymptotics (J Lemma 6.1, and C4
for A ≡ 1), N(η) = (1 + o(1)) H_η T log Q/(2π) with H_η ≥ Q^2/40. The
inequalities for N^s_0, N^*_0, N_d hold because the omitted terms are
nonnegative and the two weight functions agree on q ≥ ηQ. ∎

Consequence for row 3: liminf inf N^s_0/N ≥ p(C_0/(1−12J(η)))/(1 + cη^2) for
every η; let η → 0 and use J Lemma 7.1.

**Proposition P** [HERE]. With ω'_χ = (1−q/Q)^2, ω_χ = ω'_χ q/φ(q), and
primes denoting totals with ω': if liminf inf N^s_0/N ≥ p for ω, then
liminf inf N'^s_0/N' ≥ 1 − E ζ(2)^2 (1 − p); likewise for N_d with
(1+p)/2 in place of p.

Proof. D_χ := N_χ − N^s_{0,χ} ≥ 0 and ω' ≤ ω, so
N' − N'^s_0 = Σ ω'_χ D_χ ≤ Σ ω_χ D_χ ≤ (1 − p + o(1)) N. On the truncated
families N/N' → H_η/H'_η → E ζ(2)^2 (Lemma 4.1 argument, J Lemma 6.1,
C4); Lemma N removes the truncation on both sides. ∎

E ζ(2)^2 = E π^4/36 ≤ 1.296475347 [EXACT]; with p ≥ 0.841264 this gives
row 5. A weight w ≥ w0 other than w0 in the comparison might improve
row 5 slightly; not explored.

## What was not checked

- Johns's written proofs. I read the statements and proofs of J Lemmas
  6.2, 6.5, 6.7, Proposition 6.4, Corollary 6.8, Theorem 5.16 and found
  no gap, but this is a reading, not an audit; §§3–5 and Appendix B
  were only searched for the places where ω enters. Rows 2–5 are no
  stronger than J Theorem 1.2.
- Lemma X, and the sharp constant π^4/48 of C4.
- C_T^+(w_eta) beyond the floating-point grid of C3 (one value of η).
- The Rayleigh quotients of C5 are finite-Q floating-point values at
  two denominators v; the heuristic limits are not proved, and no lower
  bound for Λ_mult is proved here.
- The zero-counting bound in Lemma N and the classical error term for
  Σ φ(k) in Claim A are quoted or rederived from memory, not checked
  against the cited books; the explicit bound on r(y) was verified
  numerically for y ≤ 2·10^5 (ratio ≤ 0.43).
- What AF computed. The reconstruction in D is numerology.
- AF's height, taper and zero-side claims (Gevrey taper, analogue of
  their Proposition 4.3) were not examined.
- `pc_check.py` proposes the step function in floating point; the
  printed bounds are exact for that step function, and optimality is
  not claimed. 400 cells; Johns's 1600-cell value at C = 1.603 is larger
  by 3·10^-6.

## Files

- `af-remark-72/rw_certify.py`, `rw_certify.log` — Claims A, B; E, C_G, C_0. [EXACT]
- `af-remark-72/pcert.py`, `pcert_400.log` — table D. [EXACT]
- `af-remark-72/toeplitz_float.py`, `toeplitz_float_eta0.01.log` — C3. [FLOAT]
- `af-remark-72/rayleigh_float.py`, `rayleigh_float.log` — C1 check, C5. [FLOAT]
- `af-remark-72/explore_float.py`, `af_reconstruction_float.py` and logs — the reconstruction in D. [FLOAT]

## Verification (16 November 2026, 02:12)

A second Fable reader, who did not write this note, attacked it on six
points. Verdicts:

- **H1, the weights (1 − q/Q)²·q/φ(q): PROVED GIVEN JOHNS.**
  "Admissible" (main.tex 294–296) asks bounded variation, support in
  [η, 1] and ∫u·w > 0, nothing else; w_η qualifies. The general clause
  of Theorem 1.2 exists (main.tex 101–105) and its proof is Corollary
  6.8 with Theorem 5.16; log-wideness enters only the first clause,
  through Lemma 6.10. Lemma N is correct and the limit η → 0 is
  legitimate. R_w = 16π²/125 = 1.2633093633 was recomputed by a
  different method (exact-rational bisection, not critical points),
  with the supremum 8/125 attained only at t = 2/5. Constants:
  E = 0.479145344433, C_G = 1.268773888585,
  96/(125E) = 1.602853933410. An independent exact evaluation gives
  p(2; F_1.60286) ≥ 0.841264490 and (1+p)/2 ≥ 0.920632245; the rounding
  of C is in the safe direction (p is nonincreasing in C).
- **H2, the weights (1 − q/Q)²: PROVED GIVEN H1.** Proposition P
  compares masses, in the right direction; the factor is
  Eζ(2)² = 1.2964753465.
- **H3, the identification of Alpöge–Furman's 1.263 with 16π²/125:
  not a theorem, well supported** (agreement to the printed digits and
  with their description; "not relative to the number of characters"
  is floating point only).

Statements of Johns that H1 uses, by his own STATUS.md (not rebuilt
here): Lean-proved are Proposition 3.3, the zero side, Lemmas 5.8–5.11,
Proposition 5.13, the bounds of Lemma 6.1, Lemma 6.2, Proposition 6.4,
Lemma 6.7, Lemma 7.1 and the limit step of §7.3; **written proof only**
are Lemma 6.5, Corollary 6.8, the W/H ratio and the profile bound from
LS(C) inside Theorem 5.16, hence Theorem 5.16 and Theorem 1.2.

What is Johns's and what is new: the number 0.8412 is his (Table 5:
the row (1−u)², 1.2633, 1.603, ≥ 0.841248, with R_w marked computed
and no theorem stated; his §8.6 reports about 0.805 for the weights
without q/φ(q), in floating point). New here: the closed form and
proof of R_w; the passage from a table row for a weight that is not
admissible to a statement (w_η with Lemma N); Proposition P; the
identification of Alpöge–Furman's constant.

**What may be claimed.** Granting Johns's written, unformalised Lemma
6.5 and Theorem 5.16: for primitive χ mod q, q < Q, with weights
(1 − q/Q)²·q/φ(q) and (log Q)^{a₀} ≤ T ≤ (log Q)^{A₀}, the weighted
proportion of simple critical zeros in (T, 2T] is at least
p(96/(125E)) ≥ 0.841264 in the liminf, and of distinct zeros at least
0.920632, with R_w = 16π²/125 exactly. For the weights (1 − q/Q)² the
same input gives at least 0.794203 and 0.897101 by positivity.
Alpöge–Furman's 1.263… agrees numerically and by description with
16π²/125, the additive Farey constant. Their remark fixes neither
q/φ(q) nor the normalisation, so their 0.811 and 0.905 are neither
confirmed nor refuted here.

Not verified by either reader: Johns's §§2–3 and Appendix B (not
read; the rest was read, not audited); his Lean claims beyond the two
theorems rebuilt in johns-assessment/; any lower bound for Λ_mult;
claim C3, Lemma X and rows 6–8 of the table; what Alpöge and Furman
intend by their weights.
