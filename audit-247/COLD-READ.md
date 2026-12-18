# Cold read of family-theorem.pdf, Version 2.4.7-draft (referee report, written incrementally)

Reader: referee persona (analytic theory of L-functions; inertia-method and family-average papers).
Input: the 46-page PDF only. No source, no repository notes. AF v2 and HY v2 PDFs consulted only for the positioning checks flagged below.
Classes: (A) wrong; (B) not justified on the page; (C) justified but badly explained; (D) presentation / process residue.
Convention: page numbers are the printed page numbers. Quotations are verbatim from the PDF text layer; where extraction may have dropped an overline or hat this is said.

---

## Block 1: pages 1-15 (title, introduction, Sections 1-4 through Lemma 4.3)

### Findings

**F1 -- RETRACTED (rendering, my side).** I first read p.5 as "2/3 − H(λ(q)) = (2/3)/ log q + (log log q)^{−2} + ...". The PDF text layer reads "(2/3)/ log log q + (log log q)^{−2} + O((log log q)^{−3})", which is correct (with λ = 1 − δ, 2/3 − H(1−δ) = (2/3)δ + δ² + O(δ³)). No finding.

**F2 -- RETRACTED (rendering, my side).** I first read the (R2) end-effect size on p.5 as "O((2+ε0)(log q)²(log q)^{−(2+ε0)})", which would be (log q)^{−ε0} and inconsistent with the "O(1/log q)" last term. The text layer reads "O((2 + ε0)(log log q)²(log q)^{−(2+ε0)})", which is far below 1/log q. No finding; the budget on p.5 is internally consistent. (Still to check that Appendix B.6 actually gives this size.)

**F3 (B) p.5 "Admissibility" + p.12 Cor. 3.5 proof (ii).**
Quoted (p.5): "They hold simultaneously for q ≥ q0(ε0), with q0(0.5) = 10^{362}, q0(1) = 10^{170} and q0(2) = 10^{78}"; then "The thresholds are not effective bounds for Theorem 1.1: its o(1) is not effective as written, since parts of the tail estimates carry implicit constants."
Quoted (p.12): "Written out with the constant restored it is condition A7 of Appendix E, up to the absolute constant hidden in Lemma 3.4's ≪. For that constant the lemma's deliberately lossy factor L (its proof gives L^{−1}) leaves room L² at the roots."
An unquantified absolute constant is absorbed by an unquantified L² slack. Then the numbers 10^{362}, 10^{170}, 10^{78} are not thresholds for anything stated in the paper. Either make the constant in Lemma 3.4 explicit (the proof is elementary enough) or remove the numerical thresholds from Section 1 and state plainly that the theorem is ineffective. Having both on the same page is misleading.

**F4 (C) p.8 Lemma 3.1 "(block structure; ports verbatim)".**
Quoted: "hence the source paper's Proposition 4.1 holds per character for the near-window truncation: Â_χ = P_χ + Q_χ with P_χ ⪰ 0, rank P_χ ≤ s1(χ) + s2(χ), tr P_χ ≤ N_on,χ(I′), and n+(Q_χ) ≤ p(χ)."
The statement is by pointer to [1, Prop. 4.1]; P_χ, Q_χ are not defined on the page. Step 2 of the proof of Lemma 3.2 constructs them anyway (P1 and Q′), so Lemma 3.1 should be stated in full and the pointer dropped. As written a reader who does not fetch [1] cannot check the hypotheses of Lemma 3.2.

**F5 (D) p.8 and passim: two versions of the same arXiv paper cited as two references.**
Quoted: "The argument is [1, Lemma 3.2 and §6] (v1: [2, Lemma 3.2 and Prop. 4.4(ii)]), ported per character." "This general form is in v1 only; the released version states the c = 2 specialisation [1, (3.1)]".
[1] = Alpöge-Furman v2, [2] = Alpöge-Furman v1. A journal paper cites one version. Since Step 1 proves the general-c inequality on the page, the v1 pointer is unnecessary everywhere; the v1/v2 parallel numbering ("(v1: [2, ...])") recurs on pp. 8, 9, 10, 11, 13, 15 and should go.

**F6 (C) pp.10-11 Lemma 3.4, notation.**
Section 1 has "ρ = 1/2 + iγ_ρ, γ_ρ ∈ C". Lemma 3.4's proof has "Throughout, ρ = β + iγ runs over the distinct zeros ... D := dist(γ, I)" with γ real, and Step 2 mixes the two in one line: "φ̂(γ_ρ − τ_k) = φ̂((γ − τ_k) − iy)". Pick one convention (β + iγ, γ real, and write the complex ordinate as γ − iy explicitly).

**F7 (C) p.10 Lemma 3.3, the Gevrey constant.**
Quoted: "Cauchy's formula on the disc |z − t| = t/2 gives ‖h^{(k)}‖_{∞,(0,1)} ≤ (k!)² 9^k" (the exponent of 9 is hard to read in the PDF; the Leibniz display that follows carries 9^j · 9^{k−j} = 9^k, so 9^k is what is used).
Direct computation: on |z − t| ≤ t/2, Re(1/z) ≥ 2/(3t), so |h^{(k)}(t)| ≤ k!(2/t)^k e^{−2/(3t)} ≤ k!(3k/e)^k ≤ (k!)² 3^k. The constant 9 is therefore lossy by 3^k, and c_ϱ = 2/√9 = 2/3 could be 2/√3. Not load-bearing (the paper says so: "The theorem needs only that some c_ϱ > 0 exists"), but since C_ϱ, c_ϱ feed every threshold in Appendix E, the derivation should be shown or the loss acknowledged. To be checked against Appendix A.1-A.3 (block 2).

**F8 (C) p.13 Lemma 4.1 Step 1, the explicit formula.**
Quoted: "Weil's explicit formula in the spectral form [1, (2.2)] (v1: [2, Prop. 2.1]) therefore applies to L(s, χ)".
[1] states the formula for ζ. For L(s,χ) with the stated μ_κ and the χ, χ̄-symmetric prime density the standard reference is Iwaniec-Kowalski Thm 5.12 or Montgomery-Vaughan Thm 12.13; cite one. The displayed formula itself is correct (I checked μ_κ against the log-derivative of (q/π)^{s/2}Γ((s+κ)/2) at s = 1/2 + iτ, and the bilinear continuation φ̂(z − τ_k)² is the right one for complex γ, consistent with the "bilinear, not sesquilinear" remark on p.4).
Also "φ ∈ C²_c" (p.13): φ is Gevrey-2, hence C^∞_c; harmless.

**F9 (C) p.15 Lemma 4.3, the diagonal display.**
Quoted: "(T/π) Σ_{(n,q)=1, n≤X} Λ(n)²/n g(log n) + O(L² log L) + O(TL(log q)²/q), the last term void for X < q, which after normalization is the prime part λ/3 of the moment functional".
The units of the display are not stated ("in the display's normalisation" appears in the proof without saying what it is). Working it out: the m = n part of Σ_{k,k'}|(G_χ)_{kk'}|² is (TL²/π)ΣΛ(n)²/n g(log n)(1+o(1)) with g(u) ≈ (L − |u|)_+, giving (TL²/π)(L³/6) = TL⁵/(6π), and after division by (aL²)² ≈ L⁴ and by avg N ≈ Tl/2π this is λ/3, as claimed. So the display is in units ‖G‖²_F/L², which should be said. Also say what O(L² log L) is (the lattice end effect (R2)?).
More seriously: the whole evaluation is delegated ("What remains is verbatim the source paper's evaluation of 𝒟 with log(T/2π) replaced by the family density l ... its §5.4 ... Proposition 5.6"). The source evaluates for ζ with T → ∞; here T = (log q)^{2+ε0} and l ≈ log q ≫ log T. The paper says "The uniform version as q → ∞ with T = (log q)^{2+ε0} is proved in Section 7". Deferred to Section 7 (block 2).

**F10 (D, process residue) title page, p.1, p.2, p.4, p.7, p.14.**
- Title page: "Date: Version 2.4.7-draft, September 6, 2026." and the footnote "Produced with extensive AI assistance (Anthropic's Claude) under the author's direction; Section 8 and the closing note on code, data and provenance give the division of labour and what is and is not formally verified. Nothing in this document has been refereed."
- Abstract, last sentence: "Produced with extensive AI assistance under the author's direction; finite and combinatorial components of the proof are formalized in Lean 4."
- p.2: "The mathematics, the prose, the Lean formalizations and the numerical experiments were produced by Anthropic's Claude under the author's direction. The author takes responsibility for the content."
- p.4 footnote 1: "The numerical checks cited in this section are in certificate-empirical-check.md §6 and §3.2, boundary-conditions-audit.md §1 and proof-audit.md §C4(i). ... are recomputed in audit-242/scripts." These are files of a private repository, not citable by a reader.
- p.14 footnote 4: "the counting estimates of the 2.4.5 route of Lemma 4.4" -- a manuscript version number used as the name of a proof route.
- p.7, Section 2, "Note added 25 August 2026" and "Note added 4 September 2026": dated diary entries, including "Their acknowledgements state that questions raised in our correspondence prompted the re-examination of uniformity that produced the extension" and "Hua and Yang had it under independent check at the time of this deposit." The second sentence reports a private state of affairs of other authors and cannot be verified by a reader; it should not be in a submitted paper.
Verdict on all of the above: a journal version keeps one sentence of AI-assistance disclosure in the acknowledgements (many journals now require it), one data-availability statement with the Lean repository, and a two-sentence prior-work comparison in Section 2. The version stamp, the diary dates, the repository filenames and the "route" names must go.

**F11 (C) p.4 "The ramp-width convention".**
Quoted: "The same finite-L computation then converges to a different constant: 1.5038 against m(0.9) = 1.4111 at η = 0.2. The proportional taper thus does not have H(λ) as its limit."
A paragraph on a convention the paper does not use, supported only by numerics from footnote 1's private files. Delete, or reduce to one sentence ("w is fixed, not proportional to L; a proportional taper would change the limit").

**F12 (D) p.2, prior work.**
Quoted: "For a single modulus there are unconditional Levinson-type results, most recently 38.2% averaged over the characters mod q, uniform in q [8]."
Check the reference list (block 3) that [8] is the right paper and that "uniform in q" is its claim. Also "the Özlük-Chandee-Lee-Liu-Radziwiłł function" (p.2): Özlük and CLLR obtain H_2(λ) = 1 − 1/(3λ²) under GRH via pair correlation; naming a function after five authors is odd; "the function 1 − 1/(3λ²) of Özlük [ref] and Chandee-Lee-Liu-Radziwiłł [ref]" is clearer.

### Checks that passed (pages 1-15)

- Lemma 3.2 Step 1 (matrix inequality, general c): verified line by line; the von Neumann step, x² ≥ cx − c²/4 on the first r coordinates, n_i² ≥ 0 ≥ −2cn_i on the rest, and q² ≥ 2cq − c² for Q+ are all correct; equality analysis correct.
- Step 2: Σ_{k∈Z} φ̂(τ − τ_k)² = aL² is right (Poisson with spacing 2π/L; the m ≠ 0 terms vanish because φ*φ is supported in [−L, L] and vanishes at ±L). tr P1 ≤ s1(χ) follows.
- Step 3: the bookkeeping 3s1 + 4s2 + 4p ≤ s1 + 2N_χ(I′) is correct (each off-line pair and each multiple zero contributes ≥ 2 to N_χ(I′)); distinct-zero variant correct; H(λ) = 2 − m(λ) and (3 − m(λ))/2 give 2/3 and 5/6 at λ = 1.
- Step 4: the polarization bound and the Cauchy-Schwarz passage avg‖Ĝ‖_F ≤ (avg‖Ĝ‖²_F)^{1/2} = O(√(Tl)) are correct given Lemma 4.3/4.4; the tail error θ0√(Tl) + θ0² is o(1) when θ0 = O((log q)^{−K}).
- Lemma 3.4: the shell-sum argument is correct. Checked: the monotone comparison Σ_k F(|γ − τ_k|) ≤ F(D) + h^{−1}∫_D^∞ F; F(D) ≤ 4e^{2/3}F(D+1) for D ≥ 1, w = 1; the exact integral ∫_D^∞ e^{−2c√(wr)}dr = w^{−1}(√(wD)/c + 1/(2c²))e^{−2c√(wD)}; (log g)′ < 0 for D > 9/(16w); the three-block density count (three blocks, the constant 4 is safe); the split at j = T and the use of D0 ≤ T/4 both for log(4qT) ≤ 2 log(qT) and for √(D0+T) ≥ 2√D0; the main-block integral ≪ D0 c^{−1}w^{−1/2}e^{−2c√(wD0)}.
- Corollary 3.5: 2c_ϱ√D0 = (λ/2)(1 + ε0/4) l, so X^{1/2}e^{−2c√D0} = (qT/2π)^{−λε0/8}: correct. l⁴ prefactor correct. The threshold arithmetic (λ ≥ 8/9 iff log log q ≥ 9) correct.
- Lemma 4.1: S ≤ 1 and ∫S = 2πd/L: correct. Step 3: c_n = 1 exactly for n ≡ 1 (q), class (i) bound log X(2√X/q + (q+1)^{−1/2}), class (ii) ≪ √X log X/q: correct. Step 4: √X/q ≤ q^{−1/2}T^{1/2} for λ ≤ 1: correct. 𝒯_q ≍ (log q)^{−1−ε0}: correct (lossy conversion of O(log qT) to O(l/T) acknowledged).
- Lemma 4.2: all three identities verified.
- Lemma 4.3: the reconciliation m(λ1) − m(λ) = ((2 log 2 − 1)/L)(1 − λλ1/3) verified exactly (ℓ1 = l + 2 log 2 − 1 verified).
- Section 1 error budget: 6D0/T = (27/32)(1+ε0/4)²λ²(log q)^{−ε0} and the off-diagonal 8π²λ²(log q)^{−1−ε0} are consistent with D0 = (3λ/8)²(1+ε0/4)²l²; the split 4D0/T + 2D0/T is consistent with Lemma 3.2. The vacuity remark at ε0 = 0 (2 − 27/32 − 4/3 < 0) is correct.
- Corollary 1.2 and Remark 1.3: correct but Remark 1.3 is three times longer than it needs to be.


---

## Block 2: pages 16-30 (Lemma 4.4, Sections 5-10, Appendix A, Appendix B through B.6)

### Findings

**F13 (B) pp.19-21 and p.30: the (R2) end-effect term is "o(1)" only with a hidden constant of order C_ϱ ≈ 2.6·10^4, and at the printed thresholds the paper's own bound for it is larger than the main term.**
Quoted (p.19, Prop. 5.1(f)): "the (R2) end effects satisfy ℰ1 + ℰ2 ≪ C2 L³l²(log L)(log T) against L²M̄ ≍ (b/2π)L³Tl², a relative error ≍ (2 + ε0)(log log q)²(log q)^{−(2+ε0)}".
Quoted (p.21, Prop. 7.1): "with Ψ0 = ∫_0^∞ ψ ≍ log L the mass of the envelope of Appendix B.6".
Quoted (p.30, B.6): "For (a) take ψ(r) := min{‖φ‖1, C_ϱ(1 + w|r|)|r|^{−1}e^{−(2/3)√(w|r|)}}, the minimum of the trivial bound |φ̂| ≤ ‖φ‖1 and the Gevrey bound of Appendix A (A.3). This is the same device the source uses in its own (2.17), ψ = min{L, 2/|r|, C2/(wr²)}".
It is not the same device: the source's envelope has the polynomial branches 2/|r| and C2/(wr²) (one and two integrations by parts, ‖φ′‖1 = 2, ‖φ″‖1 = O(1)), whose mass is O(log L) with an absolute constant. The paper's ψ drops them and keeps only ‖φ‖1 = L and the Gevrey branch with C_ϱ = 2e^{9/2}/I_b ≈ 2.56·10^4. Consequences, computed from the paper's own definitions:
(i) Asymptotically Ψ0 ≈ C_ϱ log(L/C_ϱ) + O(C_ϱ), so "Ψ0 ≍ log L" hides a constant ≈ 2.6·10^4 that appears nowhere in the budget of Section 1 or in Prop. 5.1(f), which displays only "C2".
(ii) At the printed threshold q0(0.5) = 10^{362} (log q ≈ 833, L ≈ 722, T ≈ 2.0·10^7): the Gevrey branch is below ‖φ‖1 = L only for |r| ≳ 29, so Ψ0 ≈ L·29 + 1.5·10^4 ≈ 3.6·10^4 and ∫_0^∞ Ψ(x)²dx ≈ 2·10^{10} (Ψ(x) := ∫_x^∞ ψ). Feeding this into the paper's own route for ℰ1 -- |K_d² − K_∞²| ≤ 2aL²|K_out|, ∬_{I×I}|K_out| ≤ 2Σ_{j≥1}Ψ(jh)² ≈ (L/π)∫Ψ² -- gives |ℰ1| ≲ 2aL²·(l²/4)·(L/π)·2·10^{10} ≈ 10^{24}, against L²M̄ ≈ (1/λ + λ/3)(aL²)²·Tl/2π ≈ 10^{21}. The paper's bound for the (R2) term is therefore about 10³ times the main term at q = 10^{362}. Holding ε0 = 0.5, the (R2) term as bounded by the paper drops below 1% of the main term only for log q ≳ 8·10^4 (q ≳ 10^{33000}); at ε0 = 1 for q ≳ 10^{5000}; at ε0 = 2 for q ≳ 10^{490}.
(iii) None of this affects the theorem: the term is genuinely o(1) as q → ∞. It affects (a) the "explicit" error display and crossover numerics of Section 1 (p.5-6), which treat (R2) as part of an "O(1/log q)" remainder; (b) the thresholds q0(ε0) of Appendix E, which (to be confirmed in block 3) do not carry the (R2) term at all; (c) the sentence "no positive power of log q survives the error" (p.21), which is true but hides a constant of order 10^4 -- 10^{10}.
Fix: in B.6 use ψ = min{‖φ‖1, 2/|r|, ‖φ″‖1/r², Gevrey}; ‖φ′‖1 = 2 and ‖φ″‖1 = 4 max ϱ′_B = 4e^{−4}/I_b ≈ 10.4 are immediate. Then ∫Ψ² = O(10²), Ψ0 = O(log L) with an absolute constant, and the (R2) term is ≈ 10²/T -- negligible at every threshold in the paper. The Gevrey envelope is needed only in Lemma 3.4, where the decay must beat X^{1/2}.

**F14 (C, safe direction) p.16 Lemma 4.4 "Scope" and Prop. 5.1(c), Section 1 budget: normalisation mismatch of a factor L².**
Quoted (p.16): "Normalized by the average zero count avg N ≍ Tl/2π (Lemma 4.1, Step 4) and with b ≤ 1, the bound gives the rate 2π·4πbL(L+2)/(Tl) ≤ 8π²λ(λl+2)/T".
The weight 2πbL (a lossy form of bL/π, itself the product of the outer factor 1/(2π²), L² and ∫Φ² = 2πbL) is a weight on the scale of M̄ = ‖G‖²_F/L², the same scale on which Lemma 4.3's display "(T/π)ΣΛ(n)²/n g(log n)" is written. Lemma 4.3 is normalised by a²L²·avg N (and gives λ/3); Lemma 4.4's Scope paragraph is normalised by avg N alone. Re-deriving: one pair (m,n) with mn ≡ 1 (q) contributes at most (bL³/π)(2/log mn)a_m a_n to ‖G‖²_F, hence (b/(πa²L))(2/log mn)a_m a_n to ‖Ĝ‖²_F, and the whole class at most 2b(L+2)/(πa² log(q−1)) = O(1), i.e. O(1/(Tl)) relative to avg N -- not 8π²λ²l/T ≍ (log q)^{−1−ε0}. The printed bound is a valid upper bound (it is larger), so nothing breaks, but "the rate" it announces is wrong by a factor ≈ 2π²l², and the p.5-6 sentences "The off-diagonal term exceeds (2/3)/log log q until q > 10^{20} at ε0 = 0.5 (exact root 10^{19.53}) ... It exceeds the buffer term until q > 10^{30}, 10^{23}, 10^{14}" are artefacts of the mismatch. Fix: normalise Lemma 4.4 consistently with Lemma 4.3 and delete the crossover numerics.

**F15 (B) pp.25-26, Theorem 10.2 is stated as a theorem and not proved.**
Quoted (p.26): "Proof architecture. The zero side is the imported material listed above, evaluated at bandwidth λ. The trace, the Δ0-cancellation and the Δ2-piece are unconditional [6]. The hybrid-large-sieve block assembly closes conductors k ≥ Q^{λ−1+δ} unconditionally. The hypothesis ZFS enters the small blocks through the pointwise bound |A − pole| ≪ X^{1/λ−1/2} polylog ... The k = 1 pole content equals the S_{U0}/S_{L0} pair of [4] evaluated at our weights (repository file part2-inertia-port.md, Lemma P)."
Footnote 9: "The full module-by-module account is the repository file strip-theorem.md".
"Δ0", "Δ2", "A − pole", "the hybrid-large-sieve block assembly", "the small blocks", "ε_C", "the CLLR family" and "avg N^s_0(T,2T)" in that family are not defined in the paper; the proof lives in a private file. A theorem in a submitted paper is proved in the paper or in a citable reference. Either supply the proof (which would be a second paper) or demote Sections 9-10 to a two-paragraph remark labelled as a conjecture/outlook. As it stands, Part II cannot be refereed.

**F16 (D) Section 8 (pp.23-24), Appendix A.5 (pp.26-27), footnotes 5-10, Remark 4.5(iii) (p.17), Section 9 paragraph 2 (p.24): process residue.**
Quoted (p.23): "Anthropic's Claude produced the mathematical derivations, the prose, the Lean formalizations, the numerical experiments and the drafts of every section, in extended autonomous sessions." (p.24): "Quality control was internal and adversarial: independent AI instances were repeatedly instructed to break the proofs. They found and repaired errors: a false claim that the opposite-sign argument applies verbatim to the same-sign off-diagonal, a real hole with a counterexample; ... Proposition 7.1 was proved under a pre-registered protocol: a frozen brief, two solvers of different models sealed independently, and a blind grading of the two solutions. Both reached the same bound with consistent constants. They also shared one error, caught only in the grading". Footnote 7: "Repository anthropics/zeta-23-lean, since renamed anthropics/formal-math (project zeta23), tag v1.0, commit 3635e74, toolchain v4.33.0-rc2, Mathlib 51e6992efd06." A.5: "CauchyEnvelope carries the scalar chain of A.1-A.2 (pow_mul_exp_neg_le, cauchy_envelope_bound, pow_self_le_exp_mul_factorial) ...". Remark 4.5(iii): "The versions of this article through 2.4.5 proved the lemma with the bound (log qX)³ ... with the involution bound, the threshold q0(0.5) moves from 10^{3357} to 10^{362}". Section 9: "quantified in the obstruction analysis of the 17-24 August versions of this deposit".
None of this is mathematics. A referee reads it as the development history of a preprint. Keep: one AI-use sentence in the acknowledgements; one data-availability paragraph naming the Lean repository and what is formalised (three lines, not a symbol table). Delete the rest, including the history of thresholds in earlier versions and the "pre-registered protocol" narrative.

**F17 (C) p.16 Lemma 4.4: which classes actually occur.**
Quoted: "The four congruence classes m ≡ ±n, mn ≡ ±1 (mod q), the same-sign diagonal m = n with m² ≡ ±1 (mod q) included, together contribute at most 4πbL(L+2)".
After the full-family average of P_χ(τ)P_χ(τ′) only χχ̄ (class m ≡ n) and χχ (class mn ≡ 1) occur (Lemma 4.2, first two identities). The −1 classes arise only if the average is taken within parity blocks (as (R1) does). Covering four classes is harmless, but the reader should be told that the −1 classes are there because of the parity split and not because they occur in the full average; as written Remark 4.5(i) ("The fixed points of σ, m² ≡ ±1 (mod q), are present in the second moment") reads as a claim about the full average.

**F18 (C) p.16, three weights for the same pair.**
"|α_n^±| ≤ πbL, a composite weight of order bL/π. The 2πbL written in the displays below exceeds this by the factor 2π²." The reader is asked to carry πbL, bL/π and 2πbL, of which only bL/π is derived (Prop. 7.2). State the derived weight once and use it.

**F19 (C) p.21 Prop. 7.1, the paragraph on log T versus l.**
Quoted: "The factor l in the source's printed |ℰ2| ≪ L³B²l log L is produced in its proof as log T: the display ≤ 2B(Ψ0 + C2L log T) precedes the ≪ BLl transcription, valid there because log T = l + log 2π for ζ. It therefore transcribes into the family as log T = (2 + ε0) log log q and not as log q".
Even with the factor l in place of log T the relative error is O(l log L/T) = O((log q)^{−1−ε0} log log q) = o(1); the paragraph concerns the rate, not the validity, and a reader checking uniformity should be told that in one sentence instead of being sent to the source's proof.

**F20 (C) p.20 (R3).** "The parity average changes the main term by an O(1/T)-relative amount": μ0 − μ1 = O(τ^{−2}) gives O(1/(T²l)); O(1/T) is fine as an upper bound but the reader will look for the T^{−1}.

**F21 (C) p.21 "the conductor-uniform archimedean inputs (checked numerically to q = 10^6)".** Prop. 7.3(b) shows the quantity is q-free ("There is no q left to be uniform in"), so it is unclear what was checked to q = 10^6.

**F22 (C) p.10 Lemma 3.3 versus p.26 A.1, follow-up to F7.** A.1 says explicitly "The disc bound is itself lossy: the true supremum of |h| on |z − t| = t/2 is e^{−2/(3t)}, attained at z = 3t/2, and the 9 comes from the crude Re(1/z) ≥ (t/2)/(3t/2)² = 2/(9t)". So the 9 is deliberate and acknowledged; the outline on p.10 ("Cauchy's formula on the disc |z − t| = t/2 gives ‖h^{(k)}‖ ≤ (k!)²9^k") should say "(lossy; A.1)". F7 reduces to a presentation point.

**F23 (D) p.26 A.3.** "Numerically, |∫_0^1 ϱ′_B(y)e^{−iβy}dy| fits e^{2.88−1.53√β} on 20 ≤ β ≤ 400 (R² = 0.9999)": a regression coefficient in a mathematics paper. One clause ("numerically the true exponent is about 1.5") suffices.

### Checks that passed (pages 16-30)

- Lemma 4.4: the involution argument (r+ + r− = q, exactly one below q/2, at most one partner per m across both signs, σ an involution on M ⊆ [1,X], fixed points m² ≡ ±1, mn ≥ q−1 off (1,1), weight ≤ 4πb, AM-GM, Σ_{m≤X}Λ(m)²/m ≤ L(L+2)) is correct. The opposite-sign classes are empty for X < q/2: correct.
- Remark 4.5(i): r² ≡ −1 has two roots iff q ≡ 1 (4), exactly one below q/2, contributing ≤ 4πb(log X)²/√(q−1): correct.
- B.4: X < q/2 ⇔ l/log log q > (2+ε0) log log q − log π: verified exactly.
- Section 5 assembly: avg s1/avg N ≥ 4 − 2 − (1/λ + λ/3) − o(1), the 4D0/T + 2D0/T accounting, and the distinct-zero chain giving (3 − m(λ))/2 → 5/6: correct given Lemmas 4.1, 4.3, 4.4 and (R1)-(R6).
- The identity (aL²)² tr Ĝ² = ∬ K_d(τ,τ′)² ν(τ)ν(τ′) dτdτ′ with K_d = Σ_{k<d} φ̂(τ−τ_k)φ̂(τ′−τ_k): verified. K_∞ = LΦ(τ−τ′) with Φ = (φ²)^: verified by Poisson (the m ≠ 0 terms vanish since φ*φ vanishes at ±L). |K_d² − K_∞²| ≤ 2aL²|K_out|: verified.
- The archimedean square: Σ_{k,k′}Φ(τ_k − τ_k′)² ≈ d·bL² by Poisson, giving (b/a²)(1/λ)avg N: verified. The diagonal (T/π)ΣΛ(n)²/n g(log n) with g = φ²⋆φ² and its O(L² log L) window-edge term: verified as the m = n part of (1/2π²)Re avg[S(τ)S̄(τ′)] against L²Φ², in the units ‖G‖²_F/L²; normalised it is λ/(3a²): verified.
- Prop. 7.2: the per-pair weight (bL/π)(1+O(1/q))·min(T, 2/|log(m/n)|) resp. ·2/log(mn) on the scale ‖G‖²/L²: verified by expanding P(τ)P(τ′) and substituting τ = τ′ + x.
- 𝒪1 ≪ L²X/(q−2): consistent with Cauchy-Schwarz against Φ² and the Montgomery-Vaughan mean value ∫_I|S|² ≪ TL² + XL; o(main) since X/q = q^{−1/log log q}T^λ(2π)^{−λ} → 0.
- Lemma F (i)-(iv): all identities and bounds verified, including the parity-block coefficients (q−1)/(q−3) and 2/(q−3), the constant 0.4775 = 1/(2π) + 1/π, and "B̄(τ)² ≤ l²/4 once l ≥ 60" (equality of 0.4775l + 1.34 with 0.5l at l = 59.6).
- B.3 Step 3: Σ_{n≤x}Λ(n)/n ≤ log x + 2 from Rosser-Schoenfeld plus the prime-power tail 0.7554: plausible with margin.
- Prop. 7.3(b): the asymptote −τ^{−2}/(48π) of (1/2π)[Re ψ(1/4 + κ/2 + iτ/2) − log(|τ|/2)] verified from Stirling (1/8 − 1/2 + 1/3 = −1/24).
- Prop. 7.3(c) and the reconciliation identity: verified in block 1.
- Section 9: m_F(λ) = 1/λ + (2/λ²)∫_0^λ(λ−β)min(β,1)dβ = 1 + 1/(3λ²) for 1 ≤ λ ≤ 2, hence H2(λ) = 1 − 1/(3λ²), H2(1) = 2/3, H2(2) = 11/12, H2(3/2) = 23/27: verified; and m_F = 1/λ + λ/3 for λ ≤ 1, consistent with m(λ).
- Appendix A.1-A.4: the chain k!(2/t)^k e^{−2/(9t)} ≤ (k!)²9^k (max at t = 2/(9k)), the Leibniz sum Σ_j j!(k−j)! ≤ (k+1)k!, the (k+1)-fold integration by parts |φ̂(r)| ≤ 2|r|^{−1}(w|r|)^{−k}‖ϱ_B^{(k+1)}‖∞, and the strip factor e^{L|y|/2} ≤ X^{1/4} per transform: verified. The optimisation constant e^{9/2} is plausible (not recomputed; stated as Lean-checked).
- I_b = 7.0299·10^{−3} recomputed (Simpson): 7.02986·10^{−3}. C_ϱ = 25610, C_ϱ² = 6.56·10^8: correct.

### Pending for block 3
B.6 constant C2 and the actual ℰ1, ℰ2 derivation (to confirm F13); B.7 accounting of 𝒪1, 𝒪2 and (R6); Appendix C (C_HLS = 16, Part II only); Appendix D (Montgomery-Taylor variant, the constants 0.6725007 and 0.8362503 and the profile); Appendix E (A1-A8, whether (R2) is charged, the T-range claim); the reference list ([3], [6], [8], [10]); and the positioning checks against the AF v2 and HY v2 PDFs.

---

## Block 3: pages 31-46 (B.6 continued, B.7, Appendices C, D, E, provenance notes, references)

### Findings

**F24 (B) pp.30-31, 41, 37, 21: the (R2) envelope is defined one way and used another (refines F13).**
Quoted (p.30, B.6(a)): "take ψ(r) := min{‖φ‖1, C_ϱ(1 + w|r|)|r|^{−1}e^{−(2/3)√(w|r|)}}".
Quoted (p.31): "branch is active only on |r| ≲ C_ϱ/‖φ‖1 ≍ C_ϱ/L, so it repairs the |r|^{−1}-singularity of the Gevrey form at the origin at a cost of O(C_ϱ) in mass, and ∫ψ ≪ log L, ∫_{|r|≥Δ}ψ ≪ min(log L, Δ^{−1}) (Δ > 0), ∫ψ² ≪ L, with absolute implied constants at w = 1."
Quoted (p.31, same page): "the C2/r² branch absorbs it without the stretched exponential"; "|ℰ1| ≤ 2L²B̄²_I Σ_{k∉[0,d)}(∫_I ψ(τ − τ_k)dτ)² ≪ L²B̄²_I(10Ψ0² + (3/π)C2Ψ0L)".
Quoted (p.41, Table 3): "Ψ0 = 4 + 2 log(C2L/4w) carries C2, not C_ϱ, and is unchanged". Quoted (p.37, D.1(v)): "The second constant is the C2 ≤ 31.3 of the B.6 envelope ψ = min{L, 2/|r|, C2/(wr²)}". Quoted (p.21, Prop. 7.1 proof): "(i) The envelope is the minimum of the source's (2.17), equivalently its Gevrey intersection (Appendix B.6(a))".
So B.6(a) defines the envelope with the Gevrey branch only; p.31's ℰ1 bound (the C2/r² tail giving the term (3/π)C2Ψ0L), Table 3, D.1(v) and the mass formula Ψ0 = 4 + 2 log(C2L/4w) all use the source's polynomial envelope min{L, 2/|r|, C2/(wr²)}, C2 = ‖(φ²)″‖1 ≤ 31.3. The two are not "equivalent": under B.6(a)'s envelope the "absolute implied constants" are of order C_ϱ ≈ 2.6·10^4 (the paper concedes "O(C_ϱ) in mass"), Ψ0 ≈ 3.6·10^4 at L ≈ 720 and the (R2) bound exceeds the main term at q = 10^{362} (computation in F13); under the polynomial envelope Ψ0 ≈ 21 at L ≈ 720 and the (R2) term is ≈ 2π(10Ψ0² + (3/π)C2Ψ0L)/(4bLT) ≈ 10^{−4} of the main term there. The theorem is unaffected either way (both are o(1)); the internal consistency, the "absolute implied constants" claim and the thresholds are affected. Fix: define ψ := min{‖φ‖1, 2/|r|, C2/(wr²)} in B.6(a) (the Gevrey branch may be added as a fourth term; it changes nothing in (R2)), state C2 = ‖(φ²)″‖1 for the flat top with its value, and record the resulting explicit (R2) term in Appendix E as a condition A9 so that the thresholds of Table 2 mean what they appear to mean.

**F25 (C) p.31, the constants 10 and 3/π.** From Ψ(x) ≤ min(Ψ0, C2/x) one gets Σ_{j≥1}Ψ(jh)² ≤ Ψ0² + (L/2π)·2C2Ψ0 = Ψ0² + (L/π)C2Ψ0 per side; the printed 10Ψ0² and (3/π)C2Ψ0L are consistent with two sides plus slack but are not derived on the page. One line suffices.

**F26 (B, minor) p.44 "Uniformity in T" versus p.7 Remark 1.3.**
Quoted (p.44): "What follows is an observation on the proof, not a theorem of this paper. ... that the list is complete has been checked in the repository and is not re-proved here."
Quoted (p.7): "Appendix E argues that Theorem 1.1 extends to every T with (log q)^{2+ε} ≤ T ≤ (log q)^A ... The corollary therefore admits a common-window variant".
Remark 1.3 uses as established what Appendix E declines to prove. The extension looks routine (every bound is expressed in l and T with T ≥ (log q)^{2+ε}), so prove it in two paragraphs, or drop the common-window variant.

**F27 (C) p.45 "Notes on the two primary sources".**
Quoted: "Two of its printed statements are not consumed here as printed: the error term of its Proposition 5.2 and the single bound of its Proposition 5.5; the imports are made at proof level in Appendix B.6 and B.7."
The reader is not told why. If the printed statements of [1, Prop. 5.2] and [1, Prop. 5.5] are wrong or insufficient, say so in one sentence (that is a service to the literature); if they are fine, cite them.

**F28 (D) References [2], [3].**
"[2] Claude (Anthropic), More than two thirds of the zeros of the Riemann zeta function lie on the critical line, preprint, 10 August 2026 (version 1, the version this article was written against, identified by checksum in the repository's third-party manifest), https://www.anthropic.com/research/riemann-zeta" and "[3] Anthropic, How the two-thirds argument was found, companion volume to [2]".
Non-archival web documents, [2] a superseded version of [1]. They are cited on pp. 8-15 and 18 ("(v1: [2, ...])", "[3, pp. 45, 48]") for the general-c matrix inequality (proved on the page anyway), the per-character proof of the source's Theorem E, the four separate cross-term bounds of its Prop. 5.7, its Remark 7.2(iii), and the fixed-λ convention. Prove the items that are used, cite [1] alone, drop [2] and [3].

**F29 (D) Appendix D (pp.37-42), five pages for a variant.**
Everything checked is right: m*(λ) = (cot θ + θ)/√2 with θ = λ/√2 from the stationarity v″ + 2λ²v = 0 (D.5); H*(1) = 2 − (cot(1/√2) + 1/√2)/√2 = 0.6725007; (3 − m*(1))/2 = 0.8362503; (H*)′(1) = cot²(1/√2)/2 = 0.684755; a → √2 sin(1/√2) = 0.9187; b → 1/2 + sin√2/(2√2) = 0.8492; D.1(i)-(v); the Cauchy envelope D.2 with M0 = cosh(4/5)^{1/2}; the A7 shift Δlog10 q0 ≈ 0.43/ε0. These are the constants of [1, Theorem A]. A journal version states Theorem 1.1-MT as a remark with the two constants and one sentence on what changes (the profile on the flat top; C_ϱ by a factor ≤ 1.05); D.2-D.4 and D.6-D.7 are routine and can go.

**F30 (C) Appendix C.** Theorem HLS is correct and self-contained: the Gallagher step (C.1), the Gauss-sum reduction with the k/φ(k) weights, the Farey spacing δ = K^{−2}, the sharp additive sieve N − 1 + δ^{−1}, and the numerical constants 15.9191 = 5π/sinc²(1/5) and 15.6589 = 10π(e^{2/5} − 1)/sinc²(1/5) all check. It serves only Theorem 10.2, which is not proved (F15); it stands or falls with Part II. Footnote 11 ("repository, chls-resolution.md") is process residue.

**F31 (D) Appendix E, Table 1.** A5's second column is a nine-line paragraph inside a table cell. A8 lists four terms and omits (R2) and the O(1/L) taper terms; the table should say so explicitly (or carry them, see F24).

**F32 (C) p.44 "What the constant is at accessible q".** Correct (H(λ(q)) ≥ 0.5 iff log log q ≥ 5.37; ≥ 0.6044 iff log log q ≥ 12.15; 5/6 − H_dist(λ) = (1/3)/log log q + ...; H_dist vacuous iff λ ≤ (9 − √69)/2 = 0.3467, all verified) and more useful to a reader than the crossover numerics of p.5-6; move it next to Theorem 1.1.

**F33 (D) p.45 "Code, data and provenance".** "This document is Version 2.4.7-draft (build id: git 8cf25ff)... the audit of this version (audit-242/)". Replace by a one-paragraph data-availability statement.

### Checks that passed (pages 31-46)

- B.7: the plain averages c^rat, c^prod; the expansion avg[P(τ)P(τ′)] = (1/2π²)Re Σ a_n a_m[c^rat n^{iτ}m^{−iτ′} + c^prod n^{iτ}m^{iτ′}]; the split into the exact coefficient 1 on the diagonal, the (q−1)/(q−2)-classes and the −(q−2)^{−1} full sums; 𝒪2 ≤ (2.08)²b/(π log 2)·XL/(q−2) < 2XL/(q−2) (1.987 < 2; ΣΛ(n)n^{−1/2} < 2.08√X from ψ(x) < 1.03883x); 𝒪1 via Montgomery-Vaughan with constant 3π/2, δ_n^{−1} ≤ 2n, |α_n^±| ≤ πbL, giving 6bL/(q−2)·ΣΛ(n)² ≤ 6.3L²X/(q−2); the scale comparison |𝒪1|/M̄ ≪ X/((q−2)Tl) and (qT)^{λ−1} = exp(−(1+o(1)) log q/log log q): all verified.
- B.7 parity blocks: coefficients (q−1)/(q−3), −2/(q−3), and 2/(q−3) ≤ 3/(q−2) for q ≥ 5: verified.
- Appendix C: verified in full (see F30).
- Appendix D: verified as listed in F29.
- Appendix E: the A7 root arithmetic Δl = 16 log κ_MT/(λε0) and the H(λ(q)) thresholds: verified.
- The four-class and 2πbL bookkeeping of Table 3 is consistent with Sections 4-7 (subject to F14).

---

## Block 4: positioning checks against the two arXiv papers, corrections, verdicts, summary

### Corrections to earlier entries

- **F5 and F28, identity of [2].** I wrote "[2] = Alpöge-Furman v1". Wrong: the reference list gives [2] as "Claude (Anthropic), More than two thirds of the zeros of the Riemann zeta function lie on the critical line, preprint, 10 August 2026 ... https://www.anthropic.com/research/riemann-zeta", i.e. the pre-arXiv Anthropic manuscript that [1] (Alpöge-Furman, arXiv:2608.13637, v1 13 Aug, v2 19 Aug 2026) supersedes; the "(v1: [2, ...])" labels in the body refer to that manuscript, and the "Note added 4 September" sentence "leaves every statement this article imports unchanged, with the same numbering" refers to arXiv v1 → v2 and is consistent with the [2] → [1] renumbering table on p.45. The substance of F5/F28 stands: [2] and [3] are non-archival, superseded web documents cited for items the paper should prove itself.

**F34 (B) Body citations carry [2]'s numbering while pointing at "the source" = [1].**
Examples: p.30 "the source uses in its own (2.17), ψ = min{L, 2/|r|, C2/(wr²)}" and p.21 "For the source's own envelope, its (2.18), the mass is 4 + 2 log(C2L/4w)": in [1] v2 these are (5.3) and (5.4) (verified: "(5.3) max(|φ̂(r)|, |Φ(r)|) ≤ ϑ(r) := min{L, 2/|r|, C_χ/(wr²)}", "(5.4) Θ0 := ∫_0^∞ ϑ = 4 + 2 log(C_χL/4w) ≪ log L"). p.16, p.20, p.32 "the source's (5.10)": in [1] v2, (5.10) is the six-term decomposition "M = M[μ,μ] + M[P_X,P_X] + 2M[μ,P_X] + ...", and the τ = τ′ + x expansion with α_n^± is (5.12) (verified). p.20 "the source's Lemma 5.4": in [1] it is Proposition 5.2. p.16: "its (2.11) leaves 1 ≤ w ≤ L/8 free and remarks that 'the reader loses nothing by taking w = 1'": (2.11) in [1] v2 is the matrix-entry identity; the range 1 ≤ w ≤ L/8 appears in the proof of Prop. 5.4 (line "with 1 ≤ w ≤ L/8"); the quoted sentence does not occur in [1] v2 (grep on the text layer: no hit for "loses"), and §5.1 of [1] simply sets "w := 1". The renumbering table on p.45 does not cover (2.17), (2.18) or (2.11). Fix: cite [1] v2 numbers throughout and drop the table.

### Positioning: what was checked and what it showed

Hua-Yang, arXiv:2608.16034v2 (text layer read; title page, abstract, §1, Theorem 2.1, §7, acknowledgements, references):
- Title "Simple and distinct zeros in a prime-modulus Dirichlet family from near-microscopic to polylogarithmic heights", date 24 Aug 2026, Q = log q, range (log Q)^{1+η}/Q ≤ T ≤ Q^{A0}, constants C_MT = 0.672500703679 and C_d = 0.836250351839, unweighted sum over the q − 2 nonprincipal characters, denominator qT log q/2π, "no individual-character conclusion": all as the manuscript states. Their Theorem 2.1 contains Theorem 1.1 (with better constants) for every T = (log q)^{2+ε0} once A0 > 2 + ε0. The manuscript says so (p.2 "Their theorem contains Theorem 1.1 as a statement"). Correct and fair.
- HY §1: "After the first version of the present paper appeared, Fredrik Prüzelius drew our attention to [17] and communicated a contemporaneous manuscript on the polylogarithmic-height regime, archived at https://doi.org/10.5281/zenodo.21980224. That communication prompted us to re-examine the height dependence of our argument." Acknowledgements: "His questions about the height range prompted the authors to re-examine the uniformity of their argument." HY: "The first arXiv version treated the shrinking range T = Q^{−α}, 0 < α < 1." The manuscript's Note of 25 August (p.7) reports all of this accurately. The sentence "Hua and Yang had it under independent check at the time of this deposit" is not checkable against anything public and should go (F10).

**F35 (B) The description of Hua-Yang's prime side is wrong, and Lemma 4.4's argument is theirs (or coincides with theirs) without acknowledgement.**
Quoted (p.2): "their prime side proceeds by different means: Selberg's family-averaged argument estimate and a zero-density deletion in place of the congruence counting."
HY v2 §7 ("The prime-side second moment") does the congruence counting: table (7.3) lists the four products with "full-family condition" n ≡ m (mod q) and nm ≡ 1 (mod q), "Since n, m ≤ X < q, the first two congruences force n = m"; for the same-sign class, "If n, m ≥ 2 and nm ≡ 1 (mod q), then nm ≥ q + 1", the inner integral "(7.9) |∫ e^{−iu log(nm)}du| ≤ 2/log(nm) ≪ Q^{−1}", the r-integral "∫Φ(r)²dr = 2πbL", and "Inversion modulo q, restricted to [2, X], is a partial permutation; therefore Cauchy-Schwarz gives (7.10) Σ_{nm≡1(q)} a_n a_m ≤ Σ a_n² ≪ L²"; and §7.3 "no n ≤ X meets that congruence. Hence all full-family archimedean-prime mixed terms vanish." That is Lemma 4.4 and step (R6) of the manuscript, step for step (partner ≥ q − 1, weight 2/log(mn), ∫Φ² = 2πbL, involution + AM-GM ≤ Σa_m², the −1 class empty). Selberg's argument estimate and the Hiary-Zhao zero-density theorem serve HY's Section 3 (the family counting formula and the good/bad character split), not their second moment. Two consequences: (i) the sentence on p.2 must be rewritten: HY's second moment is by the same exact orthogonality at X < q; what differs is the denominator/tail machinery (Selberg + zero-density + local-remote shells there; conductor-uniform density + Gevrey tail here) and the height range. (ii) Remark 4.5(iii) says the involution bound replaced a (log qX)³ bound "in the versions of this article through 2.4.5"; HY v2 (24 Aug) already contains the "partial permutation" argument. The manuscript must either attribute the involution step to HY (7.10) or state explicitly that it was found independently and when. A referee who reads both papers will ask.

Alpöge-Furman, arXiv:2608.13637v2 (text layer read; first page, §1.1, §2.3, Lemma 2.1, Prop. 4.3, §5.1-5.2, Props. 5.2-5.5, proof of Theorem B, Remark 6.1, §7.2, Remark 7.2, Appendix A):
- First page: "The mathematical argument in this paper was discovered and written by Claude, an AI developed by Anthropic. The listed authors verified the proof and take responsibility for its content." arXiv v2 19 Aug 2026, "Date: August 21, 2026". As the manuscript says (p.7, p.45).
- Theorem A: 2/3, 5/6; with ψ_MT: 0.67250, 0.83625, c_MT^{−1} = 1/2 + (1/√2)cot(1/√2). Theorem B: "Theorem A holds verbatim for L(s,χ) in place of ζ(s), for any fixed primitive χ"; its proof is six lines ("Propositions 4.1-5.5 and Theorem 5.7 go through with O_q(·) errors"). Remark 6.1: fixed λ < 1 gives H(λ) = 2 − 1/λ − λ/3. §7.2(e): "unconditionally, higher moments add nothing"; ceiling "below 0.6819". Remark 7.2: weights (1 − q/Q)², "1.263... times the number of harmonics (in place of Q²), valid for X ≤ Q^{2−ε}", "raise the admissible bandwidth ... to 3/2", "a Gevrey taper in §2.2 in place of the C² ramp (so that the analogue of Proposition 4.3 holds for T a power of log Q)", "≥ 0.811 simple and on the line and ≥ 0.905 distinct, unconditionally ... the details ... are omitted. This has been checked by independent derivations but is not included in the Lean formalisation". All exactly as the manuscript reports (pp. 5, 7, 24, 39-40). Accurate and fair.
- Prop. 4.3 (Tail): "‖Ẽ‖1 ≪_χ T^{−1/2}", D0 = √T, "‖v_ρ‖² ≤ e^{L/2}C_χ²·h^{−1}D^{−3}", zero density "[Tit86, Thm 9.2]"; Prop. 5.2 with the E1/E2 split, "|K² − K_∞²| = |K_out||K + K_∞| ≤ 2aL²|K_out|", "|E1| ≤ 2L²B²Σ(∫_Iϑ)²", "≤ 10Θ0² + 6C_χΘ0/h ≪ L log L"; (5.7) "|ν_X(τ)| ≤ B + log^+(|τ|/4T), B := l + 4√X"; Prop. 5.3 "M[μ,μ] = 2πbL∫_T^{2T}μ² + O(l² log L)"; Prop. 5.4 "M[P_X,P_X] = (T/π)ΣΛ(n)²/n g(log n) + O_χ(L²X)", D + O1 + O2, "|α_n^±| ≤ πbL", O2 ≪ XL, O1 ≪ L²X via Lemma 2.2 (3π/2). The manuscript's imports (Lemmas 3.4, 4.3, 4.4, Section 6, B.6, B.7) match these statements and proofs; the ported constants 10 and 6/h = 3L/π are the source's (F25 resolved: they come from [1, proof of Prop. 5.2] with Θ0 → Ψ0, C_χ → C2). What the manuscript adds is real: B̄(τ)B̄(τ′) in place of the pointwise B (which is a power of q per character), the family orthogonality in place of Montgomery-Vaughan for the diagonal, and the conductor-uniform density in the tail.

### Section-by-section verdict

- Title/abstract/introduction (pp.1-3): the claim is correct as stated; the abstract's last sentence and the title-page footnote are process residue (F10). The prior-work paragraph misdescribes HY's prime side (F35).
- §1 Setup and statement (pp.4-7): definitions complete and consistent; the ramp-width paragraph (F11), the crossover numerics (F14), the thresholds-versus-ineffectivity contradiction (F3) and footnote 1 (F10) need work. Corollary 1.2 and Remark 1.3 correct; the common-window variant rests on an unproved observation (F26).
- §2 Relation to prior work (p.7): factually accurate against both PDFs except the HY prime-side sentence; written as dated diary notes (F10).
- §3 Zero side (pp.8-13): Lemmas 3.2-3.4 and Cor. 3.5 verified line by line; correct. Lemma 3.1 is a pointer (F4). Constants in Lemma 3.3 lossy but acknowledged in A.1 (F7/F22).
- §4 Trace and second moment (pp.13-17): Lemmas 4.1-4.4 correct. Lemma 4.3's display units unstated (F9); Lemma 4.4's normalisation off by L² in the safe direction (F14); the four-class statement should say where the −1 classes come from (F17).
- §5 Assembly (pp.17-19): correct given §§3-4 and §6; Prop. 5.1 correct, with (f) resting on F24.
- §6 Reduction (R1)-(R6) (pp.19-21): correct in structure; every step re-derived here and consistent with [1]. The (R2) constant issue is F13/F24.
- §7 Uniform transfers (pp.21-23): Props. 7.1-7.3 correct; 7.1 is over-argued (F19); 7.3(b)'s numerical check sentence unclear (F21).
- §8 (pp.23-24): delete (F16).
- §9-10 Part II (pp.24-26): not proved on the page; remove or prove (F15).
- App. A (pp.26-27): A.1-A.4 correct; A.5 is a repository symbol table (F16).
- App. B (pp.27-35): Lemma F correct and genuinely the paper's own contribution; B.6(a) defines the wrong envelope (F24); B.7 correct.
- App. C (pp.35-36): correct, orphaned with Part II (F30).
- App. D (pp.37-42): correct; five pages for a remark (F29).
- App. E (pp.42-45): honest about ineffectivity; Table 1 A8 omits (R2) (F31); the "Uniformity in T" paragraph is used elsewhere as if proved (F26).
- Provenance notes, references (p.45-46): F27, F28, F33, F34.

### Summary

Counts (after retraction of F1, F2): class A: 0. Class B: 6 (F3, F13/F24 counted once, F15, F26, F34, F35). Class C: 17 (F4, F6, F7/F22, F8, F9, F11, F12, F14, F17, F18, F19, F20, F21, F25, F27, F30, F32). Class D: 8 (F5, F10, F16, F23, F28, F29, F31, F33).

Three items I would put first in a referee report:
1. Part II (Sections 9-10, Appendix C): Theorem 10.2 is stated as a theorem and "proved" by a paragraph of undefined terms pointing at private repository files. Remove it (with Appendix C) or prove it. (F15)
2. The end-effect step (R2): Appendix B.6(a) defines the envelope with the Gevrey branch only, while the bound on p.31, Table 3, D.1(v) and Prop. 7.1's proof use the source's polynomial envelope min{L, 2/|r|, C2/(wr²)}. Under the printed definition the "absolute implied constants" are of order 10^4 and the paper's own (R2) bound exceeds the main term at the printed threshold q = 10^{362}; under the polynomial envelope the term is 10^{−4} of the main term there. Fix the definition, make the (R2) term explicit, and reconcile p.5's "explicit" budget and Appendix E's thresholds with the statement that the theorem is ineffective. (F13/F24, F3, F14)
3. Positioning and attribution: Hua-Yang v2 §7 evaluates the family second moment by the same exact orthogonality at X < q and bounds the nm ≡ 1 class by the same inversion-is-an-involution step as Lemma 4.4; the manuscript says their prime side proceeds "by different means ... in place of the congruence counting" and does not mention the coincidence. Rewrite p.2 and attribute or date the involution argument. (F35) Together with this: the paper reads as a development log (version stamp, Section 8, repository file names, dual-numbered citations to a superseded web manuscript); a journal version must be a paper. (F10, F16, F28, F34)

Recommendation, in journal terms: **major revision**.

Mathematics. Part I (Theorem 1.1 and Corollary 1.2) is proved by what is on the page, modulo class-B gaps that are all repairable without new ideas: I re-derived the rank-trace inequality, the block bookkeeping, the tail estimate, the averaged trace, the diagonal and off-diagonal second-moment terms, the decoupling Lemma F and the B.7 remainders, and found no step that is wrong. The argument is a faithful family adaptation of Alpöge-Furman with three genuine additions (the averaged majorant B̄ for the end effects, character orthogonality for the diagonal, the conductor-uniform tail). Against that, the theorem's statement is already contained, with better constants and a wider height range, in Hua-Yang v2 (arXiv, 24 August 2026), whose second moment uses the same prime-side device; the paper's mathematical contribution is therefore an independent, explicit-constant proof of a weaker statement, and it must say so plainly and describe HY correctly. Part II is not a result of this paper and should be removed. With Part II removed, the (R2) envelope fixed, the T-range extension either proved or not used, and the effectivity language made consistent, the mathematics would be at minor-revision level.

Presentation. Not acceptable as submitted: a version stamp and build id, an AI-methodology section, footnotes naming private markdown files and audit directories, a Lean symbol table, dated "notes added" reporting private correspondence, citations to a superseded non-archival manuscript with its own equation numbers, five pages on a variant that is one remark, and 46 pages for a result whose proof (Sections 3-7 plus Appendix B) needs about 20. Keep one AI-use sentence in the acknowledgements and one data-availability paragraph; cut the rest; cite [1] v2 numbers only; write Lemma 3.1 out; state units once; replace the crossover numerics by the p.44 paragraph on accessible q.
