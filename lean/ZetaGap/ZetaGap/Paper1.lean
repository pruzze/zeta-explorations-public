/-
  ZetaGap/Paper1.lean

  Umbrella for the Lean formalization of paper 1. Final result (milestone
  M8, M8Final.lean): `theorem11_M8 : Theorem11`, Theorem 1.1 from the GRH
  statement `DirichletLZerosOnLine` alone, with no hypothesis structure.
  The paragraphs below record each milestone in order.

  Milestone M1: umbrella of the Lean formalization of paper 1
  (after-grh/paper1-arxiv/cgg-family-arxiv.tex): the formal statement of
  Theorem 1.1, the GRH statements of Alpöge's development and the bridge to
  the three forms the paper uses, the hypothesis boundary Paper1Inputs,
  the fully proved assembly Paper1Inputs + GRH => Theorem 7.6 => Theorem 1.1,
  and the algebraic core (Lemmas 4.1, 4.2, 5.3, 7.3, 7.5 at P_θ,
  Proposition 4.16). See PAPER1-M1.md.

  Milestone M2 (PAPER1-M2.md): the comparison weights of Section 6
  (Section6Defs), the Section 6 inputs still carried as hypotheses
  (Section6Inputs), the limits of the uniformity sentence
  (Section6Asymptotics), the masses 𝔪(W_in), 𝔪(W_out) and the Gaussian
  tail bound (Section6Mass), Lemma 2.3(b) and "w ≤ W_out off [−T,T]"
  (Section6Compare), the proofs of the fields `tail` and `count_upper`
  (ZeroCounts), and the assembly over the remaining inputs (Rest).

  Milestone M2b (PAPER1-M2b.md): the explicit formula of Section 6 as the
  single remaining input of that section (ExplicitFormula), Lemma 5.2(c)
  from the vendored digamma facts (EllBound), the Gaussian-smoothed
  indicators with their entire extension, (H) and (H') (Smoothed,
  SmoothedFourier), the Λ-sums of Proposition 6.2 (LambdaSums), the family
  average and the main-term comparison (FamilyAverage), the archimedean
  estimates for W_in and W_out (MainTermBounds), and the two fields of
  Section6Inputs as theorems with the assembly
  `theorem11_of_rest6 : ExplicitFormulaInputs → Paper1InputsRest → Theorem11`
  (Section6Proofs).

  Milestone M3a (PAPER1-M3a.md): Lemma 2.3(c) and the asymptotic clause of
  Lemma 2.3(d) as theorems with the assembly
  `theorem11_of_rest3 : ExplicitFormulaInputs → Paper1InputsRest3 → Theorem11`
  (WeightBounds, Rest3); Lemma 2.3(f) and the first clause of Lemma 2.3(b)
  (WeightTail); w entire and the facts about w̃ (WeightEntire); the functional
  equation in the paper's form X(1−s,χ̄), ℓ_κ, (eq:FEdiff) and Lemma 2.1(a)
  (ContourDefs); the residue theorem on finite rectangles for the integrands
  G₁, G₂ of Proposition 2.4 (ContourIdentity); R₁, I_ν, M₁, M₂ and the
  statement of Proposition 2.4 as a Prop (ContourStatement).

  Milestone M3b (PAPER1-M3b.md): Landau's lemma on discs from the vendored
  Blaschke/Borel–Carathéodory machinery (LandauLemma); the digamma bound
  |ψ(w)| ≪ log(2+|w|) off the real axis and the bound for ℓ_κ (DigammaBound);
  the partial-fraction bound for L'/L near the critical strip and the local
  zero count by Jensen (LogDerivL); the good heights U_j with
  (L'/L)(x ± iU_j) ≪ log²(q(j+6)) (GoodHeights); the vertical line shift and
  the Fourier line shift (LineShift); the explicit formula, Proposition 6.1,
  along Appendix B (EFSetup, EFSeries, EFSummable, EFLines,
  ExplicitFormulaProof) with the assembly
  `theorem11_of_rest3' : Paper1InputsRest3 → Theorem11`.

  Milestone M3c (PAPER1-M3c.md): the strip bound for w and the summability
  of weighted zero sums (WeightStrip); Schwarz reflection L(s̄,χ̄) = conj L(s,χ)
  (LConj); crude bounds for Γ, Γ_ℝ in strips (GammaBounds); the growth of L
  and L' in the critical strip (DerivBound); Lemma 7.3 (`simple_form_holds`,
  SimpleForm) and the absolute convergence of S₁, S₂ (`moments_summable_holds`,
  MomentsSummable) as theorems with exactly the field types, and the capstone
  `theorem11_of_moments : MomentsInput → Theorem11` over the single field
  `moments` (MomentsInput).

  Milestone M4a (PAPER1-M4a.md): Proposition 2.4 (the contour identity) as a
  theorem, `contour_identity_holds : ContourIdentityProp`, with the strong form
  `contour_identity_strong : ContourIdentityStrong` carrying the absolute
  convergence of S₁, S₂ and the integrability of the line integrands: the growth
  bounds on the strip −1/2 ≤ Re s ≤ 3/2 (StripBounds); the strip majorant, the
  horizontal segments and the limit of the rectangle identities (ContourMajorant);
  the reflection s ↦ 1−s of the left line, I₂(χ̄) = conj I₂(χ), the bounds and the
  integrability of the integrands (ContourLines); the regularised H, its shift to
  Re s = 1/2 and the real form M₁ + M₂ (ContourH); the two identities and the
  capstone (ContourProof).

  Milestone M4b (PAPER1-M4b.md): Section 3, the kernels. Lemma 3.1 with the
  paper's constants and its extension to every a > 0 through Euler's limit
  formula (KernelGamma); Lemma 2.3(a), second and third clauses (WeightVertical);
  the kernels V_±, W_±, Ŵ_±, W, Ŵ and Lemma 3.2 — absolute convergence on every
  line Re s = c' > 0, independence of c', |V_±(r)| ≤ 𝒜_±(c')(2πr)^{−c'}, the
  explicit bounds (eq:Vbounds), continuity, Mellin convergence for Re z > 0 —
  Theorem 3.5(i) and the conjugation relations (KernelDefs); Euler's integral
  with a complex scale ∫_0^∞ t^{a−1}e^{−λt}dt = Γ(a)λ^{−a} by the identity theorem
  (GammaIntegralComplex); Proposition 3.3, the Mellin–Barnes representation of
  Ŵ_±, with Ŵ_±(1) = (2π)^{-1}∫ w/(1+e^{∓2πτ}) and Ŵ(1) = 𝔪(w) (KernelBarnes);
  Lemma 3.6(a) with the constant 7/2, the ratio ρ(u,τ) and the identity (eq:W1u)
  of Proposition 3.7 (KernelRatio); Theorem 3.5(ii) on |t| ≤ 1 (KernelSmallT).
  Not formalised at M4b (done in M4c and M4d, below): Proposition 3.4, Theorem 3.5(ii) on |t| ≥ 1 and (iii), Lemma
  3.6(b), the bounds of Proposition 3.7 (PAPER1-M4b.md).

  Milestone M4c (PAPER1-M4c.md): Lemma 3.6(b) with an explicit constant
  (KernelRatioBound); the bounds of Proposition 3.7 (KernelNearOne); Lemma 2.3(e),
  identity and bounds (WeightFourier, WeightFourierBounds); Proposition 3.4(a), (b)
  (KernelReal, KernelRealB).

  Milestone M4d (PAPER1-M4d.md): the end of Section 3. The functions φ_j, ŵ ∈ C^∞,
  the Gaussian envelope and the absolute convergence of ∫ φ a^s (KernelPhi); the
  three integrations by parts and (eq:ibp) on 0 < Re z < 1 (KernelIBP); the
  analyticity of I_±^{(3)} and the continuation of (eq:ibp) to 0 < Re z < 4
  (KernelAnalytic); Theorem 3.5(ii) on |t| ≥ 1 with the explicit constant, 𝒦, and
  the assembly for all t, `What_bound` (KernelLargeT); 𝒦 ≤ q^{7/ω²} under the
  standing assumptions (KernelKcal); Theorem 3.5(iii) by Mellin inversion
  (KernelInversion). With this, Section 3 is formalised.

  Milestone M6a (PAPER1-M6a.md): the start of Section 4, "The discrete sums". The
  Gauss-sum form (eq:X) of X(1−s,χ̄) from the Gamma-quotient form by the duplication and
  reflection formulas (S4FunctionalEq); Proposition prop:exact — the term-by-term
  integration on Re s = 3/2 and the identification of the inner integrals with V_± (S4Exact),
  the sum over the non-principal characters by Lemmas 4.1, 4.2 and W_± = e(±r)V_±, giving
  the paper's formula `exact_formula` (S4ExactSum); the coefficients a_ν = Λ*log,
  −Λ*log*log*b and the pointwise bounds of Lemma lem:coef (S4Coef); the sums over n ≤ x
  through the divisor-sum exchange (S4CoefSums) and the tail over n > x by dyadic blocks
  (S4CoefTail).

  Milestone M6a, completion (PAPER1-M6a-completion.md): Proposition prop:Eprime, the bound
  |E'_ν| ≤ EC · B_P · B_ν · e^{1/σ²} y (1+T)^{3/2} L^5 for the second line of Proposition
  prop:exact, for a general coefficient with ‖a(n)‖ ≤ B τ₃(n) log³ n and for a₁, a₂
  (S4Eprime); Lemmas lem:B and lem:C restated in the paper's terms (integers n, k, k̄, the
  conjugate character χ̄ = star χ, e(n k̄/q) as a complex exponential) and derived from M1's
  Lemmas 4.1, 4.2 (S4BC).

  Milestone M6b (PAPER1-M6b.md): Section 4 continued. The identification I = I_ν of the
  sentence after Proposition prop:exact, from the Dirichlet series Σ a₁χn^{−s} = (L'/L)L' and
  Σ a₂χn^{−s} = (L'/L)L'²M on Re s > 1 (`Iexact_a1_eq_I1`, `Iexact_a2_eq_I2`), the permutation
  χ ↦ χ̄ (`sum_I1_inv`), Main_ν, E_ν and (eq:split) for ν = 1, 2 (`split_one`, `split_two`)
  (S4Split); the Ramanujan sum c_M(1) = μ(M), the Gauss sum of an induced character in the
  coprime case, the expansion of e(a/N) over the characters and their reindexing by conductor
  (S4GaussInduced); Lemma lem:delta, (eq:pointwise) proved without the citation of [CGG], and
  (eq:delta) with equality for d ∣ k/K (S4Delta); (eq:decomp) and E_ν through it (S4Decomp);
  the first display of the proof of Proposition prop:nonprincipal, the Mellin representation
  of the N-column on Re s = 3/2 (S4ColumnMellin).

  Milestone M5a (PAPER1-M5a.md): the start of Section 5. γ_κ, Ξ (as the entire
  function π^{κ/2}Λ_sym, equal to γ_κ L off the poles of Γ), G, s₁, s₂, g_κ, 𝒱_κ, 𝒳_κ,
  the pole location of g_κ and the independence of the line Re u = c' > 0 (S5Defs);
  two-sided Stirling bounds for |Γ(a+iy)| on compact a-ranges (S5Stirling);
  Lemma lem:stirling(a) (S5GBound), (b) (S5XBound) and its last clause, the decay
  of 𝒱_κ (S5VBound); Lemma lem:orth (S5Orth); the shift of a vertical line across
  a simple pole (S5PoleShift); a growth bound for Ξ on −2 ≤ Re s ≤ 3 (S5XiBound);
  Proposition prop:afe for non-principal χ to a prime modulus (S5AFE).

  Milestone M5b (PAPER1-M5b.md): Lemma lem:zetaRH as the hypothesis structure
  ZetaRHBounds, section-neutral for Sections 4 and 5, with the consequence
  ζ(s) ≠ 0 on Re s > 1/2 (ZetaRH); the j-fold divisor function τ_j and the
  divisor bound τ_j(n) ≪ n^ε (S5Divisor); Lemma lem:G, both clauses (S5LemG); the
  Perron integral (2πi)^{−1}∫_{(c)} x^z z^{−j−1}dz = 1_{x>1}(log x)^j/j! by Mellin
  inversion (S5Perron); P̂ and the Mellin form of the mollifier coefficients b(h)
  used in the proof of Lemma lem:Ssum (S5BMellin).

  Milestone M5c (PAPER1-M5c.md): Lemma lem:Ssum(b) from ZetaRHBounds. The holomorphic
  function 1/ζ (value 0 at s = 1, holomorphic there unconditionally and on Re s > 1/2
  under ZetaRHBounds), its bound C(ε)(|Im s|+3)^ε, the finite Euler factor
  E_d(s) = ∏_{p|d}(1 − p^{−s}) and Σ_{(m,d)=1} μ(m)m^{−s} = E_d(s)^{−1}ζ(s)^{−1} (S5ZetaInv);
  S(ξ,η) and its decomposition S = Σ_{d≤y} J_{1+ξ+η}(d)U_d(ξ)U_d(η) over common divisors
  (S5SsumDecomp); U_d(ξ) as a Mellin integral on Re z = 1 (S5SsumMellin); the shift to
  Re z = δ, the bound for U_d, the trivial bound and Lemma lem:Ssum(b) (S5SsumBound);
  the trivial bound |S(ξ,η)| ≪ L³ for |Re ξ|, |Re η| ≤ C/L of line 1803 (S5SsumTrivial);
  the bound q^{−1/4}y^ε for the two remaining integrals on Re u = −1/4 in the proof of
  Theorem thm:twisted, with a polynomial bound for ζ on 1/4 ≤ Re s ≤ 3/4 in place of the
  convexity bound (S5Remaining); the shift of D_κ and D*_κ to Re u = −1/4 with the
  entire function Z(s) = (s−1)ζ(s), the cancellation of the residues at the poles of ζ,
  and D_κ + 𝒳_κD*_κ = 𝓜_κ + O(q^{−1/4}y^ε) for α+β ≠ 0 (S5DShift).

  Milestone M5d (PAPER1-M5d.md): Theorem thm:twisted. Φ_κ, the terms of its expansion, the
  character-sum coefficients and the extension 𝓜_κ^ext of 𝓜_κ (S5TwistDefs); Φ_κ = Σ(α,β) +
  𝒳_κΣ(−β,−α) by Proposition prop:afe, the mollifiers and Lemma lem:orth, and the split into
  diagonal and rest (S5TwistExpand); the diagonal is D_κ (S5TwistDiag); the off-diagonal part by
  Lemma lem:G (S5TwistOff); the restored terms q ∣ l (S5TwistRest); the assembly
  `thm_twisted` and 𝓜_κ^ext = 𝓜_κ for α+β ≠ 0 (S5Twisted); the holomorphy of 𝓜_κ^ext and Φ_κ
  in (α,β) (S5TwistHolo). Lemma lem:trivial for |t| ≤ q (S5TrivialPrep, S5TorusCauchy,
  S5Trivial).

  Milestone M5e (PAPER1-M5e.md): the end of Section 5 (partial). Lemma lem:trivial in full:
  L(1/2+it,χ) and L'(1/2+it,χ) by partial summation for Mathlib's LFunction (S5LPartial), the
  range |t| > q, the finitely many q with L < 24 by continuity, and the assembly `lemTrivial`
  (S5TrivialFull). Lemma lem:Ssum(a): the definitions (H, the Euler product A, ζ_reg, the main
  term; S5SsumADefs), S as a double Mellin integral (S5SsumDouble), the Euler product
  H = ζ(1+z+w)A and the analytic properties of A (S5SsumEuler), contour tools (S5SsumAKit,
  S5SsumAKitB), the double line shift (S5SsumShiftB, S5SsumShift), the 1/(z+w) part with the
  main term (S5SsumAP1), the ζ_reg part (S5SsumAP2), the assembly (S5SsumAPrep, S5SsumA).
  Lemma lem:Mstar: 𝓜* and (eq:Mstar0) (S5MstarDefs, S5Mstar), 𝒳_κ = e^{−(a+b)}(1 + O(log/L))
  (S5XAsymp), auxiliary facts (S5MstarAux), the Cauchy steps (S5MstarCauchy) and the lemma
  (S5MstarMain). Theorem thm:cont: the pointwise core, Σ_χ ℓ³|LM|² and Σ_χ ℓ|L'M|² at height t
  (S5ContPoint); the integration against the weight, the complement |t| > T+1 and the choice of
  q₀ (S5ContB), and the theorem `thm_cont` (S5Cont).

  Milestone M6c (PAPER1-M6c.md): Section 4.4, the non-principal characters. Φ, κ, b for a
  general length y, B, F₁, F₂ (S4NPDefs); Lemma lem:lindelof with its literature part (the
  bounds for |L|^{±1}, Titchmarsh §14.2 for L(s,ψ)) carried as `LindelofBounds` and the
  derivative clauses proved by Cauchy's estimate (S4Lindelof); |τ(ψ̄)| = K^{1/2} for primitive ψ
  modulo composite K, the count of primitive characters, κ(h) ≪ h^ε and the bounds for Φ
  (S4Kappa); Theorem thm:mollsum, by Perron and a pole-free line shift (S4Mollsum);
  (eq:shift) and the factorisations of A₁, A₂ on Re s > 1 (S4Shift); Proposition prop:Anu,
  continuation and bound (S4AnuDefs, S4Anu); Proposition prop:nonprincipal (S4Nonprincipal).

  Milestone M6d (PAPER1-M6d.md): Section 4.5, the principal characters (partial). Lemma
  lem:Dnu: D_ν(s;l,k'), Φ_h, B(s;h;e), F₁, F₂ and the closed forms, equal to the series on
  Re s > 1 through the Section 4.4 factorisation at the principal character (S4DnuDefs);
  holomorphy on {Re s > 1/2} ∖ {1}, the pole of order at most 3 (ν = 1) and 5 (ν = 2) at s = 1
  (S4Dnu) and the bound, with Theorem thm:mollsum at the character modulo 1 (S4DnuBound), all
  under `ZetaRHBounds`; (eq:Main2) (S4Main2); the residue as a circle integral, the line shift
  across a pole of finite order and the Taylor expansion with holomorphic remainder
  (S4Residue); Proposition prop:reduction: the Mellin step on Re s = 3/2 (S4RedMellin), the
  shift to Re s = 1/2+2ε (S4RedShift), the k,l-sum estimate (S4KLSum) and the proposition
  (S4Reduction); Proposition prop:Q for every admissible P (S4PropQ); the first step of the
  proof of Theorem thm:principal, the Taylor expansion of Ŵ at s = 1 (S4PrincipalTaylor).
  Proposition prop:euler, Lemma lem:scaling and the rest of Theorem thm:principal are open.

  Milestone M6e (PAPER1-M6e.md): Section 4.5, the end (partial). Proposition prop:euler: the
  definitions (S4EulerDefs); 𝒢_f = ∏_p E_p for multiplicative f where 𝒢_f converges absolutely
  (S4EulerGf); f^{(ν)}, their local factors and values at primes, absolute convergence for
  Re s ≥ 6/5, and the Euler products of Z^{(ν)} (S4EulerNu); |Z_p| ≥ c, A_p = 1 + O(p^{−7/5}),
  A_q = 1 + O(q^{−4/5}) on ℛ and A_p = 1 at the point (S4EulerLocal); A^{(ν)} absolutely
  convergent, bounded and holomorphic (along holomorphic parametrisations) on ℛ,
  A^{(ν)} = 1 + O(q^{−4/5}) at the point, 𝒢_{f^{(ν)}} = Z^{(ν)}A^{(ν)} (S4Euler). For
  Lemma lem:scaling: an unconditional bound |ζ(s)| ≤ C(|t|+3)^{1−σ₀} on σ ≥ σ₀, |s−1| ≥ δ in
  place of the convexity bound (S4ZetaStrip); the models Z₀^{(ν)} and (eq:H) (S4ScalingModel);
  the final rescaling step: the iterated circle integrals of the models equal qL^{ν+1−i}Q_ν^{(i)}
  with the committed Q1, Q2 (S4ScalingRes).
  Theorem thm:principal, conditional on the conclusion of Lemma lem:scaling carried as the
  hypothesis `ScalingConclusion θ P` (S4Principal). (eq:D1int), (eq:D2int) and Lemma
  lem:scaling are open.

  Milestone M6f (PAPER1-M6f.md): Section 4.5 finished. (eq:D1int), (eq:D2int): the Perron
  formula for b and 𝒟 as a w-line integral of 𝒢 (S4ScalingPerron), (eq:gen) with the derivatives
  as Cauchy integrals (S4ScalingCauchy1, S4ScalingCauchy2), the integrands with regularised
  reciprocals of ζ (S4ScalingDefs, S4ScalingInt1, S4ScalingInt2) and the analytic continuation in
  s (S4ScalingRegion, S4ScalingCont1, S4ScalingInt2). Lemma lem:scaling: generic tools
  (parameter integrals S4ScalingParam; line shifts across a disc of singularities and a further
  simple pole S4ScalingShift, S4ScalingShift2; S4ScalingTools2), local estimates
  (S4ScalingLocal), ν = 1 (S4ScalingMain1, `scaling_nu1`), ν = 2 (S4ScalingCirc2,
  S4ScalingMain2a, S4ScalingLines2, S4ScalingMain2, `scaling_nu2`). `scalingConclusion_holds`
  proves `ScalingConclusion θ P` from `ZetaRHBounds` for θ > 0, P(0) = 0, and `thmPrincipal_RH`
  is thm:principal carrying only `ZetaRHBounds` (S4ScalingFinal).

  Milestone M7 (PAPER1-M7.md): Section 7, the assembly of Theorem 7.2. Lemma lem:R1: the
  coefficients β₀, β₁, β₂ and the parity sums (M7R1Defs); the Dirichlet series of LM, L'M,
  (L'/L)L'M on Re s > 1, the coefficient bounds, Lemma lem:orth with b = 1 as a bound, and the
  tail sum (M7R1Series); ℓ_κ on Re s = 3/2 and the shift of ∫ ℓ_κ² w̃ from Re s = 3/2 to
  Re s = 1/2 (M7R1Shift); the integrals against w split at |t| = T + 1 (M7R1Weight); the lemma
  (M7R1, `lemR1_M7`). The asymptotics in q: e^{c/σ²} = q^{c/ω²}, 7/ω² → 0, log(T+e⁴) = o(L)
  in the window, q^{1−δ}L^D = o(q), admissibility of σ(q) (M7Asymp). Theorem 7.2 and the
  trust boundary `momentsInput_of_bounds`, `theorem11_of_bounds`: ZetaRHBounds,
  LindelofBounds and the conclusion of Lemma lem:scaling imply MomentsInput and Theorem11
  (M7Moments). Composed with M6f's `scalingConclusion_holds`: `theorem11_of_RHbounds`,
  Theorem 1.1 from `ZetaRHBounds` and `LindelofBounds` alone (M7Final).

  Milestone M8 (PAPER1-M8.md): the two hypothesis structures discharged. The complex-analytic
  core of Titchmarsh §14.2: a holomorphic logarithm on a zero-free disc, Borel–Carathéodory
  and three circles (from Mathlib's three-lines theorem), `lindelof_core_M8` (M8Core);
  Dirichlet-series and polynomial bounds for L(s,χ) (M8Dirichlet); `lindelofBounds_holds`,
  unconditional (M8Lindelof); `zetaRHBounds_of_GRH` and `zetaRHBounds_of_riemannHypothesis_M8`
  (M8Zeta); `theorem11_M8 : Theorem11`, i.e. GRH ⇒ the conclusion of Theorem 1.1, with no
  hypothesis structure (M8Final).
-/
import ZetaGap.Paper1.GRHStatements
import ZetaGap.Paper1.Defs
import ZetaGap.Paper1.Statement
import ZetaGap.Paper1.GRHBridge
import ZetaGap.Paper1.CauchySchwarz
import ZetaGap.Paper1.Proportion
import ZetaGap.Paper1.Standing
import ZetaGap.Paper1.Inputs
import ZetaGap.Paper1.Assembly
import ZetaGap.Paper1.CharacterSums
import ZetaGap.Paper1.Residues
import ZetaGap.Paper1.Section6Defs
import ZetaGap.Paper1.Section6Inputs
import ZetaGap.Paper1.Section6Asymptotics
import ZetaGap.Paper1.Section6Mass
import ZetaGap.Paper1.Section6Compare
import ZetaGap.Paper1.ZeroCounts
import ZetaGap.Paper1.Rest
import ZetaGap.Paper1.ExplicitFormula
import ZetaGap.Paper1.EllBound
import ZetaGap.Paper1.Smoothed
import ZetaGap.Paper1.SmoothedFourier
import ZetaGap.Paper1.LambdaSums
import ZetaGap.Paper1.FamilyAverage
import ZetaGap.Paper1.MainTermBounds
import ZetaGap.Paper1.Section6Proofs
import ZetaGap.Paper1.WeightBounds
import ZetaGap.Paper1.Rest3
import ZetaGap.Paper1.WeightTail
import ZetaGap.Paper1.WeightEntire
import ZetaGap.Paper1.ContourDefs
import ZetaGap.Paper1.ContourIdentity
import ZetaGap.Paper1.ContourStatement
import ZetaGap.Paper1.LandauLemma
import ZetaGap.Paper1.DigammaBound
import ZetaGap.Paper1.LogDerivL
import ZetaGap.Paper1.GoodHeights
import ZetaGap.Paper1.LineShift
import ZetaGap.Paper1.EFSetup
import ZetaGap.Paper1.EFSeries
import ZetaGap.Paper1.EFSummable
import ZetaGap.Paper1.EFLines
import ZetaGap.Paper1.ExplicitFormulaProof
import ZetaGap.Paper1.WeightStrip
import ZetaGap.Paper1.LConj
import ZetaGap.Paper1.GammaBounds
import ZetaGap.Paper1.DerivBound
import ZetaGap.Paper1.SimpleForm
import ZetaGap.Paper1.MomentsSummable
import ZetaGap.Paper1.MomentsInput
import ZetaGap.Paper1.StripBounds
import ZetaGap.Paper1.ContourMajorant
import ZetaGap.Paper1.ContourLines
import ZetaGap.Paper1.ContourH
import ZetaGap.Paper1.ContourProof
import ZetaGap.Paper1.KernelGamma
import ZetaGap.Paper1.WeightVertical
import ZetaGap.Paper1.KernelDefs
import ZetaGap.Paper1.GammaIntegralComplex
import ZetaGap.Paper1.KernelBarnes
import ZetaGap.Paper1.KernelRatio
import ZetaGap.Paper1.KernelSmallT
import ZetaGap.Paper1.KernelRatioBound
import ZetaGap.Paper1.KernelNearOne
import ZetaGap.Paper1.WeightFourier
import ZetaGap.Paper1.WeightFourierBounds
import ZetaGap.Paper1.KernelReal
import ZetaGap.Paper1.KernelRealB
import ZetaGap.Paper1.KernelPhi
import ZetaGap.Paper1.KernelIBP
import ZetaGap.Paper1.KernelAnalytic
import ZetaGap.Paper1.KernelLargeT
import ZetaGap.Paper1.KernelKcal
import ZetaGap.Paper1.KernelInversion
import ZetaGap.Paper1.S4FunctionalEq
import ZetaGap.Paper1.S4Exact
import ZetaGap.Paper1.S4ExactSum
import ZetaGap.Paper1.S4Coef
import ZetaGap.Paper1.S4CoefSums
import ZetaGap.Paper1.S4CoefTail
import ZetaGap.Paper1.S4Eprime
import ZetaGap.Paper1.S4BC
import ZetaGap.Paper1.S4Split
import ZetaGap.Paper1.S4GaussInduced
import ZetaGap.Paper1.S4Delta
import ZetaGap.Paper1.S4Decomp
import ZetaGap.Paper1.S4ColumnMellin
import ZetaGap.Paper1.S5Defs
import ZetaGap.Paper1.S5Stirling
import ZetaGap.Paper1.S5Orth
import ZetaGap.Paper1.S5PoleShift
import ZetaGap.Paper1.S5XiBound
import ZetaGap.Paper1.S5GBound
import ZetaGap.Paper1.S5AFE
import ZetaGap.Paper1.S5XBound
import ZetaGap.Paper1.S5VBound
import ZetaGap.Paper1.ZetaRH
import ZetaGap.Paper1.S5Divisor
import ZetaGap.Paper1.S5LemG
import ZetaGap.Paper1.S5Perron
import ZetaGap.Paper1.S5BMellin
import ZetaGap.Paper1.S5ZetaInv
import ZetaGap.Paper1.S5SsumDecomp
import ZetaGap.Paper1.S5SsumMellin
import ZetaGap.Paper1.S5SsumBound
import ZetaGap.Paper1.S5SsumTrivial
import ZetaGap.Paper1.S5Remaining
import ZetaGap.Paper1.S5DShift
import ZetaGap.Paper1.S4NPDefs
import ZetaGap.Paper1.S4Lindelof
import ZetaGap.Paper1.S4Kappa
import ZetaGap.Paper1.S4Mollsum
import ZetaGap.Paper1.S4Shift
import ZetaGap.Paper1.S4AnuDefs
import ZetaGap.Paper1.S4Anu
import ZetaGap.Paper1.S4Nonprincipal
import ZetaGap.Paper1.S5TwistDefs
import ZetaGap.Paper1.S5TwistExpand
import ZetaGap.Paper1.S5TwistRest
import ZetaGap.Paper1.S5TwistDiag
import ZetaGap.Paper1.S5TwistOff
import ZetaGap.Paper1.S5Twisted
import ZetaGap.Paper1.S5TwistHolo
import ZetaGap.Paper1.S5TrivialPrep
import ZetaGap.Paper1.S5TorusCauchy
import ZetaGap.Paper1.S5Trivial
import ZetaGap.Paper1.S4DnuDefs
import ZetaGap.Paper1.S4Dnu
import ZetaGap.Paper1.S4DnuBound
import ZetaGap.Paper1.S4Main2
import ZetaGap.Paper1.S4Residue
import ZetaGap.Paper1.S4RedMellin
import ZetaGap.Paper1.S4RedShift
import ZetaGap.Paper1.S4KLSum
import ZetaGap.Paper1.S4Reduction
import ZetaGap.Paper1.S4PropQ
import ZetaGap.Paper1.S4PrincipalTaylor
import ZetaGap.Paper1.S5LPartial
import ZetaGap.Paper1.S5TrivialFull
import ZetaGap.Paper1.S5SsumADefs
import ZetaGap.Paper1.S5SsumDouble
import ZetaGap.Paper1.S5SsumEuler
import ZetaGap.Paper1.S5SsumAKit
import ZetaGap.Paper1.S5SsumAKitB
import ZetaGap.Paper1.S5SsumShiftB
import ZetaGap.Paper1.S5SsumShift
import ZetaGap.Paper1.S5SsumAP1
import ZetaGap.Paper1.S5SsumAP2
import ZetaGap.Paper1.S5SsumAPrep
import ZetaGap.Paper1.S5SsumA
import ZetaGap.Paper1.S5MstarDefs
import ZetaGap.Paper1.S5Mstar
import ZetaGap.Paper1.S5MstarAux
import ZetaGap.Paper1.S5MstarCauchy
import ZetaGap.Paper1.S5XAsymp
import ZetaGap.Paper1.S5MstarMain
import ZetaGap.Paper1.S5ContPoint
import ZetaGap.Paper1.S5ContB
import ZetaGap.Paper1.S5Cont
import ZetaGap.Paper1.S4EulerDefs
import ZetaGap.Paper1.S4EulerGf
import ZetaGap.Paper1.S4EulerNu
import ZetaGap.Paper1.S4EulerLocal
import ZetaGap.Paper1.S4Euler
import ZetaGap.Paper1.S4ZetaStrip
import ZetaGap.Paper1.S4ScalingModel
import ZetaGap.Paper1.S4ScalingRes
import ZetaGap.Paper1.S4Principal
import ZetaGap.Paper1.S4ScalingDefs
import ZetaGap.Paper1.S4ScalingParam
import ZetaGap.Paper1.S4ScalingRegion
import ZetaGap.Paper1.S4ScalingLocal
import ZetaGap.Paper1.S4ScalingPerron
import ZetaGap.Paper1.S4ScalingCauchy1
import ZetaGap.Paper1.S4ScalingCauchy2
import ZetaGap.Paper1.S4ScalingShift
import ZetaGap.Paper1.S4ScalingShift2
import ZetaGap.Paper1.S4ScalingInt1
import ZetaGap.Paper1.S4ScalingCont1
import ZetaGap.Paper1.S4ScalingMain1
import ZetaGap.Paper1.S4ScalingInt2
import ZetaGap.Paper1.S4ScalingCirc2
import ZetaGap.Paper1.S4ScalingTools2
import ZetaGap.Paper1.S4ScalingMain2a
import ZetaGap.Paper1.S4ScalingLines2
import ZetaGap.Paper1.S4ScalingMain2
import ZetaGap.Paper1.S4ScalingFinal
import ZetaGap.Paper1.M7R1Defs
import ZetaGap.Paper1.M7R1Series
import ZetaGap.Paper1.M7R1Shift
import ZetaGap.Paper1.M7R1Weight
import ZetaGap.Paper1.M7R1
import ZetaGap.Paper1.M7Asymp
import ZetaGap.Paper1.M7Moments
import ZetaGap.Paper1.M7Final
import ZetaGap.Paper1.M8Core
import ZetaGap.Paper1.M8Dirichlet
import ZetaGap.Paper1.M8Lindelof
import ZetaGap.Paper1.M8Zeta
import ZetaGap.Paper1.M8Final
