/-
  ZetaGap/Paper1/S4Lindelof.lean -- Lemma lem:lindelof of paper 1 (Section 4.4, lines 932-953 of
  `after-grh/paper1-arxiv/cgg-family-arxiv.tex`; milestone M6c).

  The lemma (lines 932-942):

    Let ψ be a non-principal character modulo K ≥ 2 with L(s,ψ) ≠ 0 for Re s > 1/2, put
    X := K(|t|+3), and let 0 < ε ≤ 1/16. There is C_L(ε), depending only on ε, such that
    |L(s,ψ)| ≤ C_L(ε)X^ε and |L(s,ψ)|^{−1} ≤ C_L(ε)X^ε for σ ≥ 1/2+ε, and, for σ ≥ 1/2+2ε and
    j ≤ 3, |L^{(j)}(s,ψ)|, |(1/L)^{(j)}(s,ψ)| ≤ j! ε^{−j} C_L(ε)(2X)^ε and
    |(L'/L)(s,ψ)| ≤ ε^{−1} C_L(ε)² (2X)^{2ε}.

  Its proof (lines 944-953) has two parts: (a) the first two bounds, by "the proof of
  [Titchmarsh, §14.2, Theorem 14.2] applied to L(s,ψ) uniformly in K", and (b) "the derivatives
  follow from Cauchy's formula on circles of radius ε". Part (a) is a literature input; per
  the rules of the formalization it is carried as the hypothesis structure `LindelofBounds`
  (one field, exactly the first two bounds, with the paper's quantifier order: one constant
  for each ε, uniform in K, ψ and s), and it is not proved in this file (milestone M8 proves
  it unconditionally: `lindelofBounds_holds` in M8Lindelof.lean). Part (b) is proved:
  `lemLindelof` derives every clause of the lemma from `LindelofBounds` by Mathlib's Cauchy
  estimate `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le` on the circle
  |z − s| = ε (which lies in σ ≥ 1/2+ε, and on which K(|Im z|+3) ≤ 2X).

  `LindelofBounds` does not follow from `ZetaRHBounds` (ZetaRH.lean, Lemma lem:zetaRH): that
  structure is about ζ, this one about L(s,ψ) for ψ non-principal. It is the Lindelöf-type
  consequence of the Riemann hypothesis for L(s,ψ), which every consumer also assumes
  (the hypothesis "L(s,ψ) ≠ 0 for Re s > 1/2" is part of each clause, as in the paper).

  Junk values. ψ ≠ 1, so `LFunction ψ` is entire (`differentiable_LFunction`) and no pole
  junk occurs. `(LFunction ψ s)⁻¹` is evaluated only at Re s > 1/2, where the hypothesis gives
  L(s,ψ) ≠ 0, so it is the genuine 1/L; there 1/L is holomorphic, so its `iteratedDeriv` is the
  genuine derivative. `X = K(|t|+3) ≥ 6 > 0`, so the real powers have positive base.

  Truth of `LindelofBounds`: proved unconditionally in milestone M8, `lindelofBounds_holds`
  (M8Lindelof.lean). Each clause assumes L(s,ψ) ≠ 0 on Re s > 1/2 for the ψ at hand, so
  log L(s,ψ) is holomorphic there and Titchmarsh's Borel–Carathéodory/three-circles argument
  with a polynomial bound for L(s,ψ) gives the bounds; the M8 proof applies it to L(s,ψ)
  itself, for every ψ ≠ 1, and needs no reduction of an imprimitive ψ to its primitive
  character. (Until M8 this paragraph sketched such a reduction through the Euler factors
  at p ∣ K; that route was not taken.)

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4NPDefs

open DirichletCharacter Complex Metric

namespace ZetaGap.Paper1

/-- **The literature input of Lemma lem:lindelof** (lines 932-940, proof lines 944-950):
    for each 0 < ε ≤ 1/16 there is C_L(ε) such that for every non-principal ψ modulo K ≥ 2 with
    L(s,ψ) ≠ 0 on Re s > 1/2 and every s with σ ≥ 1/2+ε, |L(s,ψ)| ≤ C_L(ε)X^ε and
    |L(s,ψ)|^{−1} ≤ C_L(ε)X^ε, X = K(|t|+3). A hypothesis structure (Titchmarsh §14.2 for
    L(s,ψ)), carried as a hypothesis by its consumers; proved unconditionally by `lindelofBounds_holds`
    (M8Lindelof.lean); see the file header. -/
structure LindelofBounds : Prop where
  bound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 16 → ∃ C : ℝ, ∀ (K : ℕ) [NeZero K]
    (ψ : DirichletCharacter ℂ K), 2 ≤ K → ψ ≠ 1 → (∀ s : ℂ, 1 / 2 < s.re → LFunction ψ s ≠ 0) →
    ∀ s : ℂ, 1 / 2 + ε ≤ s.re →
      ‖LFunction ψ s‖ ≤ C * ((K : ℝ) * (|s.im| + 3)) ^ ε ∧
      ‖(LFunction ψ s)⁻¹‖ ≤ C * ((K : ℝ) * (|s.im| + 3)) ^ ε

/-- On the circle |z − s| = ε: K(|Im z|+3) ≤ 2K(|Im s|+3), for 0 < ε ≤ 3. -/
theorem X_sphere_le {K : ℝ} (hK : 0 ≤ K) {ε : ℝ} (hε3 : ε ≤ 3) {s z : ℂ} (hz : ‖z - s‖ ≤ ε) :
    K * (|z.im| + 3) ≤ 2 * (K * (|s.im| + 3)) := by
  have h1 : |z.im - s.im| ≤ ε := by
    have := abs_im_le_norm (z - s); rw [sub_im] at this; linarith
  have h2 : |z.im| ≤ |s.im| + ε := by
    have := abs_sub_abs_le_abs_sub z.im s.im; linarith
  have h3 : 0 ≤ |s.im| := abs_nonneg _
  nlinarith

/-- On the circle |z − s| = ε: Re z ≥ Re s − ε. -/
theorem re_sphere_ge {ε : ℝ} {s z : ℂ} (hz : ‖z - s‖ ≤ ε) : s.re - ε ≤ z.re := by
  have := abs_re_le_norm (z - s); rw [sub_re] at this
  have := neg_abs_le (z.re - s.re); linarith

/-- (X_z)^ε ≤ (2X)^ε on the circle |z − s| ≤ ε. -/
theorem X_rpow_sphere_le {K : ℕ} {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 3) {s z : ℂ}
    (hz : ‖z - s‖ ≤ ε) :
    ((K : ℝ) * (|z.im| + 3)) ^ ε ≤ (2 * ((K : ℝ) * (|s.im| + 3))) ^ ε :=
  Real.rpow_le_rpow (by positivity) (X_sphere_le (Nat.cast_nonneg K) hε3 hz) hε.le

/-- **Lemma lem:lindelof** (lines 932-942), all clauses, from `LindelofBounds`: for
    0 < ε ≤ 1/16 there is C ≥ 0 such that for every non-principal ψ modulo K ≥ 2 with
    L(s,ψ) ≠ 0 on Re s > 1/2, with X = K(|t|+3):
    (i) |L(s,ψ)| ≤ C X^ε and |1/L(s,ψ)| ≤ C X^ε for σ ≥ 1/2+ε;
    (ii) |L^{(j)}(s,ψ)| ≤ j! ε^{−j} C (2X)^ε and |(1/L)^{(j)}(s,ψ)| ≤ j! ε^{−j} C (2X)^ε for
         σ ≥ 1/2+2ε and every j (the paper states j ≤ 3);
    (iii) |(L'/L)(s,ψ)| ≤ ε^{−1} C² (2X)^{2ε} for σ ≥ 1/2+2ε, and L(s,ψ) ≠ 0 there.
    Hypothesis: `LindelofBounds` (part (a) of the paper's proof); part (b), Cauchy's formula,
    is proved. -/
theorem lemLindelof (hL : LindelofBounds) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 16) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) [NeZero K] (ψ : DirichletCharacter ℂ K), 2 ≤ K → ψ ≠ 1 →
      (∀ s : ℂ, 1 / 2 < s.re → LFunction ψ s ≠ 0) →
      (∀ s : ℂ, 1 / 2 + ε ≤ s.re →
        ‖LFunction ψ s‖ ≤ C * ((K : ℝ) * (|s.im| + 3)) ^ ε ∧
        ‖(LFunction ψ s)⁻¹‖ ≤ C * ((K : ℝ) * (|s.im| + 3)) ^ ε) ∧
      (∀ s : ℂ, 1 / 2 + 2 * ε ≤ s.re → ∀ j : ℕ,
        ‖iteratedDeriv j (LFunction ψ) s‖ ≤
          (j.factorial : ℝ) * (ε ^ j)⁻¹ * C * (2 * ((K : ℝ) * (|s.im| + 3))) ^ ε ∧
        ‖iteratedDeriv j (fun z => (LFunction ψ z)⁻¹) s‖ ≤
          (j.factorial : ℝ) * (ε ^ j)⁻¹ * C * (2 * ((K : ℝ) * (|s.im| + 3))) ^ ε) ∧
      (∀ s : ℂ, 1 / 2 + 2 * ε ≤ s.re →
        LFunction ψ s ≠ 0 ∧
        ‖deriv (LFunction ψ) s / LFunction ψ s‖ ≤
          ε⁻¹ * C ^ 2 * (2 * ((K : ℝ) * (|s.im| + 3))) ^ (2 * ε)) := by
  obtain ⟨C₀, hC₀⟩ := hL.bound ε hε hε1
  refine ⟨max C₀ 0, le_max_right _ _, ?_⟩
  intro K _ ψ hK hψ hnz
  set C := max C₀ 0 with hCdef
  have hC0 : 0 ≤ C := le_max_right _ _
  -- (i), with C in place of C₀
  have hi : ∀ s : ℂ, 1 / 2 + ε ≤ s.re →
      ‖LFunction ψ s‖ ≤ C * ((K : ℝ) * (|s.im| + 3)) ^ ε ∧
      ‖(LFunction ψ s)⁻¹‖ ≤ C * ((K : ℝ) * (|s.im| + 3)) ^ ε := by
    intro s hs
    obtain ⟨h1, h2⟩ := hC₀ K ψ hK hψ hnz s hs
    have hX : 0 ≤ ((K : ℝ) * (|s.im| + 3)) ^ ε := by positivity
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX),
      h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX)⟩
  have hε3 : ε ≤ 3 := by linarith
  -- the sphere bound
  have hsph : ∀ s : ℂ, 1 / 2 + 2 * ε ≤ s.re → ∀ z ∈ closedBall s ε,
      1 / 2 + ε ≤ z.re ∧
      ‖LFunction ψ z‖ ≤ C * (2 * ((K : ℝ) * (|s.im| + 3))) ^ ε ∧
      ‖(LFunction ψ z)⁻¹‖ ≤ C * (2 * ((K : ℝ) * (|s.im| + 3))) ^ ε := by
    intro s hs z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hre : 1 / 2 + ε ≤ z.re := by have := re_sphere_ge hz; linarith
    obtain ⟨h1, h2⟩ := hi z hre
    have hX := X_rpow_sphere_le (K := K) hε hε3 hz
    exact ⟨hre, h1.trans (mul_le_mul_of_nonneg_left hX hC0),
      h2.trans (mul_le_mul_of_nonneg_left hX hC0)⟩
  have hdiffL : Differentiable ℂ (LFunction ψ) := differentiable_LFunction hψ
  have hdiffInv : ∀ s : ℂ, 1 / 2 + 2 * ε ≤ s.re →
      DiffContOnCl ℂ (fun z => (LFunction ψ z)⁻¹) (ball s ε) := by
    intro s hs
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball s hε.ne']
    intro z hz
    have hre := (hsph s hs z hz).1
    exact ((hdiffL z).inv (hnz z (by linarith))).differentiableWithinAt
  have hii : ∀ s : ℂ, 1 / 2 + 2 * ε ≤ s.re → ∀ j : ℕ,
      ‖iteratedDeriv j (LFunction ψ) s‖ ≤
        (j.factorial : ℝ) * (ε ^ j)⁻¹ * C * (2 * ((K : ℝ) * (|s.im| + 3))) ^ ε ∧
      ‖iteratedDeriv j (fun z => (LFunction ψ z)⁻¹) s‖ ≤
        (j.factorial : ℝ) * (ε ^ j)⁻¹ * C * (2 * ((K : ℝ) * (|s.im| + 3))) ^ ε := by
    intro s hs j
    have e : ∀ B : ℝ, (j.factorial : ℝ) * B / ε ^ j = (j.factorial : ℝ) * (ε ^ j)⁻¹ * B := by
      intro B; field_simp
    constructor
    · have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hε
        hdiffL.diffContOnCl (fun z hz => (hsph s hs z (sphere_subset_closedBall hz)).2.1)
      rw [e] at this; linarith
    · have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hε
        (hdiffInv s hs) (fun z hz => (hsph s hs z (sphere_subset_closedBall hz)).2.2)
      rw [e] at this; linarith
  refine ⟨hi, hii, ?_⟩
  intro s hs
  have hs' : 1 / 2 + ε ≤ s.re := by linarith
  have hne : LFunction ψ s ≠ 0 := hnz s (by linarith)
  refine ⟨hne, ?_⟩
  have hd := (hii s hs 1).1
  rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, pow_one, one_mul] at hd
  have hinv := (hi s hs').2
  set X : ℝ := (K : ℝ) * (|s.im| + 3) with hX
  have hX0 : 0 ≤ X := by positivity
  have hXX : X ^ ε ≤ (2 * X) ^ ε := Real.rpow_le_rpow hX0 (by linarith) hε.le
  have h2X : (2 * X) ^ (2 * ε) = (2 * X) ^ ε * (2 * X) ^ ε := by
    rw [two_mul ε, Real.rpow_add (by positivity)]
  rw [div_eq_mul_inv, norm_mul, h2X]
  have hA : 0 ≤ (2 * X) ^ ε := by positivity
  calc ‖deriv (LFunction ψ) s‖ * ‖(LFunction ψ s)⁻¹‖
      ≤ (ε⁻¹ * C * (2 * X) ^ ε) * (C * X ^ ε) :=
        mul_le_mul hd hinv (norm_nonneg _) (by positivity)
    _ ≤ (ε⁻¹ * C * (2 * X) ^ ε) * (C * (2 * X) ^ ε) := by gcongr
    _ = ε⁻¹ * C ^ 2 * ((2 * X) ^ ε * (2 * X) ^ ε) := by ring

end ZetaGap.Paper1
