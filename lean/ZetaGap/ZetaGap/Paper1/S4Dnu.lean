/-
  ZetaGap/Paper1/S4Dnu.lean -- Lemma lem:Dnu of paper 1 (Section 4.5, lines 1106-1132 of
  `after-grh/paper1-arxiv/cgg-family-arxiv.tex`; milestone M6d): the continuation of
  D_ν(s;l,k') to Re s > 1/2, its pole at s = 1 and its bound.

  The lemma (lines 1106-1124). Assume the Riemann hypothesis. Then, as meromorphic functions on
  Re s > 1/2, D₁ and D₂ are the closed forms `D1c`, `D2c` of S4DnuDefs.lean; the only pole is
  s = 1, of order at most 3 for ν = 1 and 5 for ν = 2, and for 1/2+2ε ≤ σ ≤ 3/2 with |t| ≥ 2
  or |s − 1| ≥ 1/4, |D_ν(s;l,k')| ≤ C(ε,P) τ₄(l) κ(lk')³ (log 3lk')³ (|t|+3)^{5ε}.

  Rendering in Lean:
  * "as meromorphic functions": `Dser_a1_eq`, `Dser_a2_eq` (S4DnuDefs; the closed forms equal
    the Dirichlet series on Re s > 1), `differentiableAt_D1c`, `differentiableAt_D2c` (the
    closed forms are holomorphic on {Re s > 1/2} ∖ {1});
  * "the only pole is s = 1, of order at most 3 (5)": `pole_D1c`, `pole_D2c`: there is h
    holomorphic on Re s > 1/2 with (s−1)³D₁(s) = h(s) (resp. (s−1)⁵D₂(s) = h(s)) for s ≠ 1;
  * the bound: `lemDnu_bound`.

  Hypothesis: `ZetaRHBounds` (Lemma lem:zetaRH, ZetaRH.lean), the only literature input; it
  gives ζ(s) ≠ 0 on {Re s > 1/2} ∖ {1} and the bounds for ζ, ζ', ζ'/ζ, 1/ζ. Theorem thm:mollsum
  is applied to the character modulo 1 (K = 1, "which applies to the trivial character by
  Lemma lem:zetaRH", line 1130-1131), with the continuation of 1/ζ given explicitly as
  (s − 1)/((s − 1)ζ(s)) (`zetaReg`, below).

  Junk values: `riemannZeta 1` is Mathlib's junk value; `zetaReg` is (s−1)ζ(s) off s = 1 and
  1 at s = 1 (the limit, Mathlib's `riemannZeta_residue_one`), and is entire. All closed forms
  are evaluated only at s ≠ 1, where ζ is holomorphic, and ζ'/ζ only where ζ ≠ 0.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4DnuDefs

open DirichletCharacter Complex Filter Topology

namespace ZetaGap.Paper1

/-! ## (s − 1)ζ(s) -/

/-- (s − 1)ζ(s), with its limit 1 at s = 1. -/
noncomputable def zetaReg : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

theorem zetaReg_of_ne {s : ℂ} (hs : s ≠ 1) : zetaReg s = (s - 1) * riemannZeta s := by
  unfold zetaReg; rw [Function.update_of_ne hs]

theorem zetaReg_one : zetaReg 1 = 1 := by unfold zetaReg; rw [Function.update_self]

theorem differentiableOn_riemannZeta_ne : DifferentiableOn ℂ riemannZeta {s | s ≠ 1} :=
  fun _ hs => (differentiableAt_riemannZeta hs).differentiableWithinAt

theorem differentiableAt_deriv_riemannZeta {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (deriv riemannZeta) s :=
  (differentiableOn_riemannZeta_ne.deriv isOpen_ne).differentiableAt (isOpen_ne.mem_nhds hs)

/-- (s − 1)ζ(s) is entire. -/
theorem differentiable_zetaReg : Differentiable ℂ zetaReg := by
  have h := (differentiableOn_compl_singleton_and_continuousAt_iff (f := zetaReg)
    (s := Set.univ) (c := 1) Filter.univ_mem).mp
  refine fun s => (h ⟨fun u hu => ?_, ?_⟩).differentiableAt Filter.univ_mem
  · have hu1 : u ≠ 1 := hu.2
    have hev : (fun s => (s - 1) * riemannZeta s) =ᶠ[𝓝 u] zetaReg := by
      filter_upwards [isOpen_ne.mem_nhds hu1] with v hv
      exact (zetaReg_of_ne hv).symm
    exact (((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hu1)).congr_of_eventuallyEq
      hev.symm).differentiableWithinAt
  · unfold zetaReg
    exact continuousAt_update_same.mpr riemannZeta_residue_one

theorem zetaReg_ne_zero (hZ : ZetaRHBounds) {s : ℂ} (hs : 1 / 2 < s.re) : zetaReg s ≠ 0 := by
  by_cases h1 : s = 1
  · rw [h1, zetaReg_one]; exact one_ne_zero
  · rw [zetaReg_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (hZ.riemannZeta_ne_zero hs h1)

/-- ζ = zetaReg/(s − 1) near every s ≠ 1. -/
theorem riemannZeta_eventuallyEq {s : ℂ} (hs : s ≠ 1) :
    riemannZeta =ᶠ[𝓝 s] fun u => zetaReg u / (u - 1) := by
  filter_upwards [isOpen_ne.mem_nhds hs] with u hu
  rw [zetaReg_of_ne hu]
  field_simp [sub_ne_zero.mpr hu]

/-- (ζΦ)' in terms of zetaReg, s ≠ 1. -/
theorem deriv_zeta_mul_eq (f : ℂ → ℂ) (hf : Differentiable ℂ f) {s : ℂ} (hs : s ≠ 1) :
    deriv (fun u => riemannZeta u * f u) s =
      (deriv (fun u => zetaReg u * f u) s * (s - 1) - zetaReg s * f s) / (s - 1) ^ 2 := by
  have hev : (fun u => riemannZeta u * f u) =ᶠ[𝓝 s] fun u => (zetaReg u * f u) / (u - 1) := by
    filter_upwards [riemannZeta_eventuallyEq hs] with u hu
    rw [hu]; ring
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun u => zetaReg u * f u) (deriv (fun u => zetaReg u * f u) s) s :=
    ((differentiable_zetaReg s).mul (hf s)).hasDerivAt
  have h1 : HasDerivAt (fun u : ℂ => u - 1) 1 s := (hasDerivAt_id s).sub_const 1
  exact (hd.div h1 (sub_ne_zero.mpr hs)).deriv.trans (by ring)

/-- ζ' in terms of zetaReg, s ≠ 1. -/
theorem deriv_riemannZeta_eq {s : ℂ} (hs : s ≠ 1) :
    deriv riemannZeta s = (deriv zetaReg s * (s - 1) - zetaReg s) / (s - 1) ^ 2 := by
  have := deriv_zeta_mul_eq (fun _ => (1 : ℂ)) (differentiable_const 1) hs
  simp only [mul_one] at this
  exact this

/-! ## Holomorphy on {Re s > 1/2} ∖ {1} -/

theorem natCast_cpow_sub_one_ne_zero {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    (p : ℂ) ^ s - 1 ≠ 0 := by
  intro h
  have h1 : ‖(p : ℂ) ^ s‖ = 1 := by rw [show (p : ℂ) ^ s = 1 by linear_combination h]; simp
  rw [Complex.norm_natCast_cpow_of_pos (by omega)] at h1
  have : (1 : ℝ) < (p : ℝ) ^ s.re :=
    Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < p)) hs
  linarith

theorem one_sub_natCast_cpow_ne_zero {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    1 - (p : ℂ) ^ (-s) ≠ 0 := by
  have := one_sub_char_cpow_ne_zero (1 : DirichletCharacter ℂ 1) hp hs
  simpa [char_modOne_apply_nat] using this

theorem differentiableAt_one_sub_cpow {p : ℕ} (hp : 0 < p) (s : ℂ) :
    DifferentiableAt ℂ (fun u : ℂ => 1 - (p : ℂ) ^ (-u)) s := by
  have hd := hasDerivAt_PhiE_factor (1 : DirichletCharacter ℂ 1) (p := p) hp s
  simp only [char_modOne_apply_nat, one_mul] at hd
  exact hd.differentiableAt

theorem differentiableAt_cpow_sub_one_inv {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun u : ℂ => (Real.log p : ℂ) / ((p : ℂ) ^ u - 1)) s := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  exact (differentiableAt_const _).div
    ((differentiableAt_id.const_cpow (Or.inl hp0)).sub_const 1)
    (natCast_cpow_sub_one_ne_zero hp hs)

theorem differentiableAt_sum_log_div {k' : ℕ} {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun u : ℂ => ∑ p ∈ k'.primeFactors,
      (Real.log p : ℂ) / ((p : ℂ) ^ u - 1)) s :=
  DifferentiableAt.fun_sum fun _ hp =>
    differentiableAt_cpow_sub_one_inv (Nat.prime_of_mem_primeFactors hp).two_le hs

/-- F₁(s;l₁;k') is holomorphic at s with Re s > 0, s ≠ 1, ζ(s) ≠ 0. -/
theorem differentiableAt_F1z (k' l1 : ℕ) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
    (hζ : riemannZeta s ≠ 0) : DifferentiableAt ℂ (F1z k' l1) s := by
  unfold F1z
  split_ifs with h1 hp
  · exact ((differentiableAt_deriv_riemannZeta hs1).div (differentiableAt_riemannZeta hs1)
      hζ).neg.sub (differentiableAt_sum_log_div hs)
  · exact (differentiableAt_const _).div (differentiableAt_one_sub_cpow hp.1.pos s)
      (one_sub_natCast_cpow_ne_zero hp.1.two_le hs)
  · exact differentiableAt_const _

/-- F₁(s;l₁;k') for l₁ ≠ 1 is holomorphic on Re s > 0. -/
theorem differentiableAt_F1z_of_ne_one (k' : ℕ) {l1 : ℕ} (h1 : l1 ≠ 1) {s : ℂ}
    (hs : 0 < s.re) : DifferentiableAt ℂ (F1z k' l1) s := by
  have : F1z k' l1 = fun u => if l1.Prime ∧ ¬ l1 ∣ k' then
      (Real.log l1 : ℂ) / (1 - (l1 : ℂ) ^ (-u)) else 0 := by
    funext u; unfold F1z; rw [ite_eq_right h1]
  rw [this]
  split_ifs with hp
  · exact (differentiableAt_const _).div (differentiableAt_one_sub_cpow hp.1.pos s)
      (one_sub_natCast_cpow_ne_zero hp.1.two_le hs)
  · exact differentiableAt_const _

theorem differentiableAt_zetaPhi (h : ℕ) {s : ℂ} (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (fun u => riemannZeta u * PhiZ h u) s :=
  (differentiableAt_riemannZeta hs1).mul (differentiable_PhiZ h s)

theorem differentiableAt_deriv_zetaPhi (h : ℕ) {s : ℂ} (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (deriv (fun u => riemannZeta u * PhiZ h u)) s := by
  have hon : DifferentiableOn ℂ (fun u => riemannZeta u * PhiZ h u) {s | s ≠ 1} :=
    fun _ hu => (differentiableAt_zetaPhi h hu).differentiableWithinAt
  exact (hon.deriv isOpen_ne).differentiableAt (isOpen_ne.mem_nhds hs1)

theorem differentiableAt_F2z (h l2 : ℕ) {s : ℂ} (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (F2z h l2) s :=
  ((differentiableAt_zetaPhi h hs1).const_mul _).sub (differentiableAt_deriv_zetaPhi h hs1)

theorem differentiable_BZ (P : Polynomial ℝ) (y : ℝ) (h e : ℕ) : Differentiable ℂ (BZ P y h e) := by
  unfold BZ
  apply Differentiable.fun_sum
  intro m hm
  have hm0 : (m : ℂ) ≠ 0 := by
    have : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    exact_mod_cast (by omega : m ≠ 0)
  exact (differentiable_id.neg.const_cpow (Or.inl hm0)).const_mul _

/-- **Lemma lem:Dnu, holomorphy** (lines 1107-1117): D₁ is holomorphic on {Re s > 1/2} ∖ {1}
    under the Riemann hypothesis (`ZetaRHBounds`). -/
theorem differentiableAt_D1c (hZ : ZetaRHBounds) (l k' : ℕ) {s : ℂ} (hs : 1 / 2 < s.re)
    (hs1 : s ≠ 1) : DifferentiableAt ℂ (D1c l k') s := by
  have hζ := hZ.riemannZeta_ne_zero hs hs1
  unfold D1c
  exact DifferentiableAt.fun_sum fun x _ =>
    (differentiableAt_F1z k' x.1 (by linarith) hs1 hζ).mul (differentiableAt_F2z _ _ hs1)

/-- **Lemma lem:Dnu, holomorphy** for ν = 2. -/
theorem differentiableAt_D2c (hZ : ZetaRHBounds) (θ : ℝ) (P : Polynomial ℝ) (q l k' : ℕ)
    {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : DifferentiableAt ℂ (D2c θ P q l k') s := by
  have hζ := hZ.riemannZeta_ne_zero hs hs1
  unfold D2c
  refine DifferentiableAt.neg (DifferentiableAt.fun_sum fun x _ =>
    DifferentiableAt.fun_sum fun x' _ => DifferentiableAt.fun_sum fun x'' _ => ?_)
  exact (((differentiableAt_F1z k' x.1 (by linarith) hs1 hζ).mul
    (differentiableAt_F2z _ _ hs1)).mul (differentiableAt_F2z _ _ hs1)).mul
    (differentiable_BZ _ _ _ _ s)

/-! ## The pole at s = 1 -/

/-- (s − 1)F₁(s;l₁;k'), written holomorphically. -/
noncomputable def G1z (k' l1 : ℕ) (s : ℂ) : ℂ :=
  if l1 = 1 then
    -((deriv zetaReg s * (s - 1) - zetaReg s) / zetaReg s) -
      (s - 1) * ∑ p ∈ k'.primeFactors, (Real.log p : ℂ) / ((p : ℂ) ^ s - 1)
  else (s - 1) * F1z k' l1 s

/-- (s − 1)²F₂(s;h;l₂), written holomorphically. -/
noncomputable def G2z (h l2 : ℕ) (s : ℂ) : ℂ :=
  (Real.log l2 : ℂ) * ((s - 1) * (zetaReg s * PhiZ h s)) -
    (deriv (fun u => zetaReg u * PhiZ h u) s * (s - 1) - zetaReg s * PhiZ h s)

theorem differentiable_deriv_zetaReg_mul (h : ℕ) :
    Differentiable ℂ (deriv (fun u => zetaReg u * PhiZ h u)) :=
  differentiable_deriv_of_entire (differentiable_zetaReg.mul (differentiable_PhiZ h))

theorem differentiable_G2z (h l2 : ℕ) : Differentiable ℂ (G2z h l2) := by
  unfold G2z
  have hz := differentiable_zetaReg.mul (differentiable_PhiZ h)
  refine Differentiable.sub ?_ ?_
  · exact ((differentiable_id.sub_const 1).mul hz).const_mul _
  · exact ((differentiable_deriv_zetaReg_mul h).mul (differentiable_id.sub_const 1)).sub hz

theorem differentiableOn_G1z (hZ : ZetaRHBounds) (k' l1 : ℕ) :
    DifferentiableOn ℂ (G1z k' l1) {s | 1 / 2 < s.re} := by
  intro s hs
  have hs' : 1 / 2 < s.re := hs
  refine DifferentiableAt.differentiableWithinAt ?_
  by_cases h1 : l1 = 1
  · have : G1z k' l1 = fun u => -((deriv zetaReg u * (u - 1) - zetaReg u) / zetaReg u) -
        (u - 1) * ∑ p ∈ k'.primeFactors, (Real.log p : ℂ) / ((p : ℂ) ^ u - 1) := by
      funext u; unfold G1z; rw [ite_eq_left h1]
    rw [this]
    have hdz : DifferentiableAt ℂ (deriv zetaReg) s :=
      differentiable_deriv_of_entire differentiable_zetaReg s
    exact ((((hdz.mul (differentiableAt_id.sub_const 1)).sub (differentiable_zetaReg s)).div
      (differentiable_zetaReg s) (zetaReg_ne_zero hZ hs')).neg).sub
      ((differentiableAt_id.sub_const 1).mul (differentiableAt_sum_log_div (by linarith)))
  · have : G1z k' l1 = fun u => (u - 1) * F1z k' l1 u := by
      funext u; unfold G1z; rw [ite_eq_right h1]
    rw [this]
    exact (differentiableAt_id.sub_const 1).mul
      (differentiableAt_F1z_of_ne_one k' h1 (by linarith))

theorem G1z_eq (hZ : ZetaRHBounds) (k' l1 : ℕ) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    G1z k' l1 s = (s - 1) * F1z k' l1 s := by
  unfold G1z
  split_ifs with h1
  · subst h1
    unfold F1z
    rw [ite_eq_left rfl, deriv_riemannZeta_eq hs1, zetaReg_of_ne hs1]
    have hζ := hZ.riemannZeta_ne_zero hs hs1
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp
  · rfl

theorem G2z_eq (h l2 : ℕ) {s : ℂ} (hs1 : s ≠ 1) :
    G2z h l2 s = (s - 1) ^ 2 * F2z h l2 s := by
  unfold G2z F2z
  rw [deriv_zeta_mul_eq (PhiZ h) (differentiable_PhiZ h) hs1, zetaReg_of_ne hs1]
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp

/-- **Lemma lem:Dnu, the pole of D₁** (line 1117): s = 1 is a pole of order at most 3: there is
    h holomorphic on Re s > 1/2 with (s − 1)³D₁(s;l,k') = h(s) for s ≠ 1. -/
theorem pole_D1c (hZ : ZetaRHBounds) (l k' : ℕ) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h {s | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → (s - 1) ^ 3 * D1c l k' s = h s := by
  refine ⟨fun s => ∑ x ∈ l.divisorsAntidiagonal, G1z k' x.1 s * G2z (x.1 * k') x.2 s, ?_, ?_⟩
  · intro s hs
    exact DifferentiableWithinAt.fun_sum fun x _ =>
      (differentiableOn_G1z hZ k' x.1 s hs).mul (differentiable_G2z _ _ s).differentiableWithinAt
  · intro s hs hs1
    unfold D1c
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [G1z_eq hZ k' x.1 hs hs1, G2z_eq _ _ hs1]
    ring

/-- **Lemma lem:Dnu, the pole of D₂** (line 1117): s = 1 is a pole of order at most 5. -/
theorem pole_D2c (hZ : ZetaRHBounds) (θ : ℝ) (P : Polynomial ℝ) (q l k' : ℕ) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h {s | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → (s - 1) ^ 5 * D2c θ P q l k' s = h s := by
  refine ⟨fun s => -∑ x ∈ l.divisorsAntidiagonal, ∑ x' ∈ x.2.divisorsAntidiagonal,
    ∑ x'' ∈ x'.2.divisorsAntidiagonal,
      G1z k' x.1 s * G2z (x.1 * k') x'.1 s * G2z (x.1 * x'.1 * k') x''.1 s *
        BZ P (ylen θ q) (x.1 * x'.1 * x''.1 * k') x''.2 s, ?_, ?_⟩
  · intro s hs
    refine DifferentiableWithinAt.neg (DifferentiableWithinAt.fun_sum fun x _ =>
      DifferentiableWithinAt.fun_sum fun x' _ => DifferentiableWithinAt.fun_sum fun x'' _ => ?_)
    exact (((differentiableOn_G1z hZ k' x.1 s hs).mul
      (differentiable_G2z _ _ s).differentiableWithinAt).mul
      (differentiable_G2z _ _ s).differentiableWithinAt).mul
      (differentiable_BZ _ _ _ _ s).differentiableWithinAt
  · intro s hs hs1
    unfold D2c
    rw [mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x'' _ => ?_
    rw [G1z_eq hZ k' x.1 hs hs1, G2z_eq _ _ hs1, G2z_eq _ _ hs1]
    ring

end ZetaGap.Paper1
