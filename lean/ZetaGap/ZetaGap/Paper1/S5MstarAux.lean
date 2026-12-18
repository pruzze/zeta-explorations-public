/-
  ZetaGap/Paper1/S5MstarAux.lean -- auxiliary facts for Lemma lem:Mstar (milestone M5e),
  lines 1752-1790 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`:

  * log y = θL (`log_ylen_eq_smx`);
  * the main term of lem:Ssum(a) at (b/L, a/L) is f(b,a)/(θL) (`SsumMain_scaled_smx`):
    "with log y = θL, so that (b/L) log y = bθ, S(β,α) = (θL)^{−1} f(a,b) + O(L^{−2})";
  * f is symmetric and bounded on bounded sets;
  * ζ(1+s) = 1/s + ζ_reg(s) with ζ_reg bounded on ‖s‖ ≤ 1 ("ζ(1±(α+β)) = ±(L/(a+b))(1+O(1/L))").
-/
import ZetaGap.Paper1.S5SsumAKit
import ZetaGap.Paper1.S5MstarDefs

open Complex

namespace ZetaGap.Paper1

theorem log_ylen_eq_smx (θ : ℝ) {q : ℕ} (hq : 1 ≤ q) : Real.log (ylen θ q) = θ * Lq q := by
  unfold ylen Lq
  rw [Real.log_rpow (by exact_mod_cast (show 0 < q by omega))]

theorem fMstar_comm_smx (θ : ℝ) (P : Polynomial ℝ) (a b : ℂ) : fMstar θ P a b = fMstar θ P b a := by
  unfold fMstar
  congr 1; funext x; ring

/-- S's main term at (b/L, a/L) is f(b,a)/(θL). -/
theorem SsumMain_scaled_smx {θ : ℝ} (hθ : θ ≠ 0) (P : Polynomial ℝ) {q : ℕ} (hq : 1 ≤ q)
    (hL : Lq q ≠ 0) (a b : ℂ) :
    SsumMain θ P q (a / (Lq q : ℂ)) (b / (Lq q : ℂ)) = fMstar θ P a b / ((θ : ℂ) * Lq q) := by
  unfold SsumMain SmainLy fMstar
  rw [log_ylen_eq_smx θ hq]
  have hL' : (Lq q : ℂ) ≠ 0 := by exact_mod_cast hL
  have hθ' : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ
  have hfun : ∀ c : ℂ, ∀ x : ℝ, c / (Lq q : ℂ) * ((θ * Lq q : ℝ) : ℂ) * ((P.eval x : ℝ) : ℂ) =
      c * θ * ((P.eval x : ℝ) : ℂ) := by
    intro c x; push_cast; field_simp
  simp_rw [hfun]
  push_cast
  ring

/-- ‖f(a,b)‖ ≤ (R|θ| Pabs P + Pabs P')² for ‖a‖, ‖b‖ ≤ R. -/
theorem norm_fMstar_le_smx (θ : ℝ) (P : Polynomial ℝ) {R : ℝ} {a b : ℂ} (ha : ‖a‖ ≤ R)
    (hb : ‖b‖ ≤ R) :
    ‖fMstar θ P a b‖ ≤ (R * |θ| * Pabs P + Pabs P.derivative) ^ 2 := by
  have hfac : ∀ c : ℂ, ‖c‖ ≤ R → ∀ x ∈ Set.uIoc (0 : ℝ) 1,
      ‖c * θ * ((P.eval x : ℝ) : ℂ) + ((P.derivative.eval x : ℝ) : ℂ)‖ ≤
        R * |θ| * Pabs P + Pabs P.derivative := by
    intro c hc x hx
    have hx1 : |x| ≤ 1 := by
      rw [Set.uIoc_of_le zero_le_one] at hx
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have := abs_eval_le_Pabs P hx1
      have hR : 0 ≤ R := (norm_nonneg c).trans hc
      gcongr
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_eval_le_Pabs _ hx1
  have hB : 0 ≤ R * |θ| * Pabs P + Pabs P.derivative :=
    (norm_nonneg _).trans (hfac a ha 1 (by simp))
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (C := (R * |θ| * Pabs P + Pabs P.derivative) ^ 2)
    (f := fun x => (a * θ * ((P.eval x : ℝ) : ℂ) + ((P.derivative.eval x : ℝ) : ℂ)) *
      (b * θ * ((P.eval x : ℝ) : ℂ) + ((P.derivative.eval x : ℝ) : ℂ))) (fun x hx => by
        rw [norm_mul, sq]
        exact mul_le_mul (hfac a ha x hx) (hfac b hb x hx) (norm_nonneg _) hB)
  unfold fMstar
  simpa using this

theorem riemannZeta_one_add_smx {s : ℂ} (hs : s ≠ 0) :
    riemannZeta (1 + s) = 1 / s + zetaRegS5 s := by
  rw [zetaRegS5_eq hs]; ring

theorem exists_norm_zetaRegS5_ball_smx : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, ‖s‖ ≤ 1 → ‖zetaRegS5 s‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    differentiable_zetaRegS5.continuous.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun s hs => ?_⟩
  exact (hK s (by simpa using hs)).trans (le_max_left _ _)

end ZetaGap.Paper1
