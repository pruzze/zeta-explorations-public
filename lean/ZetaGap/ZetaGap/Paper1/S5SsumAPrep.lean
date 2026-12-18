/-
  ZetaGap/Paper1/S5SsumAPrep.lean -- preparation of the assembly of Lemma lem:Ssum(a)
  (milestone M5e; lines 1563-1632 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`):

  * `lineInt_lineInt_add_ssa`: additivity of the double line integral on Re z = Re w = 1 for
    jointly continuous integrands with a product majorant;
  * `SsumKer_eq_split_ssa`: on Re z = Re w = 1 the integrand of the double Mellin integral is
    e^{Ly z}e^{Ly w}P̂(z)P̂(w)ζ(1+ξ+z)^{−1}ζ(1+η+w)^{−1}A(ξ,η,z,w)·(1/(z+w) + ζ_reg(z+w)),
    by `Hser_eq_zeta_mul_Afun` (the Euler product, line 1581) and ζ(1+s) = 1/s + ζ_reg(s);
  * continuity and majorants of the two pieces on the lines (unconditional);
  * `norm_Ssum_sub_SsumMain_small_ssa`: the bound for log y below any fixed level (trivial
    bounds; these are the finitely many small cases of the uniform statement);
  * `SmainLy_eq_ssa`: the main term as the polynomial ξη Ly∫P² + (ξ+η)∫PP' + Ly^{−1}∫P'², and
    `differentiable_Ssum_sub_SsumMain_fst_ssa`, `_snd_ssa`: the error term S − main is entire
    in ξ and in η separately (line 1570: "the error term is holomorphic in (ξ,η)").
-/
import ZetaGap.Paper1.S5SsumDouble
import ZetaGap.Paper1.S5SsumEuler
import ZetaGap.Paper1.S5SsumAKitB

open Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-! ## Additivity of the double line integral -/

theorem integrable_inner_ssa {F : ℂ → ℂ → ℂ} {g₁ g₂ : ℝ → ℝ}
    (hFc : Continuous (fun p : ℝ × ℝ => F (1 + p.1 * I) (1 + p.2 * I)))
    (hg₂ : Integrable g₂) (hFb : ∀ v v' : ℝ, ‖F (1 + v * I) (1 + v' * I)‖ ≤ g₁ v * g₂ v')
    (v : ℝ) : Integrable (fun v' : ℝ => F (1 + v * I) (1 + v' * I)) := by
  have hc : Continuous (fun v' : ℝ => F (1 + v * I) (1 + v' * I)) :=
    hFc.comp (continuous_const.prodMk continuous_id)
  refine (hg₂.const_mul (g₁ v)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun v' => ?_)
  exact hFb v v'

theorem integrable_outer_ssa {F : ℂ → ℂ → ℂ} {g₁ g₂ : ℝ → ℝ}
    (hFc : Continuous (fun p : ℝ × ℝ => F (1 + p.1 * I) (1 + p.2 * I)))
    (hg₁ : Integrable g₁) (hg₂ : Integrable g₂)
    (hFb : ∀ v v' : ℝ, ‖F (1 + v * I) (1 + v' * I)‖ ≤ g₁ v * g₂ v') :
    Integrable (fun v : ℝ => ∫ v' : ℝ, F (1 + v * I) (1 + v' * I)) := by
  have hmeas : AEStronglyMeasurable (fun v : ℝ => ∫ v' : ℝ, F (1 + v * I) (1 + v' * I)) volume :=
    (hFc.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable
  refine (hg₁.mul_const (∫ v', g₂ v')).mono' hmeas (Eventually.of_forall fun v => ?_)
  calc ‖∫ v' : ℝ, F (1 + v * I) (1 + v' * I)‖ ≤ ∫ v' : ℝ, g₁ v * g₂ v' :=
        norm_integral_le_of_norm_le (hg₂.const_mul (g₁ v)) (Eventually.of_forall (hFb v))
    _ = g₁ v * ∫ v', g₂ v' := integral_const_mul _ _

/-- Additivity of (2πi)^{−2}∫_{(1)}∫_{(1)} for jointly continuous integrands with product
    majorants. -/
theorem lineInt_lineInt_add_ssa {F G : ℂ → ℂ → ℂ} {g₁ g₂ h₁ h₂ : ℝ → ℝ}
    (hFc : Continuous (fun p : ℝ × ℝ => F (1 + p.1 * I) (1 + p.2 * I)))
    (hg₁ : Integrable g₁) (hg₂ : Integrable g₂)
    (hFb : ∀ v v' : ℝ, ‖F (1 + v * I) (1 + v' * I)‖ ≤ g₁ v * g₂ v')
    (hGc : Continuous (fun p : ℝ × ℝ => G (1 + p.1 * I) (1 + p.2 * I)))
    (hh₁ : Integrable h₁) (hh₂ : Integrable h₂)
    (hGb : ∀ v v' : ℝ, ‖G (1 + v * I) (1 + v' * I)‖ ≤ h₁ v * h₂ v') :
    lineInt (fun z => lineInt (fun w => F z w + G z w) 1) 1 =
      lineInt (fun z => lineInt (fun w => F z w) 1) 1 +
        lineInt (fun z => lineInt (fun w => G z w) 1) 1 := by
  unfold lineInt
  simp only [Complex.ofReal_one]
  have hin : ∀ v : ℝ, ∫ v' : ℝ, (F (1 + v * I) (1 + v' * I) + G (1 + v * I) (1 + v' * I)) =
      (∫ v' : ℝ, F (1 + v * I) (1 + v' * I)) + ∫ v' : ℝ, G (1 + v * I) (1 + v' * I) := fun v =>
    integral_add (integrable_inner_ssa hFc hg₂ hFb v) (integrable_inner_ssa hGc hh₂ hGb v)
  simp_rw [hin, mul_add]
  rw [integral_add ((integrable_outer_ssa hFc hg₁ hg₂ hFb).const_mul _)
    ((integrable_outer_ssa hGc hh₁ hh₂ hGb).const_mul _), mul_add]

theorem lineInt_lineInt_congr_ssa {F G : ℂ → ℂ → ℂ}
    (h : ∀ v v' : ℝ, F (1 + v * I) (1 + v' * I) = G (1 + v * I) (1 + v' * I)) :
    lineInt (fun z => lineInt (fun w => F z w) 1) 1 =
      lineInt (fun z => lineInt (fun w => G z w) 1) 1 := by
  unfold lineInt
  simp only [Complex.ofReal_one, h]

/-! ## The split of the integrand on the lines -/

/-- On Re z = Re w = 1: SsumKer = e^{Ly z}e^{Ly w}P̂P̂ζ^{−1}ζ^{−1}A·(1/(z+w) + ζ_reg(z+w)),
    Ly = log y. -/
theorem SsumKer_eq_split_ssa {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : 2 ≤ q) (P : Polynomial ℝ)
    {ξ η : ℂ} (hξ : ‖ξ‖ ≤ 1 / 8) (hη : ‖η‖ ≤ 1 / 8) (v v' : ℝ) :
    SsumKer θ P q ξ η (1 + v * I) (1 + v' * I) =
      cexp ((Real.log (ylen θ q) : ℂ) * (1 + v * I)) *
          cexp ((Real.log (ylen θ q) : ℂ) * (1 + v' * I)) *
          Phat P (Real.log (ylen θ q)) (1 + v * I) * Phat P (Real.log (ylen θ q)) (1 + v' * I) *
          zetaInv (1 + ξ + (1 + v * I)) * zetaInv (1 + η + (1 + v' * I)) *
          Afun ξ η (1 + v * I) (1 + v' * I) / ((1 + v * I) + (1 + v' * I)) +
        cexp ((Real.log (ylen θ q) : ℂ) * (1 + v * I)) *
          cexp ((Real.log (ylen θ q) : ℂ) * (1 + v' * I)) *
          Phat P (Real.log (ylen θ q)) (1 + v * I) * Phat P (Real.log (ylen θ q)) (1 + v' * I) *
          zetaInv (1 + ξ + (1 + v * I)) * zetaInv (1 + η + (1 + v' * I)) *
          Afun ξ η (1 + v * I) (1 + v' * I) * zetaRegS5 ((1 + v * I) + (1 + v' * I)) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hy0 : 0 < ylen θ q := (Real.one_lt_rpow hq1 hθ).trans' zero_lt_one
  have hcp : ∀ u : ℂ, ((ylen θ q : ℝ) : ℂ) ^ u = cexp ((Real.log (ylen θ q) : ℂ) * u) := by
    intro u
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy0.ne'), Complex.ofReal_log hy0.le]
  have hzw : (1 + v * I) + (1 + v' * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  unfold SsumKer
  rw [hcp, hcp, Hser_eq_zeta_mul_Afun hξ hη (by simp) (by simp)]
  have hz : riemannZeta (1 + (1 + v * I) + (1 + v' * I)) =
      1 / ((1 + v * I) + (1 + v' * I)) + zetaRegS5 ((1 + v * I) + (1 + v' * I)) := by
    rw [zetaRegS5_eq hzw, ← add_assoc]; ring
  rw [hz]
  ring

/-- Constants of the majorants on the lines. -/
noncomputable def KAfun_ssa : ℝ := Real.exp (∑' p : Nat.Primes, (96 : ℝ) * (p : ℝ) ^ (-(9 / 8 : ℝ)))

theorem AOpen_line_ssa {ξ η : ℂ} (hξ : ‖ξ‖ ≤ 1 / 8) (hη : ‖η‖ ≤ 1 / 8) (v v' : ℝ) :
    AOpen ξ η (1 + v * I) (1 + v' * I) := by
  have h1 := re_ge_of_norm_le_sdi hξ
  have h2 := re_ge_of_norm_le_sdi hη
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith

theorem norm_cexp_line_ssa (Ly v : ℝ) : ‖cexp ((Ly : ℂ) * (1 + v * I))‖ = Real.exp Ly := by
  rw [Complex.norm_exp]; congr 1; simp

theorem norm_Phat_line_ssa (P : Polynomial ℝ) (Ly v : ℝ) :
    ‖Phat P Ly (1 + v * I)‖ ≤ KPhat P Ly 1 * (1 + v ^ 2)⁻¹ := by
  have := norm_Phat_le_KPhat P Ly (δ := 1) (x := 1) one_pos le_rfl v
  simpa using this

theorem continuous_Phat_line_ssa (P : Polynomial ℝ) (Ly : ℝ) :
    Continuous (fun v : ℝ => Phat P Ly (1 + v * I)) := by
  have := continuous_Phat_vline P Ly (c := 1) one_pos
  simpa using this

theorem continuous_zetaInv_line_ssa {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1 / 8) :
    Continuous (fun v : ℝ => zetaInv (1 + ξ + (1 + v * I))) := by
  have := continuous_zetaInv_line_sdi hξ
  simpa using this

/-- The common factor e^{Ly z}e^{Ly w}P̂P̂ζ^{−1}ζ^{−1}A on the lines: continuity. -/
theorem continuous_common_ssa (P : Polynomial ℝ) (Ly : ℝ) {ξ η : ℂ} (hξ : ‖ξ‖ ≤ 1 / 8)
    (hη : ‖η‖ ≤ 1 / 8) :
    Continuous (fun p : ℝ × ℝ => cexp ((Ly : ℂ) * (1 + p.1 * I)) *
      cexp ((Ly : ℂ) * (1 + p.2 * I)) * Phat P Ly (1 + p.1 * I) * Phat P Ly (1 + p.2 * I) *
      zetaInv (1 + ξ + (1 + p.1 * I)) * zetaInv (1 + η + (1 + p.2 * I)) *
      Afun ξ η (1 + p.1 * I) (1 + p.2 * I)) := by
  have hA : Continuous (fun p : ℝ × ℝ => Afun ξ η (1 + p.1 * I) (1 + p.2 * I)) := by
    have hc := aprops_Afun.cont ξ η hξ hη
    have hm : Continuous (fun p : ℝ × ℝ => ((1 + p.1 * I : ℂ), (1 + p.2 * I : ℂ))) := by
      fun_prop
    exact ContinuousOn.comp_continuous (g := fun p : ℂ × ℂ => Afun ξ η p.1 p.2)
      (f := fun p : ℝ × ℝ => ((1 + p.1 * I : ℂ), (1 + p.2 * I : ℂ))) hc hm
      (fun p => AOpen_line_ssa hξ hη p.1 p.2)
  have e1 : Continuous (fun p : ℝ × ℝ => cexp ((Ly : ℂ) * (1 + p.1 * I))) :=
    (continuous_const.mul (continuous_const.add
      ((continuous_ofReal.comp continuous_fst).mul continuous_const))).cexp
  have e2 : Continuous (fun p : ℝ × ℝ => cexp ((Ly : ℂ) * (1 + p.2 * I))) :=
    (continuous_const.mul (continuous_const.add
      ((continuous_ofReal.comp continuous_snd).mul continuous_const))).cexp
  have p1 := (continuous_Phat_line_ssa P Ly).comp (continuous_fst (X := ℝ) (Y := ℝ))
  have p2 := (continuous_Phat_line_ssa P Ly).comp (continuous_snd (X := ℝ) (Y := ℝ))
  have z1 := (continuous_zetaInv_line_ssa hξ).comp (continuous_fst (X := ℝ) (Y := ℝ))
  have z2 := (continuous_zetaInv_line_ssa hη).comp (continuous_snd (X := ℝ) (Y := ℝ))
  exact (((((e1.mul e2).mul p1).mul p2).mul z1).mul z2).mul hA

/-- The majorant of the common factor: ‖·‖ ≤ (e^{Ly} K_P̂ Z)² K_A (1+v²)^{−1}(1+v'²)^{−1}. -/
theorem norm_common_le_ssa (P : Polynomial ℝ) (Ly : ℝ) {ξ η : ℂ} (hξ : ‖ξ‖ ≤ 1 / 8)
    (hη : ‖η‖ ≤ 1 / 8) {Z : ℝ} (hZ0 : 0 ≤ Z)
    (hZ : ∀ s : ℂ, 3 / 2 ≤ s.re → ‖zetaInv s‖ ≤ Z) (v v' : ℝ) :
    ‖cexp ((Ly : ℂ) * (1 + v * I)) * cexp ((Ly : ℂ) * (1 + v' * I)) * Phat P Ly (1 + v * I) *
      Phat P Ly (1 + v' * I) * zetaInv (1 + ξ + (1 + v * I)) * zetaInv (1 + η + (1 + v' * I)) *
      Afun ξ η (1 + v * I) (1 + v' * I)‖ ≤
      (Real.exp Ly * KPhat P Ly 1 * Z) ^ 2 * KAfun_ssa * ((1 + v ^ 2)⁻¹ * (1 + v' ^ 2)⁻¹) := by
  have h1 := re_ge_of_norm_le_sdi hξ
  have h2 := re_ge_of_norm_le_sdi hη
  have hz1 : ‖zetaInv (1 + ξ + (1 + v * I))‖ ≤ Z := hZ _ (by simp; linarith)
  have hz2 : ‖zetaInv (1 + η + (1 + v' * I))‖ ≤ Z := hZ _ (by simp; linarith)
  have hA : ‖Afun ξ η (1 + v * I) (1 + v' * I)‖ ≤ KAfun_ssa :=
    norm_Afun_le_sea hξ hη (AOpen_line_ssa hξ hη v v')
  have hP1 := norm_Phat_line_ssa P Ly v
  have hP2 := norm_Phat_line_ssa P Ly v'
  have hK : 0 ≤ KPhat P Ly 1 := KPhat_nonneg P Ly one_pos
  simp only [norm_mul, norm_cexp_line_ssa]
  have hv : 0 ≤ (1 + v ^ 2)⁻¹ := by positivity
  have hv' : 0 ≤ (1 + v' ^ 2)⁻¹ := by positivity
  calc Real.exp Ly * Real.exp Ly * ‖Phat P Ly (1 + v * I)‖ * ‖Phat P Ly (1 + v' * I)‖ *
        ‖zetaInv (1 + ξ + (1 + v * I))‖ * ‖zetaInv (1 + η + (1 + v' * I))‖ *
        ‖Afun ξ η (1 + v * I) (1 + v' * I)‖
      ≤ Real.exp Ly * Real.exp Ly * (KPhat P Ly 1 * (1 + v ^ 2)⁻¹) *
          (KPhat P Ly 1 * (1 + v' ^ 2)⁻¹) * Z * Z * KAfun_ssa := by gcongr
    _ = _ := by ring

/-! ## Small log y: trivial bounds -/

theorem log_ylen_pos_ssa {θ : ℝ} (hθ : 0 < θ) {q : ℕ} (hq : 2 ≤ q) :
    0 < Real.log (ylen θ q) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  exact Real.log_pos (Real.one_lt_rpow hq1 hθ)

/-- ‖main term‖ ≤ (|C₁|·Pabs P + Pabs P')² / Ly for ‖ξ‖, ‖η‖ ≤ C₁/Ly. -/
theorem norm_SmainLy_le_ssa (P : Polynomial ℝ) {Ly : ℝ} (hLy : 0 < Ly) {C₁ : ℝ} {ξ η : ℂ}
    (hξ : ‖ξ‖ ≤ C₁ / Ly) (hη : ‖η‖ ≤ C₁ / Ly) :
    ‖SmainLy P Ly ξ η‖ ≤ (|C₁| * Pabs P + Pabs P.derivative) ^ 2 / Ly := by
  have hξL : ‖ξ‖ * Ly ≤ |C₁| := by
    rw [le_div_iff₀ hLy] at hξ; exact hξ.trans (le_abs_self _)
  have hηL : ‖η‖ * Ly ≤ |C₁| := by
    rw [le_div_iff₀ hLy] at hη; exact hη.trans (le_abs_self _)
  have hfac : ∀ (ζ : ℂ), ‖ζ‖ * Ly ≤ |C₁| → ∀ x ∈ Set.uIoc (0 : ℝ) 1,
      ‖ζ * Ly * ((P.eval x : ℝ) : ℂ) + ((P.derivative.eval x : ℝ) : ℂ)‖ ≤
        |C₁| * Pabs P + Pabs P.derivative := by
    intro ζ hζ x hx
    have hx1 : |x| ≤ 1 := by
      rw [Set.uIoc_of_le zero_le_one] at hx
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hLy]
      exact mul_le_mul hζ (abs_eval_le_Pabs P hx1) (abs_nonneg _) (abs_nonneg _)
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_eval_le_Pabs _ hx1
  unfold SmainLy
  rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLy]
  have hB : 0 ≤ |C₁| * Pabs P + Pabs P.derivative :=
    (norm_nonneg _).trans (hfac 0 (by simp) 1 (by simp))
  have hI : ‖∫ x in (0 : ℝ)..1, (ξ * Ly * ((P.eval x : ℝ) : ℂ) + ((P.derivative.eval x : ℝ) : ℂ)) *
      (η * Ly * ((P.eval x : ℝ) : ℂ) + ((P.derivative.eval x : ℝ) : ℂ))‖ ≤
      (|C₁| * Pabs P + Pabs P.derivative) ^ 2 := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (C := (|C₁| * Pabs P + Pabs P.derivative) ^ 2)
      (f := fun x => (ξ * Ly * ((P.eval x : ℝ) : ℂ) + ((P.derivative.eval x : ℝ) : ℂ)) *
        (η * Ly * ((P.eval x : ℝ) : ℂ) + ((P.derivative.eval x : ℝ) : ℂ))) (fun x hx => by
          rw [norm_mul, sq]
          exact mul_le_mul (hfac ξ hξL x hx) (hfac η hηL x hx) (norm_nonneg _) hB)
    simpa using this
  calc 1 / Ly * ‖∫ x in (0 : ℝ)..1, _‖ ≤ 1 / Ly * (|C₁| * Pabs P + Pabs P.derivative) ^ 2 := by
        gcongr
    _ = _ := by ring

/-- **lem:Ssum(a) for log y ≤ L₀** (trivial bounds): for every L₀ > 0 there is K with
    ‖S(ξ,η) − main‖ ≤ K/(log y)² for q ≥ 2, log y ≤ L₀, ‖ξ‖, ‖η‖ ≤ C₁/log y. -/
theorem norm_Ssum_sub_SsumMain_small_ssa {θ : ℝ} (hθ : 0 < θ) (P : Polynomial ℝ) (C₁ : ℝ)
    {L₀ : ℝ} (hL₀ : 0 < L₀) :
    ∃ K : ℝ, ∀ q : ℕ, 2 ≤ q → Real.log (ylen θ q) ≤ L₀ → ∀ ξ η : ℂ,
      ‖ξ‖ ≤ C₁ / Real.log (ylen θ q) → ‖η‖ ≤ C₁ / Real.log (ylen θ q) →
        ‖Ssum θ P q ξ η - SsumMain θ P q ξ η‖ ≤ K / Real.log (ylen θ q) ^ 2 := by
  set B1 := Real.exp (2 * L₀ + 2 * |C₁|) * Pabs P ^ 2 with hB1
  set B2 := (|C₁| * Pabs P + Pabs P.derivative) ^ 2 with hB2
  refine ⟨B1 * L₀ ^ 2 + B2 * L₀, fun q hq hL ξ η hξ hη => ?_⟩
  set ly := Real.log (ylen θ q) with hly
  have hly0 : 0 < ly := log_ylen_pos_ssa hθ hq
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hy0 : 0 < ylen θ q := (Real.one_lt_rpow hq1 hθ).trans' zero_lt_one
  set R := |C₁| / ly with hR
  have hR0 : 0 ≤ R := by positivity
  have hre : ∀ ζ : ℂ, ‖ζ‖ ≤ C₁ / ly → -R ≤ ζ.re := by
    intro ζ hζ
    have := (abs_le.mp ((Complex.abs_re_le_norm ζ).trans
      (hζ.trans (div_le_div_of_nonneg_right (le_abs_self C₁) hly0.le)))).1
    linarith
  have hS := norm_Ssum_le_trivial hθ hq P hR0 (hre ξ hξ) (hre η hη)
  have hyR : ylen θ q ^ (2 + 2 * R) ≤ Real.exp (2 * L₀ + 2 * |C₁|) := by
    rw [Real.rpow_def_of_pos hy0, ← hly]
    apply Real.exp_le_exp.mpr
    have : ly * (2 + 2 * R) = 2 * ly + 2 * |C₁| := by rw [hR]; field_simp
    rw [this]; linarith
  have hS' : ‖Ssum θ P q ξ η‖ ≤ B1 := by
    refine hS.trans ?_
    rw [hB1]; gcongr
  have hM : ‖SsumMain θ P q ξ η‖ ≤ B2 / ly := norm_SmainLy_le_ssa P hly0 hξ hη
  have hB1n : 0 ≤ B1 := (norm_nonneg _).trans hS'
  have hB2n : 0 ≤ B2 := by rw [hB2]; positivity
  rw [le_div_iff₀ (by positivity)]
  calc ‖Ssum θ P q ξ η - SsumMain θ P q ξ η‖ * ly ^ 2
      ≤ (B1 + B2 / ly) * ly ^ 2 := by
        gcongr; exact (norm_sub_le _ _).trans (add_le_add hS' hM)
    _ = B1 * ly ^ 2 + B2 * ly := by field_simp
    _ ≤ B1 * L₀ ^ 2 + B2 * L₀ := by gcongr

/-! ## The error term is holomorphic -/

/-- The main term is the polynomial (1/Ly)(ξη I₁ + (ξ+η) I₂ + I₃) in (ξ,η), with
    I₁ = ∫_0^1 Ly²P², I₂ = ∫_0^1 Ly P P', I₃ = ∫_0^1 P'². -/
theorem SmainLy_eq_ssa (P : Polynomial ℝ) (Ly : ℝ) (ξ η : ℂ) :
    SmainLy P Ly ξ η = (1 / (Ly : ℂ)) *
      (ξ * η * (∫ x in (0 : ℝ)..1, (Ly : ℂ) ^ 2 * ((P.eval x : ℝ) : ℂ) ^ 2) +
        (ξ + η) * (∫ x in (0 : ℝ)..1,
          (Ly : ℂ) * ((P.eval x : ℝ) : ℂ) * ((P.derivative.eval x : ℝ) : ℂ)) +
        ∫ x in (0 : ℝ)..1, ((P.derivative.eval x : ℝ) : ℂ) ^ 2) := by
  have hp : Continuous (fun x : ℝ => ((P.eval x : ℝ) : ℂ)) :=
    continuous_ofReal.comp P.continuous
  have hp' : Continuous (fun x : ℝ => ((P.derivative.eval x : ℝ) : ℂ)) :=
    continuous_ofReal.comp P.derivative.continuous
  have h1 : IntervalIntegrable (fun x : ℝ => ξ * η * ((Ly : ℂ) ^ 2 * ((P.eval x : ℝ) : ℂ) ^ 2))
      MeasureTheory.volume 0 1 := (continuous_const.mul (continuous_const.mul (hp.pow 2))).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x : ℝ => (ξ + η) *
      ((Ly : ℂ) * ((P.eval x : ℝ) : ℂ) * ((P.derivative.eval x : ℝ) : ℂ)))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul ((continuous_const.mul hp).mul hp')).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun x : ℝ => ((P.derivative.eval x : ℝ) : ℂ) ^ 2)
      MeasureTheory.volume 0 1 := (hp'.pow 2).intervalIntegrable _ _
  unfold SmainLy
  congr 1
  have hfun : (fun x : ℝ => (ξ * Ly * ((P.eval x : ℝ) : ℂ) + ((P.derivative.eval x : ℝ) : ℂ)) *
      (η * Ly * ((P.eval x : ℝ) : ℂ) + ((P.derivative.eval x : ℝ) : ℂ))) =
      fun x => (ξ * η * ((Ly : ℂ) ^ 2 * ((P.eval x : ℝ) : ℂ) ^ 2) + (ξ + η) *
        ((Ly : ℂ) * ((P.eval x : ℝ) : ℂ) * ((P.derivative.eval x : ℝ) : ℂ))) +
        ((P.derivative.eval x : ℝ) : ℂ) ^ 2 := by
    funext x; ring
  rw [hfun, intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2]
  simp only [intervalIntegral.integral_const_mul]

/-- **The error term of lem:Ssum(a) is holomorphic in ξ** (line 1570), for fixed η. -/
theorem differentiable_Ssum_sub_SsumMain_fst_ssa (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) (η : ℂ) :
    Differentiable ℂ (fun ξ => Ssum θ P q ξ η - SsumMain θ P q ξ η) := by
  refine (differentiable_Ssum_comp θ P q differentiable_id (differentiable_const η)).sub ?_
  unfold SsumMain
  simp_rw [SmainLy_eq_ssa]
  fun_prop

/-- **The error term of lem:Ssum(a) is holomorphic in η**, for fixed ξ. -/
theorem differentiable_Ssum_sub_SsumMain_snd_ssa (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) (ξ : ℂ) :
    Differentiable ℂ (fun η => Ssum θ P q ξ η - SsumMain θ P q ξ η) := by
  refine (differentiable_Ssum_comp θ P q (differentiable_const ξ) differentiable_id).sub ?_
  unfold SsumMain
  simp_rw [SmainLy_eq_ssa]
  fun_prop

/-! ## Assembly from the two contour estimates -/

/-- **Lemma lem:Ssum(a) from the two contour estimates** (the 1/(z+w) part with the main term,
    and the ζ_reg part), each for A = Afun and Ly beyond some level. -/
theorem lemSsum_a_of_parts_ssa {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ} (hP0 : P.eval 0 = 0)
    (C₁ : ℝ)
    (h1 : ∃ K L0 : ℝ, ∀ Ly : ℝ, L0 ≤ Ly → ∀ ξ η : ℂ, ‖ξ‖ ≤ C₁ / Ly → ‖η‖ ≤ C₁ / Ly →
      ‖lineInt (fun z => lineInt (fun w => cexp ((Ly : ℂ) * z) * cexp ((Ly : ℂ) * w) *
          Phat P Ly z * Phat P Ly w * zetaInv (1 + ξ + z) * zetaInv (1 + η + w) *
            Afun ξ η z w / (z + w)) 1) 1 - SmainLy P Ly ξ η‖ ≤ K / Ly ^ 2)
    (h2 : ∃ K L0 : ℝ, ∀ Ly : ℝ, L0 ≤ Ly → ∀ ξ η : ℂ, ‖ξ‖ ≤ C₁ / Ly → ‖η‖ ≤ C₁ / Ly →
      ‖lineInt (fun z => lineInt (fun w => cexp ((Ly : ℂ) * z) * cexp ((Ly : ℂ) * w) *
          Phat P Ly z * Phat P Ly w * zetaInv (1 + ξ + z) * zetaInv (1 + η + w) *
            Afun ξ η z w * zetaRegS5 (z + w)) 1) 1‖ ≤ K / Ly ^ 2) :
    ∃ K : ℝ, ∀ q : ℕ, 2 ≤ q → ∀ ξ η : ℂ,
      ‖ξ‖ ≤ C₁ / Real.log (ylen θ q) → ‖η‖ ≤ C₁ / Real.log (ylen θ q) →
        ‖Ssum θ P q ξ η - SsumMain θ P q ξ η‖ ≤ K / Real.log (ylen θ q) ^ 2 := by
  obtain ⟨K1, L1, hK1⟩ := h1
  obtain ⟨K2, L2, hK2⟩ := h2
  set L0 := max (max L1 L2) (8 * |C₁| + 8) with hL0
  have hL0pos : 0 < L0 := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  obtain ⟨Ks, hKs⟩ := norm_Ssum_sub_SsumMain_small_ssa hθ P C₁ hL0pos
  obtain ⟨Z, hZ0, hZ⟩ := norm_zetaInv_le_sdi
  refine ⟨max Ks 0 + (max K1 0 + max K2 0), fun q hq ξ η hξ hη => ?_⟩
  set ly := Real.log (ylen θ q) with hly
  have hly0 : 0 < ly := log_ylen_pos_ssa hθ hq
  have hsq : 0 < ly ^ 2 := by positivity
  by_cases hsmall : ly ≤ L0
  · refine (hKs q hq hsmall ξ η hξ hη).trans ?_
    gcongr
    have := le_max_left Ks 0
    have : 0 ≤ max K1 0 + max K2 0 := by positivity
    linarith
  push Not at hsmall
  have hC8 : C₁ / ly ≤ 1 / 8 := by
    rw [div_le_iff₀ hly0]
    have : 8 * |C₁| + 8 ≤ ly := (le_max_right _ _).trans hsmall.le
    linarith [le_abs_self C₁]
  have hξ8 : ‖ξ‖ ≤ 1 / 8 := hξ.trans hC8
  have hη8 : ‖η‖ ≤ 1 / 8 := hη.trans hC8
  -- the split of the double integral
  set F1 : ℂ → ℂ → ℂ := fun z w => cexp ((ly : ℂ) * z) * cexp ((ly : ℂ) * w) *
      Phat P ly z * Phat P ly w * zetaInv (1 + ξ + z) * zetaInv (1 + η + w) *
        Afun ξ η z w / (z + w) with hF1
  set F2 : ℂ → ℂ → ℂ := fun z w => cexp ((ly : ℂ) * z) * cexp ((ly : ℂ) * w) *
      Phat P ly z * Phat P ly w * zetaInv (1 + ξ + z) * zetaInv (1 + η + w) *
        Afun ξ η z w * zetaRegS5 (z + w) with hF2
  set g : ℝ → ℝ := fun v => (1 + v ^ 2)⁻¹ with hg
  have hgi : MeasureTheory.Integrable g := integrable_inv_one_add_sq
  set M := (Real.exp ly * KPhat P ly 1 * Z) ^ 2 * KAfun_ssa with hM
  have hcont := continuous_common_ssa P ly hξ8 hη8
  have hbd := norm_common_le_ssa P ly hξ8 hη8 hZ0 hZ
  have hne : ∀ v v' : ℝ, (1 + v * I) + (1 + v' * I) ≠ 0 := by
    intro v v' h; have := congrArg Complex.re h; norm_num at this
  have hsumc : Continuous (fun p : ℝ × ℝ => (1 + p.1 * I) + (1 + p.2 * I)) := by
    have h1 : Continuous (fun p : ℝ × ℝ => (1 + (p.1 : ℂ) * I)) :=
      continuous_const.add ((continuous_ofReal.comp continuous_fst).mul continuous_const)
    have h2 : Continuous (fun p : ℝ × ℝ => (1 + (p.2 : ℂ) * I)) :=
      continuous_const.add ((continuous_ofReal.comp continuous_snd).mul continuous_const)
    exact h1.add h2
  have hF1c : Continuous (fun p : ℝ × ℝ => F1 (1 + p.1 * I) (1 + p.2 * I)) :=
    hcont.div hsumc fun p => hne p.1 p.2
  have hF2c : Continuous (fun p : ℝ × ℝ => F2 (1 + p.1 * I) (1 + p.2 * I)) :=
    hcont.mul (differentiable_zetaRegS5.continuous.comp hsumc)
  have hre2 : ∀ v v' : ℝ, ((1 + v * I) + (1 + v' * I) : ℂ).re = 2 := by intro v v'; simp; norm_num
  have hF1b : ∀ v v' : ℝ, ‖F1 (1 + v * I) (1 + v' * I)‖ ≤ (M * (1 / 2)) * g v * g v' := by
    intro v v'
    simp only [hF1]
    rw [norm_div]
    have hn : 2 ≤ ‖(1 + v * I) + (1 + v' * I)‖ := by
      have := Complex.re_le_norm ((1 + v * I) + (1 + v' * I)); rw [hre2] at this; exact this
    have hb := hbd v v'
    have h0 : 0 ≤ M * (g v * g v') := by rw [hM, hg]; unfold KAfun_ssa; positivity
    calc _ ≤ M * (g v * g v') / 2 := div_le_div₀ h0 hb (by norm_num) hn
      _ = _ := by ring
  have hzr : ∀ v v' : ℝ, ‖zetaRegS5 ((1 + v * I) + (1 + v' * I))‖ ≤ Real.pi ^ 2 / 6 + 1 / 2 := by
    intro v v'
    rw [zetaRegS5_eq (hne v v')]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact Zeta23.RvM.norm_riemannZeta_le_of_two_le_re (by simp; norm_num)
    · rw [norm_div, norm_one]
      have := Complex.re_le_norm ((1 + v * I) + (1 + v' * I)); rw [hre2] at this
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hF2b : ∀ v v' : ℝ, ‖F2 (1 + v * I) (1 + v' * I)‖ ≤
      (M * (Real.pi ^ 2 / 6 + 1 / 2)) * g v * g v' := by
    intro v v'
    simp only [hF2]
    rw [norm_mul]
    have hb := hbd v v'
    have h0 : 0 ≤ M * (g v * g v') := by rw [hM, hg]; unfold KAfun_ssa; positivity
    calc _ ≤ M * (g v * g v') * (Real.pi ^ 2 / 6 + 1 / 2) :=
          mul_le_mul hb (hzr v v') (norm_nonneg _) h0
      _ = _ := by ring
  have hsplit : Ssum θ P q ξ η = lineInt (fun z => lineInt (fun w => F1 z w) 1) 1 +
      lineInt (fun z => lineInt (fun w => F2 z w) 1) 1 := by
    rw [Ssum_eq_lineInt_lineInt hθ hq hP0 hξ8 hη8]
    rw [← lineInt_lineInt_add_ssa (g₁ := fun v => (M * (1 / 2)) * g v) (g₂ := g)
      (h₁ := fun v => (M * (Real.pi ^ 2 / 6 + 1 / 2)) * g v) (h₂ := g) hF1c (hgi.const_mul _) hgi
      (fun v v' => by simpa [mul_assoc] using hF1b v v') hF2c (hgi.const_mul _) hgi
      (fun v v' => by simpa [mul_assoc] using hF2b v v')]
    exact lineInt_lineInt_congr_ssa fun v v' => SsumKer_eq_split_ssa hθ hq P hξ8 hη8 v v'
  have hb1 := hK1 ly ((le_max_left _ _).trans ((le_max_left _ _).trans hsmall.le)) ξ η hξ hη
  have hb2 := hK2 ly ((le_max_right _ _).trans ((le_max_left _ _).trans hsmall.le)) ξ η hξ hη
  have hmain : SsumMain θ P q ξ η = SmainLy P ly ξ η := rfl
  rw [hsplit, hmain]
  calc ‖lineInt (fun z => lineInt (fun w => F1 z w) 1) 1 +
        lineInt (fun z => lineInt (fun w => F2 z w) 1) 1 - SmainLy P ly ξ η‖
      = ‖(lineInt (fun z => lineInt (fun w => F1 z w) 1) 1 - SmainLy P ly ξ η) +
          lineInt (fun z => lineInt (fun w => F2 z w) 1) 1‖ := by ring_nf
    _ ≤ K1 / ly ^ 2 + K2 / ly ^ 2 := (norm_add_le _ _).trans (add_le_add hb1 hb2)
    _ ≤ (max Ks 0 + (max K1 0 + max K2 0)) / ly ^ 2 := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ hsq.le
        have := le_max_left K1 0; have := le_max_left K2 0; have := le_max_right Ks 0
        linarith

end ZetaGap.Paper1
