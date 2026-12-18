/-
  ZetaGap/Paper1/S5ContB.lean -- the analytic part of Theorem thm:cont of paper 1 (milestone M5e),
  lines 1816-1866 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`, everything except the
  pointwise asymptotic on |t| ≤ q (`cont_pointwise_scp`, S5ContPoint.lean) and the assembly
  (S5Cont.lean):

  * asymptotics in q: e^{-1/(2σ²)} ≤ e^{-L^{1/2}/98}, hence C L^c e^{-1/(2σ²)} → 0
    (`eventually_exp_sigma_sct`), and L^D ≤ c q^s eventually (`eventually_Lq_rpow_le_sct`);
  * the split of ∫ g w at |t| = T + 1 (proof of thm:cont, "Let 𝒯 := {|t| ≤ T+1}"): on 𝒯 a
    bound a log(|t|+2) + b integrates to at most (a log(T+3) + b)∫w; on the complement a bound
    B(1+|t|)^10 integrates, by Lemma 2.3(f) (`tail_moment_le`, j = 10), to at most
    B · 32√π tailC(14) (1+T)^14 σ e^{-1/(2σ²)} (`abs_integral_mul_wR_le_sct`);
  * the two sums of lem:trivial for all real t, ≤ K q L⁸ (1+|t|)⁷ (`sums_le_all_sct`; for
    |t| ≤ q lem:trivial with ε' = (1/2−θ)/2, so that y q^{1/2+ε'} ≤ q, line 1846; for |t| > q
    its second range, where q < |t| absorbs every power of q), and |ℓ_κ(1/2+it)| ≤ (L+7)(1+|t|);
  * the three error terms: the region 𝒯 gives ≪ (q−1)𝔪(w)L³ log(T+2)/L and
    ≪ (T+1)(y q^{1/2+ε}(T+2)^{1/2+ε} + q^{3/4+ε})L³ ≪ q^{1−δ} (`Emax_le_sct`, lines 1862-1864);
    the complement gives ≪ q L² ≪ (q−1)𝔪(w)L³ log(T+2)/L (`qL2_le_sct`, lines 1846-1851);
    `component_sct` combines them for one of the two sums.

  The complement is treated with a cruder polynomial bound than the paper's (the weight's
  tail moment with j = 10 instead of j = 1, and |ℓ| ≤ (L+7)(1+|t|) instead of ℓ ≪ L); the
  factor e^{-1/(2σ²)} ≤ e^{-L^{1/2}/98} absorbs every power of L and of (1+T) ≤ 2L^A.
-/
import ZetaGap.Paper1.S5TrivialFull
import ZetaGap.Paper1.WeightTail
import ZetaGap.Paper1.Standing
import ZetaGap.Paper1.ContourStatement
import ZetaGap.Paper1.S5MstarDefs
import ZetaGap.Paper1.Section6Defs

open Complex MeasureTheory Filter Topology Set DirichletCharacter Finset

namespace ZetaGap.Paper1

/-! ## Asymptotics in q -/

/-- exp(−1/(2σ²)) ≤ exp(−L^{1/2}/98) for L ≥ 1 (from σ ≤ 3L^{-1/2} + 4L^{-1/4} ≤ 7L^{-1/4}). -/
theorem exp_sigma_le_sct {q : ℕ} (hq : 2 ≤ q) (hL : 1 ≤ Lq q) :
    Real.exp (-1 / (2 * sigma q ^ 2)) ≤ Real.exp (-(1 / 98) * Lq q ^ (1 / 2 : ℝ)) := by
  have hL0 : 0 < Lq q := by linarith
  have hσ0 := sigma_pos hq
  have hs := sigma_le hL
  have h12 : Lq q ^ (-(1 / 2 : ℝ)) ≤ Lq q ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hσ7 : sigma q ≤ 7 * Lq q ^ (-(1 / 4 : ℝ)) := by linarith
  have hsq : sigma q ^ 2 ≤ 49 * Lq q ^ (-(1 / 2 : ℝ)) := by
    have e : (7 * Lq q ^ (-(1 / 4 : ℝ))) ^ 2 = 49 * Lq q ^ (-(1 / 2 : ℝ)) := by
      have e2 : (Lq q ^ (-(1 / 4 : ℝ))) ^ 2 = Lq q ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast (Lq q ^ (-(1 / 4 : ℝ))), ← Real.rpow_mul hL0.le]; norm_num
      rw [mul_pow, e2]; norm_num
    rw [← e]; exact pow_le_pow_left₀ hσ0.le hσ7 2
  have hprod : Lq q ^ (-(1 / 2 : ℝ)) * Lq q ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hL0]; norm_num
  have hpos : 0 < 2 * sigma q ^ 2 := by positivity
  have h0 : 0 ≤ Lq q ^ (1 / 2 : ℝ) := Real.rpow_nonneg hL0.le _
  have hh : 2 * sigma q ^ 2 * Lq q ^ (1 / 2 : ℝ) ≤ 98 := by nlinarith
  rw [Real.exp_le_exp, neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ hpos]
  linarith

/-- For C ≥ 0 and real c: eventually C L^c e^{−1/(2σ²)} ≤ 1. -/
theorem eventually_exp_sigma_sct {C : ℝ} (hC : 0 ≤ C) (c : ℝ) :
    ∀ᶠ q : ℕ in atTop, C * Lq q ^ c * Real.exp (-1 / (2 * sigma q ^ 2)) ≤ 1 := by
  have h1 : Tendsto (fun x : ℝ => C * ((x ^ (1 / 2 : ℝ)) ^ (2 * c) *
      Real.exp (-(1 / 98) * x ^ (1 / 2 : ℝ)))) atTop (𝓝 (C * 0)) :=
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * c) (1 / 98) (by norm_num)).comp
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))).const_mul C
  rw [mul_zero] at h1
  have h2 := (h1.comp tendsto_Lq).eventually_le_const one_pos
  filter_upwards [h2, eventually_ge_atTop 2, tendsto_Lq.eventually_ge_atTop 1] with q h2 hq hL
  have hL0 : 0 < Lq q := by linarith
  simp only [Function.comp] at h2
  have e : (Lq q ^ (1 / 2 : ℝ)) ^ (2 * c) = Lq q ^ c := by
    rw [← Real.rpow_mul hL0.le]; congr 1; ring
  rw [e] at h2
  refine le_trans ?_ h2
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  exact mul_le_mul_of_nonneg_left (exp_sigma_le_sct hq hL) (Real.rpow_nonneg hL0.le _)

/-- Eventually L^D ≤ c q^s (c, s > 0). -/
theorem eventually_Lq_rpow_le_sct (D : ℝ) {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    ∀ᶠ q : ℕ in atTop, Lq q ^ D ≤ c * (q : ℝ) ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop D hs).bound hc
  have h2 := tendsto_natCast_atTop_atTop.eventually (h.and (eventually_ge_atTop (1 : ℝ)))
  filter_upwards [h2] with q hq
  obtain ⟨hq, h1⟩ := hq
  simp only [Real.norm_eq_abs] at hq
  unfold Lq
  refine (le_abs_self _).trans (hq.trans (le_of_eq ?_))
  rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]

/-! ## The weighted integral against w, split at |t| = T + 1 -/

/-- f·w is integrable when |f| ≤ B(1+|t|)^10 and f is continuous. -/
theorem integrable_mul_wR_sct {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) {f : ℝ → ℝ}
    (hf : Continuous f) {B : ℝ} (hB : ∀ t, |f t| ≤ B * (1 + |t|) ^ 10) :
    Integrable fun t => f t * wR σ T t := by
  refine ((integrable_moment hσ0 hσ1 hT 10).const_mul B).mono'
    (hf.mul (continuous_wR σ T)).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wR_nonneg hσ0 hT t), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hB t) (wR_nonneg hσ0 hT t)

/-- The split of ∫ g w at |t| = T + 1: on |t| ≤ T + 1 a bound a log(|t|+2) + b, on the
    complement the tail moment of Lemma 2.3(f) with j = 10. -/
theorem abs_integral_mul_wR_le_sct {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T)
    {g : ℝ → ℝ} (hg : Continuous g) {a b B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hin : ∀ t, |t| ≤ T + 1 → |g t| ≤ a * Real.log (|t| + 2) + b)
    (hout : ∀ t, |g t| ≤ B * (1 + |t|) ^ 10) :
    |∫ t, g t * wR σ T t| ≤ (a * Real.log (T + 3) + b) * (∫ t, wR σ T t) +
      B * (32 * Real.sqrt Real.pi * tailC (4 + 10) * (1 + T) ^ (4 + 10) * σ *
        Real.exp (-1 / (2 * σ ^ 2))) := by
  have hw0 := fun t => wR_nonneg hσ0 hT t
  have hB : 0 ≤ B := by
    have := (abs_nonneg _).trans (hout 0); simpa using this
  have hhi : Integrable fun t => |g t| * wR σ T t :=
    integrable_mul_wR_sct hσ0 hσ1 hT (continuous_abs.comp hg)
      (B := B) fun t => by rw [abs_abs]; exact hout t
  have hwi := integrable_wR hσ0 hσ1 hT
  have h1 : |∫ t, g t * wR σ T t| ≤ ∫ t, |g t| * wR σ T t := by
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    congr 1; funext t; rw [abs_mul, abs_of_nonneg (hw0 t)]
  refine h1.trans ?_
  rw [← integral_add_compl (measurableSet_tailSet T) hhi, add_comm]
  apply _root_.add_le_add
  · -- |t| ≤ T + 1
    have hc : 0 ≤ a * Real.log (T + 3) + b := by
      have : 0 ≤ Real.log (T + 3) := Real.log_nonneg (by linarith)
      positivity
    calc ∫ t in (tailSet T)ᶜ, |g t| * wR σ T t
        ≤ ∫ t in (tailSet T)ᶜ, (a * Real.log (T + 3) + b) * wR σ T t := by
          apply setIntegral_mono_on hhi.integrableOn (hwi.const_mul _).integrableOn
            (measurableSet_tailSet T).compl
          intro t ht
          rw [tailSet_compl] at ht
          have hta : |t| ≤ T + 1 := abs_le.mpr ht
          apply mul_le_mul_of_nonneg_right _ (hw0 t)
          refine (hin t hta).trans ?_
          have : Real.log (|t| + 2) ≤ Real.log (T + 3) :=
            Real.log_le_log (by positivity) (by linarith)
          nlinarith
      _ = (a * Real.log (T + 3) + b) * ∫ t in (tailSet T)ᶜ, wR σ T t := integral_const_mul _ _
      _ ≤ (a * Real.log (T + 3) + b) * ∫ t, wR σ T t :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hwi (Filter.Eventually.of_forall hw0)) hc
  · -- the tail
    have hmi := integrableOn_moment_tail hσ0 hσ1 hT 10
    calc ∫ t in tailSet T, |g t| * wR σ T t
        ≤ ∫ t in tailSet T, B * ((1 + |t|) ^ 10 * wR σ T t) := by
          apply setIntegral_mono_on hhi.integrableOn (hmi.const_mul B) (measurableSet_tailSet T)
          intro t _
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hout t) (hw0 t)
      _ = B * ∫ t in tailSet T, (1 + |t|) ^ 10 * wR σ T t := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (tail_moment_le hσ0 hσ1 hT 10) hB

/-! ## Bounds for all t -/

/-- |ℓ_κ(1/2+it)| ≤ (L+7)(1+|t|). -/
theorem abs_ellHalf_le_sct {κ q : ℕ} (hκ : κ ≤ 1) (hq : 1 ≤ q) (hL : 0 ≤ Lq q) (t : ℝ) :
    |ellHalf κ q t| ≤ (Lq q + 7) * (1 + |t|) := by
  have h := ellHalf_sub_Lq_le hκ hq t
  have hlog : Real.log (|t| + 2) ≤ |t| + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |t| + 2); linarith
  have h2 : |ellHalf κ q t| ≤ Lq q + |t| + 7 := by
    have := abs_sub_abs_le_abs_sub (ellHalf κ q t) (Lq q)
    rw [abs_of_nonneg hL] at this; linarith
  nlinarith [abs_nonneg t]

/-- |Σ e_i u_i| ≤ E Σ u_i for |e_i| ≤ E and u_i ≥ 0. -/
theorem abs_sum_mul_le_sct {ι : Type*} (s : Finset ι) (e u : ι → ℝ) {E : ℝ}
    (he : ∀ i ∈ s, |e i| ≤ E) (hu : ∀ i, 0 ≤ u i) :
    |∑ i ∈ s, e i * u i| ≤ E * ∑ i ∈ s, u i := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [abs_mul, abs_of_nonneg (hu i)]
  exact mul_le_mul_of_nonneg_right (he i hi) (hu i)

/-- |e_j u_j| ≤ E Σ u_i for j ∈ s. -/
theorem abs_mul_le_sum_sct {ι : Type*} {s : Finset ι} (e u : ι → ℝ) {E : ℝ}
    (he : ∀ i ∈ s, |e i| ≤ E) (hu : ∀ i, 0 ≤ u i) {j : ι} (hj : j ∈ s) :
    |e j * u j| ≤ E * ∑ i ∈ s, u i := by
  rw [abs_mul, abs_of_nonneg (hu j)]
  have hE : 0 ≤ E := (abs_nonneg _).trans (he j hj)
  exact (mul_le_mul_of_nonneg_right (he j hj) (hu j)).trans
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ => hu i) hj) hE)

/-- The two sums of lem:trivial for all real t (both ranges of lem:trivial, with
    ε' = (1/2 − θ)/2, so that y q^{1/2+ε'} ≤ q): ≤ Kc q L⁸ (1+|t|)⁷ for L ≥ 1. -/
theorem sums_le_all_sct (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 1 / 2)
    {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ (q : ℕ) [NeZero q], q.Prime → 1 ≤ Lq q → ∀ t : ℝ,
      (∑ χ ∈ nonprincipal q, ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 ≤
        Kc * ((q : ℝ) * Lq q ^ 8 * (1 + |t|) ^ 7)) ∧
      (∑ χ ∈ nonprincipal q,
          ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 ≤
        Kc * ((q : ℝ) * Lq q ^ 8 * (1 + |t|) ^ 7)) := by
  set ε' : ℝ := (1 / 2 - θ) / 2 with hε'
  have hε'0 : 0 < ε' := by rw [hε']; linarith
  obtain ⟨K, hK⟩ := lemTrivial hZ hθ hθ2 hP0 hε'0
  refine ⟨4 * max K 0, by positivity, fun q _ hq hL t => ?_⟩
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
  have hq0 : (0 : ℝ) < q := by linarith
  have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  have hL0 : 0 ≤ Lq q := by linarith
  have hL8 : 1 ≤ Lq q ^ 8 := one_le_pow₀ hL
  have hX0 : 0 ≤ (q : ℝ) * Lq q ^ 8 * (1 + |t|) ^ 7 := by positivity
  have hpow7 : 1 + |t| ≤ (1 + |t|) ^ 7 := by
    calc 1 + |t| = (1 + |t|) ^ 1 := (pow_one _).symm
      _ ≤ (1 + |t|) ^ 7 := pow_le_pow_right₀ ht1 (by norm_num)
  have hyq : ylen θ q ≤ q := by
    unfold ylen
    calc (q : ℝ) ^ θ ≤ (q : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
      _ = q := Real.rpow_one _
  have hy0 : 0 ≤ ylen θ q := by unfold ylen; positivity
  have fin : ∀ S X : ℝ, S ≤ K * X → 0 ≤ X → X ≤ 4 * ((q : ℝ) * Lq q ^ 8 * (1 + |t|) ^ 7) →
      S ≤ 4 * max K 0 * ((q : ℝ) * Lq q ^ 8 * (1 + |t|) ^ 7) := by
    intro S X h1 h2 h3
    calc S ≤ K * X := h1
      _ ≤ max K 0 * X := mul_le_mul_of_nonneg_right (le_max_left _ _) h2
      _ ≤ max K 0 * (4 * ((q : ℝ) * Lq q ^ 8 * (1 + |t|) ^ 7)) :=
          mul_le_mul_of_nonneg_left h3 hK0
      _ = 4 * max K 0 * ((q : ℝ) * Lq q ^ 8 * (1 + |t|) ^ 7) := by ring
  obtain ⟨hsmall, hlarge⟩ := hK q hq t
  rcases le_or_gt |t| q with ht | ht
  · obtain ⟨h1, h2⟩ := hsmall ht
    set X := (q : ℝ) * Lq q ^ 8 + (ylen θ q * (q : ℝ) ^ (1 / 2 + ε') * (1 + |t|) ^ (1 / 2 + ε') +
      (q : ℝ) ^ (3 / 4 + ε')) * Lq q ^ 2 with hX
    have hA1 : ylen θ q * (q : ℝ) ^ (1 / 2 + ε') ≤ q := by
      unfold ylen
      rw [← Real.rpow_add hq0]
      calc (q : ℝ) ^ (θ + (1 / 2 + ε')) ≤ (q : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hq1 (by rw [hε']; linarith)
        _ = q := Real.rpow_one _
    have hA2 : (1 + |t|) ^ (1 / 2 + ε') ≤ 1 + |t| := by
      calc (1 + |t|) ^ (1 / 2 + ε') ≤ (1 + |t|) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le ht1 (by rw [hε']; linarith)
        _ = 1 + |t| := Real.rpow_one _
    have hA3 : (q : ℝ) ^ (3 / 4 + ε') ≤ q := by
      calc (q : ℝ) ^ (3 / 4 + ε') ≤ (q : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hq1 (by rw [hε']; linarith)
        _ = q := Real.rpow_one _
    have hp1 : 0 ≤ ylen θ q * (q : ℝ) ^ (1 / 2 + ε') := by positivity
    have hp2 : 0 ≤ (1 + |t|) ^ (1 / 2 + ε') := by positivity
    have hp3 : 0 ≤ (q : ℝ) ^ (3 / 4 + ε') := by positivity
    have hL28 : Lq q ^ 2 ≤ Lq q ^ 8 := pow_le_pow_right₀ hL (by norm_num)
    have hX0' : 0 ≤ X := by rw [hX]; positivity
    have hXle : X ≤ 4 * ((q : ℝ) * Lq q ^ 8 * (1 + |t|) ^ 7) := by
      have hin : ylen θ q * (q : ℝ) ^ (1 / 2 + ε') * (1 + |t|) ^ (1 / 2 + ε') +
          (q : ℝ) ^ (3 / 4 + ε') ≤ q * (1 + |t|) + q := by
        have := mul_le_mul hA1 hA2 hp2 hq0.le
        linarith
      have hin0 : 0 ≤ ylen θ q * (q : ℝ) ^ (1 / 2 + ε') * (1 + |t|) ^ (1 / 2 + ε') +
          (q : ℝ) ^ (3 / 4 + ε') := by positivity
      have h3 : (ylen θ q * (q : ℝ) ^ (1 / 2 + ε') * (1 + |t|) ^ (1 / 2 + ε') +
          (q : ℝ) ^ (3 / 4 + ε')) * Lq q ^ 2 ≤ (q * (1 + |t|) + q) * Lq q ^ 8 :=
        mul_le_mul hin hL28 (by positivity) (by positivity)
      have h4 : (q : ℝ) * Lq q ^ 8 * (1 + |t|) ≤ (q : ℝ) * Lq q ^ 8 * (1 + |t|) ^ 7 :=
        mul_le_mul_of_nonneg_left hpow7 (by positivity)
      have h5 : (q : ℝ) * Lq q ^ 8 ≤ (q : ℝ) * Lq q ^ 8 * (1 + |t|) := by
        nlinarith [mul_nonneg hq0.le (by linarith : (0 : ℝ) ≤ Lq q ^ 8)]
      rw [hX]; nlinarith
    exact ⟨fin _ X h1 hX0' hXle, fin _ X h2 hX0' hXle⟩
  · obtain ⟨h1, h2⟩ := hlarge ht
    set ℓ := Real.log (q * |t|) with hℓ
    have ht0 : 0 < |t| := by linarith
    have hqt : 1 ≤ (q : ℝ) * |t| := one_le_mul_of_one_le_of_one_le hq1 (by linarith)
    have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hqt
    have hℓ2 : ℓ ≤ 2 * (1 + |t|) := by
      rw [hℓ, Real.log_mul hq0.ne' ht0.ne']
      have a1 : Real.log q ≤ Real.log |t| := Real.log_le_log hq0 ht.le
      have a2 := Real.log_le_sub_one_of_pos ht0
      linarith
    have hq_t : (q : ℝ) ≤ 1 + |t| := by linarith
    have hX0' : 0 ≤ (q : ℝ) ^ 2 * (1 + |t|) * ylen θ q ^ 2 * ℓ ^ 2 := by positivity
    have hXle : (q : ℝ) ^ 2 * (1 + |t|) * ylen θ q ^ 2 * ℓ ^ 2 ≤
        4 * ((q : ℝ) * Lq q ^ 8 * (1 + |t|) ^ 7) := by
      calc (q : ℝ) ^ 2 * (1 + |t|) * ylen θ q ^ 2 * ℓ ^ 2
          ≤ (1 + |t|) ^ 2 * (1 + |t|) * (1 + |t|) ^ 2 * (2 * (1 + |t|)) ^ 2 := by
            gcongr
            exact hyq.trans hq_t
        _ = 4 * (1 + |t|) ^ 7 := by ring
        _ ≤ 4 * ((q : ℝ) * Lq q ^ 8 * (1 + |t|) ^ 7) := by
            have : 1 ≤ (q : ℝ) * Lq q ^ 8 := one_le_mul_of_one_le_of_one_le hq1 hL8
            have h7 : 0 ≤ (1 + |t|) ^ 7 := by positivity
            exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h7 this) (by norm_num)
    exact ⟨fin _ _ h1 hX0' hXle, fin _ _ h2 hX0' hXle⟩

/-! ## The three error terms of thm:cont -/

/-- The error term on |t| ≤ T + 1 (lines 1863-1864): for T ≤ L^A, L ≥ 24 and
    L^{A+(A+1)(1/2+ε)+3} ≤ q^{2ε},
    (y q^{1/2+ε}(T+2)^{1/2+ε} + q^{3/4+ε}) L³ T ≤ 2 q^{1−δ}, δ = min(1/2−θ, 1/4) − 3ε. -/
theorem Emax_le_sct {θ ε A T : ℝ} {q : ℕ} (hε : 0 < ε) (hA : 1 ≤ A) (hL : 24 ≤ Lq q)
    (hT : 0 < T) (hTA : T ≤ Lq q ^ A) (hq1 : (1 : ℝ) ≤ q)
    (hD : Lq q ^ (A + (A + 1) * (1 / 2 + ε) + 3) ≤ (q : ℝ) ^ (2 * ε)) :
    (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (T + 2) ^ (1 / 2 + ε) + (q : ℝ) ^ (3 / 4 + ε)) *
        Lq q ^ 3 * T ≤ 2 * (q : ℝ) ^ (1 - (min (1 / 2 - θ) (1 / 4) - 3 * ε)) := by
  set L := Lq q with hLdef
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hLA1 : 1 ≤ L ^ A := Real.one_le_rpow hL1 (by linarith)
  have hLA0 : 0 < L ^ A := by linarith
  have hT2L : T + 2 ≤ L ^ (A + 1) := by
    rw [Real.rpow_add_one hL0.ne']
    linarith [mul_le_mul_of_nonneg_left hL hLA0.le]
  have hL3 : L ^ 3 = L ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hD1 : (T + 2) ^ (1 / 2 + ε) * L ^ 3 * T ≤ (q : ℝ) ^ (2 * ε) := by
    refine le_trans ?_ hD
    have e1 : (T + 2) ^ (1 / 2 + ε) ≤ L ^ ((A + 1) * (1 / 2 + ε)) := by
      rw [Real.rpow_mul hL0.le]
      exact Real.rpow_le_rpow (by positivity) hT2L (by positivity)
    have e2 : L ^ (A + (A + 1) * (1 / 2 + ε) + 3) =
        L ^ ((A + 1) * (1 / 2 + ε)) * L ^ 3 * L ^ A := by
      rw [hL3, ← Real.rpow_add hL0, ← Real.rpow_add hL0]; ring_nf
    rw [e2]
    have : 0 ≤ (T + 2) ^ (1 / 2 + ε) := by positivity
    gcongr
  have hD2 : L ^ 3 * T ≤ (q : ℝ) ^ (2 * ε) := by
    refine le_trans ?_ hD
    have e2 : L ^ (A + 3) = L ^ 3 * L ^ A := by
      rw [hL3, ← Real.rpow_add hL0]; ring_nf
    have hAe : A + 3 ≤ A + (A + 1) * (1 / 2 + ε) + 3 := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ A + 1) (by linarith : (0 : ℝ) ≤ 1 / 2 + ε)
      linarith
    calc L ^ 3 * T ≤ L ^ 3 * L ^ A := by gcongr
      _ = L ^ (A + 3) := e2.symm
      _ ≤ L ^ (A + (A + 1) * (1 / 2 + ε) + 3) := Real.rpow_le_rpow_of_exponent_le hL1 hAe
  have hmin1 := min_le_left (1 / 2 - θ) (1 / 4)
  have hmin2 := min_le_right (1 / 2 - θ) (1 / 4)
  have hY1 : ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (q : ℝ) ^ (2 * ε) ≤
      (q : ℝ) ^ (1 - (min (1 / 2 - θ) (1 / 4) - 3 * ε)) := by
    unfold ylen
    rw [← Real.rpow_add hq0, ← Real.rpow_add hq0]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have hY2 : (q : ℝ) ^ (3 / 4 + ε) * (q : ℝ) ^ (2 * ε) ≤
      (q : ℝ) ^ (1 - (min (1 / 2 - θ) (1 / 4) - 3 * ε)) := by
    rw [← Real.rpow_add hq0]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have p1 : 0 ≤ ylen θ q * (q : ℝ) ^ (1 / 2 + ε) := by unfold ylen; positivity
  have p2 : 0 ≤ (q : ℝ) ^ (3 / 4 + ε) := by positivity
  have i1 := mul_le_mul_of_nonneg_left hD1 p1
  have i2 := mul_le_mul_of_nonneg_left hD2 p2
  have hEe : (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (T + 2) ^ (1 / 2 + ε) + (q : ℝ) ^ (3 / 4 + ε)) *
      L ^ 3 * T = ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * ((T + 2) ^ (1 / 2 + ε) * L ^ 3 * T) +
        (q : ℝ) ^ (3 / 4 + ε) * (L ^ 3 * T) := by ring
  rw [hEe]
  linarith [i1, i2, hY1, hY2]

/-- q L² ≤ (8π/T₀)(q−1) 𝔪(w) L³ (log(T+2)/L) for 𝔪(w) ≥ T/(2π), T ≥ T₀ > 0, q ≥ 2. -/
theorem qL2_le_sct {T₀ T m L : ℝ} {q : ℕ} (hq2 : 2 ≤ q) (hL0 : 0 < L) (hT₀ : 0 < T₀)
    (hT0T : T₀ ≤ T) (hm : T / (2 * Real.pi) ≤ m) :
    (q : ℝ) * L ^ 2 ≤ 8 * Real.pi / T₀ * (((q : ℝ) - 1) * m * L ^ 3 * (Real.log (T + 2) / L)) := by
  have hπ := Real.pi_pos
  have hq2r : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hqm0 : 0 ≤ (q : ℝ) - 1 := by linarith
  have hlog2 : 1 / 2 ≤ Real.log (T + 2) := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ Real.log (T + 2) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hm' : T₀ ≤ 2 * Real.pi * m := by
    have h1 : T₀ / (2 * Real.pi) ≤ m := le_trans (by gcongr) hm
    rw [div_le_iff₀ (by positivity)] at h1; linarith
  have hm0 : 0 ≤ m := by
    have : 0 ≤ T / (2 * Real.pi) := by have : 0 < T := by linarith
                                       positivity
    linarith
  have hXe : ((q : ℝ) - 1) * m * L ^ 3 * (Real.log (T + 2) / L) =
      ((q : ℝ) - 1) * L ^ 2 * Real.log (T + 2) * m := by
    field_simp
  rw [hXe, div_mul_eq_mul_div, le_div_iff₀ hT₀]
  have s1 : (q : ℝ) * L ^ 2 * T₀ ≤ (q : ℝ) * L ^ 2 * (2 * Real.pi * m) :=
    mul_le_mul_of_nonneg_left hm' (by positivity)
  have e1 : (q : ℝ) / 2 * (1 / 2) ≤ ((q : ℝ) - 1) * Real.log (T + 2) :=
    mul_le_mul (by linarith) hlog2 (by norm_num) hqm0
  have h4 : (q : ℝ) ≤ 4 * (((q : ℝ) - 1) * Real.log (T + 2)) := by linarith
  have h0 : 0 ≤ 2 * Real.pi * L ^ 2 * m := by positivity
  have s2 : (q : ℝ) * L ^ 2 * (2 * Real.pi * m) ≤
      8 * Real.pi * (((q : ℝ) - 1) * L ^ 2 * Real.log (T + 2) * m) := by
    calc (q : ℝ) * L ^ 2 * (2 * Real.pi * m) = (2 * Real.pi * L ^ 2 * m) * q := by ring
      _ ≤ (2 * Real.pi * L ^ 2 * m) * (4 * (((q : ℝ) - 1) * Real.log (T + 2))) :=
          mul_le_mul_of_nonneg_left h4 h0
      _ = 8 * Real.pi * (((q : ℝ) - 1) * L ^ 2 * Real.log (T + 2) * m) := by ring
  linarith

/-- The pointwise bounds of `component_sct` in the shape of `abs_integral_mul_wR_le_sct`. -/
theorem pointwise_shape_sct {θ ε Kp Kc c T : ℝ} {q : ℕ} (hε : 0 < ε) (hKp : 0 ≤ Kp)
    (hq1 : (1 : ℝ) ≤ q) (hL1 : 1 ≤ Lq q) {G : ℝ → ℝ}
    (hin : ∀ t, |t| ≤ T + 1 → |G t - ((q : ℝ) - 1) * Lq q ^ 3 * c| ≤
      Kp * (((q : ℝ) - 1) * Lq q ^ 2 * Real.log (|t| + 2) +
        (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) + (q : ℝ) ^ (3 / 4 + ε)) *
          Lq q ^ 3))
    (hout : ∀ t, |G t| ≤ Kc * ((q : ℝ) * Lq q ^ 8 * (Lq q + 7) ^ 3) * (1 + |t|) ^ 10) :
    (∀ t, |t| ≤ T + 1 → |G t - ((q : ℝ) - 1) * Lq q ^ 3 * c| ≤
      Kp * (((q : ℝ) - 1) * Lq q ^ 2) * Real.log (|t| + 2) +
        Kp * ((ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (T + 2) ^ (1 / 2 + ε) +
          (q : ℝ) ^ (3 / 4 + ε)) * Lq q ^ 3)) ∧
    (∀ t, |G t - ((q : ℝ) - 1) * Lq q ^ 3 * c| ≤
      ((Kc + |c|) * ((q : ℝ) * Lq q ^ 8 * (Lq q + 7) ^ 3)) * (1 + |t|) ^ 10) := by
  set L := Lq q with hLdef
  have hy0 : 0 ≤ ylen θ q := by unfold ylen; positivity
  have hqm0 : 0 ≤ (q : ℝ) - 1 := by linarith
  constructor
  · intro t ht
    refine (hin t ht).trans ?_
    have h1 : (1 + |t|) ^ (1 / 2 + ε) ≤ (T + 2) ^ (1 / 2 + ε) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ ylen θ q * (q : ℝ) ^ (1 / 2 + ε))
    have h3 : (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) +
        (q : ℝ) ^ (3 / 4 + ε)) * L ^ 3 ≤ (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (T + 2) ^ (1 / 2 + ε) +
          (q : ℝ) ^ (3 / 4 + ε)) * L ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc Kp * (((q : ℝ) - 1) * L ^ 2 * Real.log (|t| + 2) +
          (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) + (q : ℝ) ^ (3 / 4 + ε)) *
            L ^ 3)
        ≤ Kp * (((q : ℝ) - 1) * L ^ 2 * Real.log (|t| + 2) +
          (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (T + 2) ^ (1 / 2 + ε) + (q : ℝ) ^ (3 / 4 + ε)) *
            L ^ 3) := mul_le_mul_of_nonneg_left (by linarith) hKp
      _ = _ := by ring
  · intro t
    set W := (q : ℝ) * L ^ 8 * (L + 7) ^ 3 with hW
    have hP1 : 1 ≤ (1 + |t|) ^ 10 := one_le_pow₀ (by linarith [abs_nonneg t])
    have hL7 : 1 ≤ (L + 7) ^ 3 := one_le_pow₀ (by linarith)
    have h1 : ((q : ℝ) - 1) * L ^ 3 ≤ W * (1 + |t|) ^ 10 := by
      have e1 : ((q : ℝ) - 1) * L ^ 3 ≤ (q : ℝ) * L ^ 8 :=
        mul_le_mul (by linarith) (pow_le_pow_right₀ hL1 (by norm_num)) (by positivity)
          (by positivity)
      have e2 : (q : ℝ) * L ^ 8 ≤ W * (1 + |t|) ^ 10 := by
        rw [hW, show (q : ℝ) * L ^ 8 * (L + 7) ^ 3 * (1 + |t|) ^ 10 =
          ((q : ℝ) * L ^ 8) * ((L + 7) ^ 3 * (1 + |t|) ^ 10) by ring]
        exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hL7 hP1)
      linarith
    have hk' : |((q : ℝ) - 1) * L ^ 3 * c| ≤ |c| * W * (1 + |t|) ^ 10 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((q : ℝ) - 1) * L ^ 3)]
      calc ((q : ℝ) - 1) * L ^ 3 * |c| ≤ W * (1 + |t|) ^ 10 * |c| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg c)
        _ = |c| * W * (1 + |t|) ^ 10 := by ring
    calc |G t - ((q : ℝ) - 1) * L ^ 3 * c| ≤ |G t| + |((q : ℝ) - 1) * L ^ 3 * c| := abs_sub _ _
      _ ≤ Kc * W * (1 + |t|) ^ 10 + |c| * W * (1 + |t|) ^ 10 := add_le_add (hout t) hk'
      _ = ((Kc + |c|) * W) * (1 + |t|) ^ 10 := by ring

/-! ## One estimate of thm:cont -/

/-- One of the two estimates of thm:cont at a fixed q and T, for a continuous G with the
    pointwise asymptotic of cont_pointwise on |t| ≤ T + 1 and the polynomial bound for all t;
    the facts about q (admissibility, the tail and the L-power conditions) are hypotheses. -/
theorem component_sct {θ ε A T₀ Kp Kc c T : ℝ} (hε : 0 < ε)
    (hA : 1 ≤ A) (hT₀ : 0 < T₀) (hKp : 0 ≤ Kp) (hKc : 0 ≤ Kc)
    {q : ℕ} (hq2 : 2 ≤ q) (hL : 24 ≤ Lq q) (hadm : Admissible (sigma q) T) (hT0T : T₀ ≤ T)
    (hTA : T ≤ Lq q ^ A)
    (htail : Lq q ^ 6 * (Lq q + 7) ^ 3 * (1 + T) ^ (4 + 10) * sigma q *
      Real.exp (-1 / (2 * sigma q ^ 2)) ≤ 1)
    (hD : Lq q ^ (A + (A + 1) * (1 / 2 + ε) + 3) ≤ (q : ℝ) ^ (2 * ε))
    {G : ℝ → ℝ} (hG : Continuous G)
    (hin : ∀ t, |t| ≤ T + 1 → |G t - ((q : ℝ) - 1) * Lq q ^ 3 * c| ≤
      Kp * (((q : ℝ) - 1) * Lq q ^ 2 * Real.log (|t| + 2) +
        (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) + (q : ℝ) ^ (3 / 4 + ε)) *
          Lq q ^ 3))
    (hout : ∀ t, |G t| ≤ Kc * ((q : ℝ) * Lq q ^ 8 * (Lq q + 7) ^ 3) * (1 + |t|) ^ 10) :
    (2 * Real.pi)⁻¹ * |∫ t, (G t - ((q : ℝ) - 1) * Lq q ^ 3 * c) * wR (sigma q) T t| ≤
      (2 * Kp + 128 * Real.sqrt Real.pi * tailC (4 + 10) * (Kc + |c|) / T₀) *
          (((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 * (Real.log (T + 2) / Lq q)) +
        2 * Kp * (q : ℝ) ^ (1 - (min (1 / 2 - θ) (1 / 4) - 3 * ε)) := by
  have hL0 : 0 < Lq q := by linarith
  have hL1 : 1 ≤ Lq q := by linarith
  have hσ0 : 0 < sigma q := sigma_pos hq2
  have hσ1 : sigma q ≤ 1 := by linarith [hadm.1]
  have hT : 0 < T := lt_of_lt_of_le hT₀ hT0T
  have hq2r : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  obtain ⟨hin', hout'⟩ := pointwise_shape_sct hε hKp hq1 hL1 hin hout
  have hy0 : 0 ≤ ylen θ q := by unfold ylen; positivity
  have ha0 : 0 ≤ Kp * (((q : ℝ) - 1) * Lq q ^ 2) := by
    have : 0 ≤ (q : ℝ) - 1 := by linarith
    positivity
  have hb0 : 0 ≤ Kp * ((ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (T + 2) ^ (1 / 2 + ε) +
      (q : ℝ) ^ (3 / 4 + ε)) * Lq q ^ 3) := by positivity
  have hI := abs_integral_mul_wR_le_sct (g := fun t => G t - ((q : ℝ) - 1) * Lq q ^ 3 * c)
    hσ0 hσ1 hT (hG.sub continuous_const) ha0 hb0 hin' hout'
  have hmw : (2 * Real.pi)⁻¹ * ∫ t, wR (sigma q) T t = mw (sigma q) T := rfl
  have hmwlo := le_mw_of_admissible hσ0 hT hadm
  have hmwhi := mw_le_of_admissible hσ0 hT hadm
  have hmw0 : 0 ≤ mw (sigma q) T := le_trans (by positivity) hmwlo
  have hmwT : mw (sigma q) T ≤ T := by
    refine hmwhi.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ 2 * Real.pi by linarith) hT.le]
  set X := ((q : ℝ) - 1) * mw (sigma q) T * Lq q ^ 3 * (Real.log (T + 2) / Lq q) with hX
  have hXe : X = ((q : ℝ) - 1) * Lq q ^ 2 * Real.log (T + 2) * mw (sigma q) T := by
    rw [hX]; field_simp
  set Y := (q : ℝ) ^ (1 - (min (1 / 2 - θ) (1 / 4) - 3 * ε)) with hY
  -- T1
  have hT1 : Kp * (((q : ℝ) - 1) * Lq q ^ 2) * Real.log (T + 3) * mw (sigma q) T ≤
      2 * Kp * X := by
    have hl : Real.log (T + 3) ≤ 2 * Real.log (T + 2) := by
      have e2 : (T + 2) ^ 2 = T ^ 2 + 4 * T + 4 := by ring
      have hT2 := sq_nonneg T
      have h1 : Real.log (T + 3) ≤ Real.log ((T + 2) ^ 2) :=
        Real.log_le_log (by linarith) (by rw [e2]; linarith)
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith
    rw [hXe]
    have h0 : 0 ≤ Kp * (((q : ℝ) - 1) * Lq q ^ 2) * mw (sigma q) T := by positivity
    calc Kp * (((q : ℝ) - 1) * Lq q ^ 2) * Real.log (T + 3) * mw (sigma q) T
        = (Kp * (((q : ℝ) - 1) * Lq q ^ 2) * mw (sigma q) T) * Real.log (T + 3) := by ring
      _ ≤ (Kp * (((q : ℝ) - 1) * Lq q ^ 2) * mw (sigma q) T) * (2 * Real.log (T + 2)) :=
          mul_le_mul_of_nonneg_left hl h0
      _ = 2 * Kp * (((q : ℝ) - 1) * Lq q ^ 2 * Real.log (T + 2) * mw (sigma q) T) := by ring
  -- T2
  have hT2 : Kp * ((ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (T + 2) ^ (1 / 2 + ε) +
      (q : ℝ) ^ (3 / 4 + ε)) * Lq q ^ 3) * mw (sigma q) T ≤ 2 * Kp * Y := by
    have hE := Emax_le_sct (θ := θ) hε hA hL hT hTA hq1 hD
    calc Kp * ((ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (T + 2) ^ (1 / 2 + ε) +
          (q : ℝ) ^ (3 / 4 + ε)) * Lq q ^ 3) * mw (sigma q) T
        ≤ Kp * ((ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (T + 2) ^ (1 / 2 + ε) +
          (q : ℝ) ^ (3 / 4 + ε)) * Lq q ^ 3) * T := mul_le_mul_of_nonneg_left hmwT hb0
      _ = Kp * ((ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (T + 2) ^ (1 / 2 + ε) +
          (q : ℝ) ^ (3 / 4 + ε)) * Lq q ^ 3 * T) := by ring
      _ ≤ Kp * (2 * Y) := mul_le_mul_of_nonneg_left hE hKp
      _ = 2 * Kp * Y := by ring
  -- T3
  set Tail := 32 * Real.sqrt Real.pi * tailC (4 + 10) * (1 + T) ^ (4 + 10) * sigma q *
    Real.exp (-1 / (2 * sigma q ^ 2)) with hTail
  have hT3 : (2 * Real.pi)⁻¹ * ((Kc + |c|) * ((q : ℝ) * Lq q ^ 8 * (Lq q + 7) ^ 3) * Tail) ≤
      128 * Real.sqrt Real.pi * tailC (4 + 10) * (Kc + |c|) / T₀ * X := by
    have hC0 : 0 ≤ (Kc + |c|) * (32 * Real.sqrt Real.pi * tailC (4 + 10)) := by
      have := tailC_pos (4 + 10); positivity
    have hBT : (Kc + |c|) * ((q : ℝ) * Lq q ^ 8 * (Lq q + 7) ^ 3) * Tail ≤
        (Kc + |c|) * (32 * Real.sqrt Real.pi * tailC (4 + 10)) * ((q : ℝ) * Lq q ^ 2) := by
      have e : (Kc + |c|) * ((q : ℝ) * Lq q ^ 8 * (Lq q + 7) ^ 3) * Tail =
          (Kc + |c|) * (32 * Real.sqrt Real.pi * tailC (4 + 10)) *
          ((q : ℝ) * Lq q ^ 2) * (Lq q ^ 6 * (Lq q + 7) ^ 3 * (1 + T) ^ (4 + 10) * sigma q *
            Real.exp (-1 / (2 * sigma q ^ 2))) := by
        rw [hTail]; ring
      rw [e]
      exact mul_le_of_le_one_right (by positivity) htail
    have hqX := qL2_le_sct hq2 hL0 hT₀ hT0T hmwlo
    rw [← hX] at hqX
    calc (2 * Real.pi)⁻¹ * ((Kc + |c|) * ((q : ℝ) * Lq q ^ 8 * (Lq q + 7) ^ 3) * Tail)
        ≤ (2 * Real.pi)⁻¹ * ((Kc + |c|) * (32 * Real.sqrt Real.pi * tailC (4 + 10)) *
            (8 * Real.pi / T₀ * X)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hBT.trans (mul_le_mul_of_nonneg_left hqX hC0)
      _ = 128 * Real.sqrt Real.pi * tailC (4 + 10) * (Kc + |c|) / T₀ * X := by
          field_simp; ring
  -- assembly
  have hfin := mul_le_mul_of_nonneg_left hI (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)
  have e : (2 * Real.pi)⁻¹ * ((Kp * (((q : ℝ) - 1) * Lq q ^ 2) * Real.log (T + 3) +
      Kp * ((ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (T + 2) ^ (1 / 2 + ε) +
        (q : ℝ) ^ (3 / 4 + ε)) * Lq q ^ 3)) * (∫ t, wR (sigma q) T t) +
      (Kc + |c|) * ((q : ℝ) * Lq q ^ 8 * (Lq q + 7) ^ 3) * Tail) =
      Kp * (((q : ℝ) - 1) * Lq q ^ 2) * Real.log (T + 3) * mw (sigma q) T +
      Kp * ((ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (T + 2) ^ (1 / 2 + ε) +
        (q : ℝ) ^ (3 / 4 + ε)) * Lq q ^ 3) * mw (sigma q) T +
      (2 * Real.pi)⁻¹ * ((Kc + |c|) * ((q : ℝ) * Lq q ^ 8 * (Lq q + 7) ^ 3) * Tail) := by
    rw [← hmw]; ring
  rw [e] at hfin
  linarith [hT1, hT2, hT3]

end ZetaGap.Paper1
