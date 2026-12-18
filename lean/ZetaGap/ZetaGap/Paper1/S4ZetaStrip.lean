/-
  ZetaGap/Paper1/S4ZetaStrip.lean -- an elementary polynomial bound for ζ in the strip
  (Section 4.5 of paper 1, `after-grh/paper1-arxiv/cgg-family-arxiv.tex`; milestone M6e).

  The proof of lem:scaling (lines 1327-1330) uses "the convexity bound for ζ on Re ≥ 0.85".
  This file proves, unconditionally, the weaker elementary bound

      |ζ(σ+it)| ≤ C(σ₀, δ) (|t| + 3)^{1−σ₀}      (σ ≥ σ₀, |s − 1| ≥ δ, 0 < σ₀ < 1),

  from the summation-by-parts representation [Tit86, (2.1.4)]
      ζ(s) = Σ_{n≤N} n^{−s} − N^{1−s}/(1−s) − N^{−s}/2 + s ∫_N^∞ (⌊x⌋ + 1/2 − x) x^{−s−1} dx,
  which is `riemannZeta0` / `Zeta0EqZeta` of the vendored PNT+ port, taken with N = ⌊|t|⌋.
  It replaces the convexity bound in that use (exponent 1 − σ₀ instead of (1 − σ₀)/2).

  `zetaStrip_bound`: the bound. Cases: |t| ≤ 3 and Re s ≤ 2 (the RvM half-plane bound
  `norm_riemannZeta_le_of_re_pos`, bounded there as |s − 1| ≥ δ); Re s ≥ 2 (|ζ| ≤ π²/6 < 2);
  |t| > 3 and Re s ≤ 2 (the representation with N = ⌊|t|⌋, Σ_{n≤N} n^{−σ₀} ≤ N^{1−σ₀}/(1−σ₀)
  by Bernoulli's inequality, and |t|/N ≤ 2).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4EulerDefs
import ZetaGap.Upstream.RvM.ZetaGrowth

open Complex MeasureTheory Set

namespace ZetaGap.Paper1

/-- Bernoulli step: for N ∈ ℕ and a = 1 − σ₀ ∈ (0, 1),
    a (N+1)^{−σ₀} ≤ (N+1)^a − N^a. -/
private lemma zStrip_step {σ₀ : ℝ} (h0 : 0 < σ₀) (h1 : σ₀ < 1) (N : ℕ) :
    (1 - σ₀) * ((N : ℝ) + 1) ^ (-σ₀) ≤ ((N : ℝ) + 1) ^ (1 - σ₀) - (N : ℝ) ^ (1 - σ₀) := by
  have hM : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hb := _root_.rpow_one_add_le_one_add_mul_self (s := -1 / ((N : ℝ) + 1))
    (by rw [le_div_iff₀ hM]; nlinarith [(N.cast_nonneg : (0 : ℝ) ≤ N)])
    (p := 1 - σ₀) (by linarith) (by linarith)
  have heq : 1 + -1 / ((N : ℝ) + 1) = (N : ℝ) / ((N : ℝ) + 1) := by field_simp; ring
  rw [heq, Real.div_rpow (by positivity) hM.le] at hb
  have hpos : 0 < ((N : ℝ) + 1) ^ (1 - σ₀) := Real.rpow_pos_of_pos hM _
  rw [div_le_iff₀ hpos] at hb
  have hsub : ((N : ℝ) + 1) ^ (-σ₀) = ((N : ℝ) + 1) ^ (1 - σ₀) / ((N : ℝ) + 1) := by
    rw [show -σ₀ = (1 - σ₀) - 1 by ring, Real.rpow_sub_one hM.ne']
  rw [hsub]
  have : (1 + (1 - σ₀) * (-1 / ((N : ℝ) + 1))) * ((N : ℝ) + 1) ^ (1 - σ₀)
      = ((N : ℝ) + 1) ^ (1 - σ₀) - (1 - σ₀) * (((N : ℝ) + 1) ^ (1 - σ₀) / ((N : ℝ) + 1)) := by
    field_simp; ring
  linarith

/-- Σ_{n ≤ N} n^{−σ₀} ≤ N^{1−σ₀}/(1−σ₀) (the n = 0 term is 0^{−σ₀} = 0). -/
private lemma zStrip_sum_le {σ₀ : ℝ} (h0 : 0 < σ₀) (h1 : σ₀ < 1) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (n : ℝ) ^ (-σ₀) ≤ (N : ℝ) ^ (1 - σ₀) / (1 - σ₀) := by
  have ha : 0 < 1 - σ₀ := by linarith
  induction N with
  | zero =>
    simp [Real.zero_rpow (by linarith : (-σ₀) ≠ 0), Real.zero_rpow ha.ne']
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hs := zStrip_step h0 h1 N
    push_cast
    rw [le_div_iff₀ ha] at ih ⊢
    linarith

/-- The case |t| > 3, σ₀ ≤ Re s ≤ 2: with N = ⌊|t|⌋, ζ(s) = ζ₀(N, s) (`Zeta0EqZeta`) and
    |ζ(s)| ≤ (7/2 + 1/(1−σ₀) + 2/σ₀) N^{1−σ₀}. -/
private lemma zStrip_large {σ₀ : ℝ} (h0 : 0 < σ₀) (h1 : σ₀ < 1) {s : ℂ} (hσ : σ₀ ≤ s.re)
    (hσ2 : s.re ≤ 2) (ht : 3 < |s.im|) :
    ‖riemannZeta s‖ ≤ (7 / 2 + 1 / (1 - σ₀) + 2 / σ₀) * (⌊|s.im|⌋₊ : ℝ) ^ (1 - σ₀) := by
  set N := ⌊|s.im|⌋₊ with hNdef
  have hσpos : 0 < s.re := by linarith
  have hNpos : 0 < N := Nat.floor_pos.mpr (by linarith)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have htN : |s.im| / N ≤ 2 := (Nat.self_div_floor_bound (t := s.im) (by linarith)).2
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at ht
  have hs0 : s ≠ 0 := by rintro rfl; simp at hσpos
  have ha : 0 < 1 - σ₀ := by linarith
  set X := (N : ℝ) ^ (1 - σ₀) with hX
  have hX1 : 1 ≤ X := Real.one_le_rpow hN1 ha.le
  rw [← Zeta0EqZeta hNpos hσpos hs1, riemannZeta0]
  have hT1 : ‖∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s‖ ≤ X / (1 - σ₀) := by
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun n _ => ?_).trans (zStrip_sum_le h0 h1 N))
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow hs0, Real.zero_rpow (by linarith : (-σ₀) ≠ 0)]
    · rw [norm_div, norm_one, norm_natCast_cpow_of_pos hn, one_div,
        ← Real.rpow_neg (Nat.cast_nonneg _)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  have hT2 : ‖-(N : ℂ) ^ (1 - s) / (1 - s)‖ ≤ X := by
    rw [norm_div, norm_neg, norm_natCast_cpow_of_pos hNpos]
    have h1s : 1 ≤ ‖1 - s‖ := by
      have := Complex.abs_im_le_norm (1 - s)
      simp only [sub_im, one_im, zero_sub, abs_neg] at this
      linarith
    simp only [sub_re, one_re]
    rw [div_le_iff₀ (by linarith)]
    calc (N : ℝ) ^ (1 - s.re) ≤ X := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ ≤ X * ‖1 - s‖ := le_mul_of_one_le_right (by linarith) h1s
  have hT3 : ‖-(N : ℂ) ^ (-s) / 2‖ ≤ 1 / 2 := by
    rw [norm_div, norm_neg, norm_natCast_cpow_of_pos hNpos]
    simp only [neg_re, Complex.norm_ofNat]
    have : (N : ℝ) ^ (-s.re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    linarith
  have hT4 : ‖s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖
      ≤ 1 + 2 / σ₀ * X := by
    have hint := ZetaBnd_aux1b N hNpos (σ := s.re) (t := s.im) hσpos
    rw [re_add_im] at hint
    rw [norm_mul]
    have hns : ‖s‖ ≤ s.re + |s.im| := by
      have := Complex.norm_le_abs_re_add_abs_im s
      rwa [abs_of_pos hσpos] at this
    have hNs1 : (N : ℝ) ^ (-s.re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    have hkey : |s.im| * (N : ℝ) ^ (-s.re) ≤ 2 * X := by
      have hsplit : (N : ℝ) ^ (-s.re) = (N : ℝ) ^ (1 - s.re) / N := by
        rw [show -s.re = (1 - s.re) - 1 by ring, Real.rpow_sub_one (by positivity)]
      rw [hsplit, mul_div_assoc', mul_comm, mul_div_assoc]
      calc (N : ℝ) ^ (1 - s.re) * (|s.im| / N) ≤ X * 2 :=
            mul_le_mul (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) htN
              (by positivity) (by positivity)
        _ = 2 * X := by ring
    have hdiv : |s.im| * (N : ℝ) ^ (-s.re) / s.re ≤ 2 / σ₀ * X := by
      calc |s.im| * (N : ℝ) ^ (-s.re) / s.re ≤ 2 * X / s.re := by gcongr
        _ ≤ 2 * X / σ₀ := by gcongr
        _ = 2 / σ₀ * X := by ring
    calc ‖s‖ * ‖∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖
        ≤ (s.re + |s.im|) * ((N : ℝ) ^ (-s.re) / s.re) := by gcongr
      _ = (N : ℝ) ^ (-s.re) + |s.im| * (N : ℝ) ^ (-s.re) / s.re := by
        field_simp
      _ ≤ 1 + 2 / σ₀ * X := by linarith
  calc _ ≤ _ := norm_add₄_le
    _ ≤ X / (1 - σ₀) + X + 1 / 2 + (1 + 2 / σ₀ * X) := by gcongr
    _ ≤ (7 / 2 + 1 / (1 - σ₀) + 2 / σ₀) * X := by
      rw [div_eq_mul_one_div X (1 - σ₀)]
      nlinarith

/-- **Elementary strip bound for ζ** (replaces "the convexity bound for ζ on Re ≥ 0.85" in the
    proof of lem:scaling, lines 1327-1330): for 0 < σ₀ < 1 and δ > 0,
    |ζ(s)| ≤ C (|Im s| + 3)^{1−σ₀} whenever Re s ≥ σ₀ and |s − 1| ≥ δ.
    One may take C = 4 + 1/δ + 7/σ₀ + 1/(1−σ₀). -/
theorem zetaStrip_bound {σ₀ δ : ℝ} (h0 : 0 < σ₀) (h1 : σ₀ < 1) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, σ₀ ≤ s.re → δ ≤ ‖s - 1‖ →
      ‖riemannZeta s‖ ≤ C * (|s.im| + 3) ^ (1 - σ₀) := by
  have ha : 0 < 1 - σ₀ := by linarith
  refine ⟨4 + 1 / δ + 7 / σ₀ + 1 / (1 - σ₀), by positivity, fun s hσ hs => ?_⟩
  have hσpos : 0 < s.re := by linarith
  have hY1 : 1 ≤ (|s.im| + 3) ^ (1 - σ₀) :=
    Real.one_le_rpow (by linarith [abs_nonneg s.im]) ha.le
  have hiδ : 0 < 1 / δ := by positivity
  have hiσ : 0 < 1 / σ₀ := by positivity
  have hia : 0 < 1 / (1 - σ₀) := by positivity
  have h7 : 0 < 7 / σ₀ := by positivity
  have h5 : 5 / σ₀ ≤ 7 / σ₀ := by gcongr; norm_num
  have h2' : 2 / σ₀ ≤ 7 / σ₀ := by gcongr; norm_num
  -- it suffices to bound ‖ζ s‖ by a constant K ≤ C times a quantity ≤ (|t|+3)^{1−σ₀}
  rcases le_or_gt 2 s.re with hσ2 | hσ2
  · -- Re s ≥ 2: ‖ζ s‖ ≤ π²/6 < 2
    have h := Zeta23.RvM.norm_riemannZeta_sub_one_le hσ2
    have hpi := Zeta23.RvM.pi_sq_div_six_sub_one_lt_one
    have h2 : ‖riemannZeta s‖ ≤ 2 := by
      have := norm_le_norm_add_norm_sub' (riemannZeta s) 1
      rw [norm_one] at this
      linarith
    calc ‖riemannZeta s‖ ≤ 2 * 1 := by linarith
      _ ≤ (4 + 1 / δ + 7 / σ₀ + 1 / (1 - σ₀)) * (|s.im| + 3) ^ (1 - σ₀) := by
        exact mul_le_mul (by linarith) hY1 zero_le_one (by positivity)
  rcases le_or_gt |s.im| 3 with ht | ht
  · -- |t| ≤ 3, Re s < 2: the RvM half-plane bound
    have hs1 : s ≠ 1 := by rintro rfl; simp at hs; linarith
    have h := Zeta23.RvM.norm_riemannZeta_le_of_re_pos hσpos hs1
    have hd : 1 / ‖1 - s‖ ≤ 1 / δ := by
      rw [norm_sub_rev]; gcongr
    have hns : ‖s‖ ≤ 5 := by
      have := Complex.norm_le_abs_re_add_abs_im s
      rw [abs_of_pos hσpos] at this
      linarith
    have hq : ‖s‖ / s.re ≤ 5 / σ₀ := by
      calc ‖s‖ / s.re ≤ 5 / s.re := by gcongr
        _ ≤ 5 / σ₀ := by gcongr
    calc ‖riemannZeta s‖ ≤ (1 / 2 + 1 / δ + 5 / σ₀) * 1 := by linarith
      _ ≤ (4 + 1 / δ + 7 / σ₀ + 1 / (1 - σ₀)) * (|s.im| + 3) ^ (1 - σ₀) := by
        exact mul_le_mul (by linarith) hY1 zero_le_one (by positivity)
  · -- |t| > 3, Re s < 2: the representation with N = ⌊|t|⌋
    have h := zStrip_large h0 h1 hσ hσ2.le ht
    have hN : (⌊|s.im|⌋₊ : ℝ) ^ (1 - σ₀) ≤ (|s.im| + 3) ^ (1 - σ₀) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by linarith [Nat.floor_le (abs_nonneg s.im)]) ha.le
    calc ‖riemannZeta s‖ ≤ (7 / 2 + 1 / (1 - σ₀) + 2 / σ₀) * (⌊|s.im|⌋₊ : ℝ) ^ (1 - σ₀) := h
      _ ≤ (4 + 1 / δ + 7 / σ₀ + 1 / (1 - σ₀)) * (|s.im| + 3) ^ (1 - σ₀) := by
        exact mul_le_mul (by linarith) hN (by positivity) (by positivity)

end ZetaGap.Paper1
