/-
  ZetaGap/Paper1/S5SsumTrivial.lean -- the trivial bound |S(ξ,η)| ≪ L³ for
  |Re ξ|, |Re η| ≤ C/L, used in the proof of Lemma lem:trivial (line 1805 of
  `after-grh/paper1-arxiv/cgg-family-arxiv.tex`: "|S(ξ,η)| ≪ L³ trivially";
  milestone M5c). No RH input.

  Proof: |b(h)| ≤ Σ_i |p_i|; for 1 ≤ g, h, k ≤ y and |Re ξ|, |Re η| ≤ C/L,
  |g^{1+ξ+η} h^{−1−ξ} k^{−1−η}| ≤ (g/hk) y^{4C/L} = (g/hk) e^{4Cθ}; and
  Σ_{h,k ≤ N} (h,k)/(hk) = Σ_{d ≤ N} φ(d) (Σ_{d | h ≤ N} 1/h)² ≤ H_N³ with
  H_N = Σ_{m ≤ N} 1/m ≤ 1 + log N ≤ 1 + θL.
-/
import ZetaGap.Paper1.S5SsumBound

open Complex

namespace ZetaGap.Paper1

/-- H_N = Σ_{1 ≤ m ≤ N} 1/m. -/
noncomputable def Hsum (N : ℕ) : ℝ := ∑ m ∈ Finset.Icc 1 N, (m : ℝ)⁻¹

theorem Hsum_le (N : ℕ) : Hsum N ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  have : ((harmonic N : ℚ) : ℝ) = Hsum N := by
    unfold Hsum
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  rw [← this]; exact h

theorem Hsum_nonneg (N : ℕ) : 0 ≤ Hsum N :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- Σ_{h ≤ N, d | h} 1/h ≤ H_N / d for d ≥ 1. -/
theorem sum_dvd_inv_le {N d : ℕ} (hd : 1 ≤ d) :
    ∑ h ∈ (Finset.Icc 1 N).filter (fun h => d ∣ h), (h : ℝ)⁻¹ ≤ (d : ℝ)⁻¹ * Hsum N := by
  set T := (Finset.Icc 1 N).filter (fun m => d * m ≤ N) with hT
  have himg : (Finset.Icc 1 N).filter (fun h => d ∣ h) = T.image (fun m => d * m) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, hT]
    constructor
    · rintro ⟨⟨h1, h2⟩, m, rfl⟩
      refine ⟨m, ⟨⟨?_, ?_⟩, h2⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0, mul_zero] at h1; omega
        · exact h0
      · calc m ≤ d * m := Nat.le_mul_of_pos_left m hd
          _ ≤ N := h2
    · rintro ⟨m, ⟨⟨hm1, -⟩, hm2⟩, rfl⟩
      exact ⟨⟨Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by omega) (by omega)), hm2⟩,
        dvd_mul_right d m⟩
  have hinj : Set.InjOn (fun m => d * m) T := fun a _ b _ h =>
    Nat.eq_of_mul_eq_mul_left (by omega) h
  rw [himg, Finset.sum_image hinj, Hsum, Finset.mul_sum]
  calc ∑ m ∈ T, ((d * m : ℕ) : ℝ)⁻¹ = ∑ m ∈ T, (d : ℝ)⁻¹ * (m : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun m _ => ?_
        push_cast; rw [mul_inv]
    _ ≤ ∑ m ∈ Finset.Icc 1 N, (d : ℝ)⁻¹ * (m : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity

/-- Σ_{h,k ≤ N} (h,k)/(hk) ≤ H_N³. -/
theorem sum_gcd_div_le (N : ℕ) :
    ∑ h ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, ((Nat.gcd h k : ℕ) : ℝ) * ((h : ℝ)⁻¹ * (k : ℝ)⁻¹)
      ≤ Hsum N ^ 3 := by
  set I := Finset.Icc 1 N with hI
  set A : ℕ → ℝ := fun h => (h : ℝ)⁻¹ with hA
  have hterm : ∀ h ∈ I, ∀ k ∈ I, ((Nat.gcd h k : ℕ) : ℝ) * ((h : ℝ)⁻¹ * (k : ℝ)⁻¹)
      = ∑ d ∈ I, if d ∣ h ∧ d ∣ k then (Nat.totient d : ℝ) * A h * A k else 0 := by
    intro h hh k hk
    rw [← Finset.sum_filter, ← divisors_gcd_eq_filter hh hk, ← Finset.sum_mul,
      ← Finset.sum_mul]
    have := Nat.sum_totient (Nat.gcd h k)
    rw [show (∑ d ∈ (Nat.gcd h k).divisors, (Nat.totient d : ℝ)) = ((Nat.gcd h k : ℕ) : ℝ) by
      exact_mod_cast this]
    simp only [hA]; ring
  rw [Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun k hk => hterm h hh k hk]
  have hswap : ∀ h ∈ I, (∑ k ∈ I, ∑ d ∈ I,
      if d ∣ h ∧ d ∣ k then (Nat.totient d : ℝ) * A h * A k else 0)
      = ∑ d ∈ I, ∑ k ∈ I, if d ∣ h ∧ d ∣ k then (Nat.totient d : ℝ) * A h * A k else 0 :=
    fun h _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
  have hd : ∀ d ∈ I, (∑ h ∈ I, ∑ k ∈ I,
      if d ∣ h ∧ d ∣ k then (Nat.totient d : ℝ) * A h * A k else 0)
      ≤ (d : ℝ)⁻¹ * Hsum N ^ 2 := by
    intro d hdI
    have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hdI).1
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
    have hfac : (∑ h ∈ I, ∑ k ∈ I,
        if d ∣ h ∧ d ∣ k then (Nat.totient d : ℝ) * A h * A k else 0)
        = (Nat.totient d : ℝ) * (∑ h ∈ I.filter (fun h => d ∣ h), A h) *
          (∑ k ∈ I.filter (fun k => d ∣ k), A k) := by
      rw [Finset.sum_filter, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h1 : d ∣ h <;> by_cases h2 : d ∣ k <;> simp only [h1, h2, and_self, and_true,
        and_false, ite_true, ite_false, mul_zero, zero_mul]
      ring
    rw [hfac]
    have h1 := sum_dvd_inv_le (N := N) hd1
    have hφ : (Nat.totient d : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
    have hS0 : 0 ≤ ∑ h ∈ I.filter (fun h => d ∣ h), A h :=
      Finset.sum_nonneg fun _ _ => by simp only [hA]; positivity
    calc (Nat.totient d : ℝ) * (∑ h ∈ I.filter (fun h => d ∣ h), A h) *
          (∑ k ∈ I.filter (fun k => d ∣ k), A k)
        ≤ (d : ℝ) * ((d : ℝ)⁻¹ * Hsum N) * ((d : ℝ)⁻¹ * Hsum N) := by
          have hH0 := Hsum_nonneg N
          refine mul_le_mul (mul_le_mul hφ ?_ hS0 hdR.le) ?_ ?_ (by positivity)
          · simpa [hA] using h1
          · simpa [hA] using h1
          · exact Finset.sum_nonneg fun _ _ => by simp only [hA]; positivity
      _ = (d : ℝ)⁻¹ * Hsum N ^ 2 := by field_simp
  calc ∑ d ∈ I, ∑ h ∈ I, ∑ k ∈ I,
        (if d ∣ h ∧ d ∣ k then (Nat.totient d : ℝ) * A h * A k else 0)
      ≤ ∑ d ∈ I, (d : ℝ)⁻¹ * Hsum N ^ 2 := Finset.sum_le_sum hd
    _ = Hsum N ^ 3 := by rw [← Finset.sum_mul, Hsum]; ring

/-- x^e ≤ y^{|e|} for 1 ≤ x ≤ y. -/
theorem rpow_le_rpow_abs {x y e : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : x ^ e ≤ y ^ |e| := by
  calc x ^ e ≤ x ^ |e| := Real.rpow_le_rpow_of_exponent_le hx (le_abs_self e)
    _ ≤ y ^ |e| := Real.rpow_le_rpow (by linarith) hxy (abs_nonneg e)

/-- **The trivial bound |S(ξ,η)| ≪ L³** (line 1805): for θ > 0 and C ≥ 0 there is K
    (depending on θ, P, C) with |S(ξ,η)| ≤ K L³ for all q ≥ 2 and |Re ξ|, |Re η| ≤ C/L. -/
theorem norm_Ssum_le_L3 {θ : ℝ} (hθ : 0 < θ) (P : Polynomial ℝ) (C : ℝ) :
    ∃ K : ℝ, ∀ q : ℕ, 2 ≤ q → ∀ ξ η : ℂ, |ξ.re| ≤ C / Lq q → |η.re| ≤ C / Lq q →
      ‖Ssum θ P q ξ η‖ ≤ K * Lq q ^ 3 := by
  refine ⟨Pabs P ^ 2 * Real.exp (4 * C * θ) * (1 / Real.log 2 + θ) ^ 3,
    fun q hq ξ η hξ hη => ?_⟩
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hy1 : 1 < ylen θ q := Real.one_lt_rpow hq1 hθ
  have hL : 0 < Lq q := Real.log_pos hq1
  have hP0 : 0 ≤ Pabs P := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set N := ⌊ylen θ q⌋₊ with hN
  have hNy : (N : ℝ) ≤ ylen θ q := Nat.floor_le (by linarith)
  -- y^{C/L} = e^{Cθ}
  have hyCL : ylen θ q ^ (C / Lq q) = Real.exp (C * θ) := by
    unfold ylen
    rw [← Real.rpow_mul (by linarith), Real.rpow_def_of_pos (by linarith)]
    congr 1
    have hlq : Real.log q ≠ 0 := hL.ne'
    unfold Lq
    field_simp
  have hterm : ∀ h ∈ Finset.Icc 1 N, ∀ k ∈ Finset.Icc 1 N,
      ‖(bcoef θ P q h : ℂ) * (bcoef θ P q k : ℂ) * ((Nat.gcd h k : ℕ) : ℂ) ^ (1 + ξ + η) /
        ((h : ℂ) ^ (1 + ξ) * (k : ℂ) ^ (1 + η))‖
        ≤ Pabs P ^ 2 * Real.exp (4 * C * θ) *
          (((Nat.gcd h k : ℕ) : ℝ) * ((h : ℝ)⁻¹ * (k : ℝ)⁻¹)) := by
    intro h hh k hk
    have hh1 : 1 ≤ h := (Finset.mem_Icc.1 hh).1
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh1
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hhy : (h : ℝ) ≤ ylen θ q := (Nat.cast_le.2 (Finset.mem_Icc.1 hh).2).trans hNy
    have hky : (k : ℝ) ≤ ylen θ q := (Nat.cast_le.2 (Finset.mem_Icc.1 hk).2).trans hNy
    have hg1 : 1 ≤ Nat.gcd h k := Nat.gcd_pos_of_pos_left _ hh1
    have hgR : (1 : ℝ) ≤ (Nat.gcd h k : ℕ) := by exact_mod_cast hg1
    have hgy : ((Nat.gcd h k : ℕ) : ℝ) ≤ ylen θ q :=
      (by exact_mod_cast Nat.gcd_le_left _ hh1 : ((Nat.gcd h k : ℕ) : ℝ) ≤ h).trans hhy
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      norm_natCast_cpow_of_pos hg1, norm_natCast_cpow_of_pos hh1, norm_natCast_cpow_of_pos hk1]
    simp only [Real.norm_eq_abs, add_re, one_re]
    set g : ℝ := ((Nat.gcd h k : ℕ) : ℝ)
    set a := ξ.re
    set b := η.re
    have hg0 : 0 < g := by linarith
    have hsplit : g ^ (1 + a + b) / ((h : ℝ) ^ (1 + a) * (k : ℝ) ^ (1 + b))
        = (g * ((h : ℝ)⁻¹ * (k : ℝ)⁻¹)) * (g ^ a * g ^ b * (h : ℝ) ^ (-a) * (k : ℝ) ^ (-b)) := by
      rw [Real.rpow_add hg0, Real.rpow_add hg0, Real.rpow_one,
        Real.rpow_add (by linarith), Real.rpow_add (by linarith), Real.rpow_one, Real.rpow_one,
        Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
      field_simp
    have hexp : g ^ a * g ^ b * (h : ℝ) ^ (-a) * (k : ℝ) ^ (-b) ≤ Real.exp (4 * C * θ) := by
      have e1 := rpow_le_rpow_abs (e := a) hgR hgy
      have e2 := rpow_le_rpow_abs (e := b) hgR hgy
      have e3 := rpow_le_rpow_abs (e := -a) hhR hhy
      have e4 := rpow_le_rpow_abs (e := -b) hkR hky
      rw [abs_neg] at e3 e4
      have ha : ylen θ q ^ |a| ≤ Real.exp (C * θ) := by
        rw [← hyCL]; exact Real.rpow_le_rpow_of_exponent_le hy1.le hξ
      have hb : ylen θ q ^ |b| ≤ Real.exp (C * θ) := by
        rw [← hyCL]; exact Real.rpow_le_rpow_of_exponent_le hy1.le hη
      have h4 : Real.exp (4 * C * θ) = Real.exp (C * θ) * Real.exp (C * θ) * Real.exp (C * θ) *
          Real.exp (C * θ) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [h4]
      calc g ^ a * g ^ b * (h : ℝ) ^ (-a) * (k : ℝ) ^ (-b)
          ≤ ylen θ q ^ |a| * ylen θ q ^ |b| * ylen θ q ^ |a| * ylen θ q ^ |b| := by
            gcongr
        _ ≤ Real.exp (C * θ) * Real.exp (C * θ) * Real.exp (C * θ) * Real.exp (C * θ) := by
            gcongr
    have hbh := abs_bcoef_le_Pabs hθ hq P hh1
    have hbk := abs_bcoef_le_Pabs hθ hq P hk1
    rw [mul_div_assoc, hsplit]
    have hgk0 : 0 ≤ g * ((h : ℝ)⁻¹ * (k : ℝ)⁻¹) := by positivity
    calc |bcoef θ P q h| * |bcoef θ P q k| *
          (g * ((h : ℝ)⁻¹ * (k : ℝ)⁻¹) * (g ^ a * g ^ b * (h : ℝ) ^ (-a) * (k : ℝ) ^ (-b)))
        ≤ Pabs P * Pabs P * (g * ((h : ℝ)⁻¹ * (k : ℝ)⁻¹) * Real.exp (4 * C * θ)) := by
          gcongr
      _ = Pabs P ^ 2 * Real.exp (4 * C * θ) * (g * ((h : ℝ)⁻¹ * (k : ℝ)⁻¹)) := by ring
  unfold Ssum
  have hK0 : 0 ≤ Pabs P ^ 2 * Real.exp (4 * C * θ) := by positivity
  have hH : Hsum N ≤ (1 / Real.log 2 + θ) * Lq q := by
    have h1 := Hsum_le N
    have hlogN : Real.log N ≤ θ * Lq q := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
      · have := Real.log_le_log (by exact_mod_cast h0) hNy
        unfold ylen at this
        rw [Real.log_rpow (by linarith)] at this
        exact this.trans (le_of_eq (by unfold Lq; ring))
    have hlog2 : Real.log 2 ≤ Lq q := Real.log_le_log (by norm_num) (by exact_mod_cast hq)
    have h1L : 1 ≤ 1 / Real.log 2 * Lq q := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (Real.log_pos (by norm_num))]; linarith
    nlinarith
  calc ‖∑ h ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
        (bcoef θ P q h : ℂ) * (bcoef θ P q k : ℂ) * ((Nat.gcd h k : ℕ) : ℂ) ^ (1 + ξ + η) /
          ((h : ℂ) ^ (1 + ξ) * (k : ℂ) ^ (1 + η))‖
      ≤ ∑ h ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, Pabs P ^ 2 * Real.exp (4 * C * θ) *
          (((Nat.gcd h k : ℕ) : ℝ) * ((h : ℝ)⁻¹ * (k : ℝ)⁻¹)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k hk => hterm h hh k hk))
    _ = Pabs P ^ 2 * Real.exp (4 * C * θ) * ∑ h ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N,
          (((Nat.gcd h k : ℕ) : ℝ) * ((h : ℝ)⁻¹ * (k : ℝ)⁻¹)) := by
        rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
    _ ≤ Pabs P ^ 2 * Real.exp (4 * C * θ) * Hsum N ^ 3 := by gcongr; exact sum_gcd_div_le N
    _ ≤ Pabs P ^ 2 * Real.exp (4 * C * θ) * ((1 / Real.log 2 + θ) * Lq q) ^ 3 := by
        gcongr; exact Hsum_nonneg N
    _ = Pabs P ^ 2 * Real.exp (4 * C * θ) * (1 / Real.log 2 + θ) ^ 3 * Lq q ^ 3 := by ring

end ZetaGap.Paper1
