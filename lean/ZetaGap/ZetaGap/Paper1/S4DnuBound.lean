/-
  ZetaGap/Paper1/S4DnuBound.lean -- the bound of Lemma lem:Dnu of paper 1 (Section 4.5,
  lines 1118-1123 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`, proof lines 1126-1132;
  milestone M6d):

    for 1/2+2ε ≤ σ ≤ 3/2 with |t| ≥ 2 or |s − 1| ≥ 1/4,
    |D_ν(s;l,k')| ≤ C(ε,P) τ₄(l) κ(lk')³ (log 3lk')³ (|t|+3)^{5ε}.

  Proof (the paper's): the bounds |ζ|, |ζ'| ≤ C(|t|+3)^ε and |ζ'/ζ| ≤ C(|t|+3)^{2ε} of Lemma
  lem:zetaRH (`ZetaRHBounds`; for |t| ≥ 2 the Titchmarsh fields, for |t| < 2 the compact
  field, which needs |s − 1| ≥ 1/4 and σ ≤ 2), the bounds on Φ_h (M6c's `norm_PhiE_le`,
  `norm_deriv_PhiE_le` at the character modulo 1), and Theorem thm:mollsum for B at the
  character modulo 1 (`mollsum` with K = 1 and the continuation (s−1)/((s−1)ζ(s)) of 1/ζ,
  bounded on σ ≥ 1/2+ε by the fields `zeta_pm` and `inv_bounded_low`). F₁ ≪ X^{2ε} log 3lk',
  F₂ ≪ κ(lk') log(3lk') X^ε, B ≪ κ(lk') X^ε with X = |t|+3, and at most τ₄(l) terms.

  The bound is proved for every l, k' ≥ 1 (the lemma's squarefreeness and coprimality are
  needed only for the identification with D_ν, `Dser_a1_eq`, `Dser_a2_eq`), and needs
  y = q^θ ≥ 2 (Theorem thm:mollsum is stated for y ≥ 2, line 964), as in M6c's `propAnu`.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4Dnu

open DirichletCharacter Complex Filter Topology

namespace ZetaGap.Paper1

/-! ## ζ on the region of the lemma -/

/-- Lemma lem:zetaRH on the region of Lemma lem:Dnu: s ≠ 1, ζ(s) ≠ 0, |ζ|, |ζ'| ≤ C X^ε and
    |ζ'/ζ| ≤ C X^{2ε}, X = |t|+3. -/
theorem zeta_region_bounds (hZ : ZetaRHBounds) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 16) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 2 + 2 * ε ≤ s.re → s.re ≤ 3 / 2 →
      (2 ≤ |s.im| ∨ 1 / 4 ≤ ‖s - 1‖) →
      s ≠ 1 ∧ riemannZeta s ≠ 0 ∧ ‖riemannZeta s‖ ≤ C * (|s.im| + 3) ^ ε ∧
      ‖deriv riemannZeta s‖ ≤ C * (|s.im| + 3) ^ ε ∧
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ C * (|s.im| + 3) ^ (2 * ε) := by
  obtain ⟨C1, hC1⟩ := hZ.deriv_bounds ε hε hε1
  obtain ⟨C2, hC2⟩ := hZ.logDeriv_bound ε hε hε1
  obtain ⟨C3, hC3⟩ := hZ.compact_bounds ε hε hε1
  refine ⟨max (max C1 C2) (max C3 0), le_max_of_le_right (le_max_right _ _), ?_⟩
  intro s hs hs2 hreg
  set C := max (max C1 C2) (max C3 0)
  have hX1 : 1 ≤ (|s.im| + 3) ^ ε := Real.one_le_rpow (by linarith [abs_nonneg s.im]) hε.le
  have hX2 : 1 ≤ (|s.im| + 3) ^ (2 * ε) :=
    Real.one_le_rpow (by linarith [abs_nonneg s.im]) (by linarith)
  have hX0 : 0 ≤ (|s.im| + 3) ^ ε := by positivity
  have hX0' : 0 ≤ (|s.im| + 3) ^ (2 * ε) := by positivity
  have h1C : C1 ≤ C := le_max_of_le_left (le_max_left _ _)
  have h2C : C2 ≤ C := le_max_of_le_left (le_max_right _ _)
  have h3C : C3 ≤ C := le_max_of_le_right (le_max_left _ _)
  have h0C : 0 ≤ C := le_max_of_le_right (le_max_right _ _)
  rcases le_or_gt 2 |s.im| with ht | ht
  · have hs1 : s ≠ 1 := by
      rintro rfl; simp at ht; linarith
    obtain ⟨hz0, hz1⟩ := hC1 s hs ht 0 (by norm_num)
    obtain ⟨hd0, hd1⟩ := hC1 s hs ht 1 (by norm_num)
    obtain ⟨hnz, hl⟩ := hC2 s hs ht
    rw [iteratedDeriv_zero] at hz0
    rw [iteratedDeriv_one] at hd0
    exact ⟨hs1, hnz, hz0.trans (by gcongr), hd0.trans (by gcongr), hl.trans (by gcongr)⟩
  · have hreg' : 1 / 4 ≤ ‖s - 1‖ := hreg.resolve_left (by linarith)
    have hs1 : s ≠ 1 := by
      rintro rfl; simp at hreg'; linarith
    obtain ⟨hnz, hj, hl⟩ := hC3 s hs (by linarith) ht.le hreg'
    obtain ⟨hz0, -⟩ := hj 0 (by norm_num)
    obtain ⟨hd0, -⟩ := hj 1 (by norm_num)
    rw [iteratedDeriv_zero] at hz0
    rw [iteratedDeriv_one] at hd0
    refine ⟨hs1, hnz, ?_, ?_, ?_⟩
    · calc _ ≤ C3 := hz0
        _ ≤ C * 1 := by rw [mul_one]; exact h3C
        _ ≤ _ := by gcongr
    · calc _ ≤ C3 := hd0
        _ ≤ C * 1 := by rw [mul_one]; exact h3C
        _ ≤ _ := by gcongr
    · calc _ ≤ C3 := hl
        _ ≤ C * 1 := by rw [mul_one]; exact h3C
        _ ≤ _ := by gcongr

/-! ## B(s;h;e) by Theorem thm:mollsum at the character modulo 1 -/

theorem BZ_eq_Bsum (P : Polynomial ℝ) (y : ℝ) (h e : ℕ) (s : ℂ) :
    BZ P y h e s = Bsum P y (1 : DirichletCharacter ℂ 1) h e s := by
  unfold BZ Bsum
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [char_modOne_apply_nat, mul_one]

/-- The continuation of 1/ζ to Re s > 1/2 under RH: (s − 1)/((s − 1)ζ(s)), 0 at s = 1. -/
noncomputable def zetaInvReg (s : ℂ) : ℂ := (s - 1) / zetaReg s

theorem zetaInv_of_ne {s : ℂ} (hs : s ≠ 1) : zetaInvReg s = (riemannZeta s)⁻¹ := by
  unfold zetaInvReg
  rw [zetaReg_of_ne hs]
  by_cases hζ : riemannZeta s = 0
  · simp [hζ]
  · field_simp [sub_ne_zero.mpr hs]

/-- **Theorem thm:mollsum for the trivial character** (line 1130-1131: "which applies to the
    trivial character by Lemma lem:zetaRH"): |B(s;h;e)| ≤ C(ε,P) κ(he) (|t|+3)^ε for
    σ ≥ 1/2+2ε, h, e ≥ 1, y ≥ 2. -/
theorem BZ_bound (hZ : ZetaRHBounds) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 16)
    {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h e : ℕ, 1 ≤ h → 1 ≤ e → ∀ y : ℝ, 2 ≤ y → ∀ s : ℂ,
      1 / 2 + 2 * ε ≤ s.re → ‖BZ P y h e s‖ ≤ C * kappaH (h * e) * (|s.im| + 3) ^ ε := by
  obtain ⟨M, hM0, hM⟩ := mollsum hε hε1 hP0
  obtain ⟨C4, hC4⟩ := hZ.zeta_pm ε hε hε1
  obtain ⟨C5, hC5⟩ := hZ.inv_bounded_low ε hε hε1
  set CH := max (max C4 C5) 0
  have hCH0 : 0 ≤ CH := le_max_right _ _
  refine ⟨M * CH, mul_nonneg hM0 hCH0, ?_⟩
  intro h e hh he y hy s hs
  have hHd : DifferentiableOn ℂ zetaInvReg {u | 1 / 2 < u.re} := fun u hu =>
    ((differentiableAt_id.sub_const 1).div (differentiable_zetaReg u)
      (zetaReg_ne_zero hZ hu)).differentiableWithinAt
  have hHe : ∀ u : ℂ, 1 < u.re →
      zetaInvReg u = (LFunction (1 : DirichletCharacter ℂ 1) u)⁻¹ := by
    intro u hu
    have hu1 : u ≠ 1 := by rintro rfl; simp at hu
    rw [zetaInv_of_ne hu1, LFunction_modOne_eq]
  have hHb : ∀ u : ℂ, 1 / 2 + ε ≤ u.re →
      ‖zetaInvReg u‖ ≤ CH * (((1 : ℕ) : ℝ) * (|u.im| + 3)) ^ ε := by
    intro u hu
    rw [Nat.cast_one, one_mul]
    have hX1 : 1 ≤ (|u.im| + 3) ^ ε := Real.one_le_rpow (by linarith [abs_nonneg u.im]) hε.le
    by_cases hu1 : u = 1
    · rw [hu1]; unfold zetaInvReg; simp only [sub_self, zero_div, norm_zero]; positivity
    rw [zetaInv_of_ne hu1]
    rcases le_or_gt 2 |u.im| with ht | ht
    · exact (hC4 u hu ht).2.2.trans (by gcongr; exact le_max_of_le_left (le_max_left _ _))
    · calc _ ≤ C5 := (hC5 u hu ht.le hu1).2
        _ ≤ CH * 1 := by rw [mul_one]; exact le_max_of_le_left (le_max_right _ _)
        _ ≤ _ := by gcongr
  have := hM 1 (1 : DirichletCharacter ℂ 1) CH zetaInvReg hHd hHe hHb h e hh he y hy s hs
  rw [Nat.cast_one, one_mul] at this
  rw [BZ_eq_Bsum]
  calc _ ≤ _ := this
    _ = _ := by ring

/-! ## The factors -/

/-- ‖p^s − 1‖ ≥ 1/4 and ‖1 − p^{−s}‖ ≥ 1/4 for p prime, Re s ≥ 1/2. -/
theorem norm_one_sub_cpow_ge {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    1 / 4 ≤ ‖1 - (p : ℂ) ^ (-s)‖ := by
  have hz := norm_PhiE_term_le_half (1 : DirichletCharacter ℂ 1) hp hs
  simp only [char_modOne_apply_nat, one_mul] at hz
  have hq := prime_rpow_neg_half_le hp
  have := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-s))
  rw [norm_one] at this; linarith

theorem norm_log_div_cpow_sub_one_le {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖(Real.log p : ℂ) / ((p : ℂ) ^ s - 1)‖ ≤ 4 * Real.log p := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hps : (p : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hp0 h.1
  have heq : (Real.log p : ℂ) / ((p : ℂ) ^ s - 1) =
      (Real.log p : ℂ) * (p : ℂ) ^ (-s) / (1 - (p : ℂ) ^ (-s)) := by
    have h1 := natCast_cpow_sub_one_ne_zero hp.two_le (s := s) (by linarith)
    have h2 := one_sub_natCast_cpow_ne_zero hp.two_le (s := s) (by linarith)
    rw [Complex.cpow_neg] at h2 ⊢
    field_simp
  have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hw := norm_one_sub_cpow_ge hp hs
  have hz := norm_PhiE_term_le_half (1 : DirichletCharacter ℂ 1) hp hs
  simp only [char_modOne_apply_nat, one_mul] at hz
  have hq := prime_rpow_neg_half_le hp
  rw [heq, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog0,
    div_le_iff₀ (by linarith)]
  calc Real.log p * ‖(p : ℂ) ^ (-s)‖ ≤ Real.log p * 1 := by gcongr; linarith
    _ = 4 * Real.log p * (1 / 4) := by ring
    _ ≤ _ := by gcongr

/-- The bound on F₁(s;l₁;k') (from |ζ'/ζ| ≤ C X^{2ε}): (C + 4) X^{2ε} log 3N for k', l₁ ∣ N. -/
theorem norm_F1z_le {C ε X : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hX : 1 ≤ X) {N k' l1 : ℕ}
    (hN : 1 ≤ N) (hk : k' ∣ N) (hl1 : l1 ∣ N) {s : ℂ} (hs : 1 / 2 ≤ s.re)
    (hLL : ‖deriv riemannZeta s / riemannZeta s‖ ≤ C * X ^ (2 * ε)) :
    ‖F1z k' l1 s‖ ≤ (C + 4) * X ^ (2 * ε) * Real.log (3 * N) := by
  have hlog := one_le_log_three_mul hN
  have hXe : 1 ≤ X ^ (2 * ε) := Real.one_le_rpow hX (by positivity)
  have hRHS : 0 ≤ (C + 4) * X ^ (2 * ε) * Real.log (3 * N) := by positivity
  have hk1 : 1 ≤ k' := Nat.pos_of_dvd_of_pos hk hN
  unfold F1z
  split_ifs with h1 hp
  · have hsum : ‖∑ p ∈ k'.primeFactors, (Real.log p : ℂ) / ((p : ℂ) ^ s - 1)‖ ≤
        4 * Real.log (3 * N) := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ p ∈ k'.primeFactors, 4 * Real.log p :=
            Finset.sum_le_sum fun p hp =>
              norm_log_div_cpow_sub_one_le (Nat.prime_of_mem_primeFactors hp) hs
        _ = 4 * ∑ p ∈ k'.primeFactors, Real.log p := by rw [Finset.mul_sum]
        _ ≤ 4 * Real.log k' := by gcongr; exact sum_log_primeFactors_le hk1
        _ ≤ _ := mul_le_mul_of_nonneg_left (log_le_log_three_mul_of_dvd hN hk) (by norm_num)
    calc _ ≤ ‖-(deriv riemannZeta s / riemannZeta s)‖ +
          ‖∑ p ∈ k'.primeFactors, (Real.log p : ℂ) / ((p : ℂ) ^ s - 1)‖ := norm_sub_le _ _
      _ ≤ C * X ^ (2 * ε) * 1 + 4 * 1 * Real.log (3 * N) := by
          rw [norm_neg, mul_one, mul_one]; exact add_le_add hLL hsum
      _ ≤ C * X ^ (2 * ε) * Real.log (3 * N) + 4 * X ^ (2 * ε) * Real.log (3 * N) := by
          gcongr
      _ = _ := by ring
  · have hlogp : Real.log l1 ≤ Real.log (3 * N) := log_le_log_three_mul_of_dvd hN hl1
    have hlogp0 : 0 ≤ Real.log l1 := Real.log_nonneg (by exact_mod_cast hp.1.one_lt.le)
    have hw := norm_one_sub_cpow_ge hp.1 hs
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogp0,
      div_le_iff₀ (by linarith)]
    calc Real.log l1 ≤ Real.log (3 * N) := hlogp
      _ = 4 * 1 * Real.log (3 * N) * (1 / 4) := by ring
      _ ≤ (C + 4) * X ^ (2 * ε) * Real.log (3 * N) * (1 / 4) := by gcongr; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hw hRHS
  · rw [norm_zero]; exact hRHS

/-- The bound on F₂(s;h;l₂) (from |ζ|, |ζ'| ≤ C X^ε): 3C κ(N) log(3N) X^ε for h, l₂ ∣ N. -/
theorem norm_F2z_le {C ε X : ℝ} (hC : 0 ≤ C) {N h l2 : ℕ} (hN : 1 ≤ N) (hh : h ∣ N)
    (hl2 : l2 ∣ N) {s : ℂ} (hs : 1 / 2 ≤ s.re) (hs1 : s ≠ 1) (hX : 0 ≤ X ^ ε)
    (hz : ‖riemannZeta s‖ ≤ C * X ^ ε) (hz' : ‖deriv riemannZeta s‖ ≤ C * X ^ ε) :
    ‖F2z h l2 s‖ ≤ 3 * C * kappaH N * Real.log (3 * N) * X ^ ε := by
  have hN0 : N ≠ 0 := by omega
  have hh1 : 1 ≤ h := Nat.pos_of_dvd_of_pos hh hN
  have hl21 : 1 ≤ l2 := Nat.pos_of_dvd_of_pos hl2 hN
  have hlog := one_le_log_three_mul hN
  have hκ : kappaH h ≤ kappaH N := kappaH_le_of_dvd hN0 hh
  have hκ1 := one_le_kappaH N
  have hΦ : ‖PhiZ h s‖ ≤ kappaH N := by
    rw [PhiZ_eq_PhiE]; exact (norm_PhiE_le _ h hs).trans hκ
  have hΦ' : ‖deriv (PhiZ h) s‖ ≤ kappaH N * Real.log (3 * N) := by
    rw [PhiZ_eq_PhiE]
    exact (norm_deriv_PhiE_le _ hh1 hs).trans (mul_le_mul hκ (log_le_log_three_mul_of_dvd hN hh)
      (Real.log_nonneg (by exact_mod_cast hh1)) (kappaH_pos N).le)
  have hlog2 : Real.log l2 ≤ Real.log (3 * N) := log_le_log_three_mul_of_dvd hN hl2
  have hlog20 : 0 ≤ Real.log l2 := Real.log_nonneg (by exact_mod_cast hl21)
  have hder : deriv (fun u => riemannZeta u * PhiZ h u) s =
      deriv riemannZeta s * PhiZ h s + riemannZeta s * deriv (PhiZ h) s :=
    deriv_mul (differentiableAt_riemannZeta hs1) (differentiable_PhiZ h s)
  unfold F2z
  rw [hder]
  set L := Real.log (3 * N)
  set κ := kappaH N
  have hn1 : ‖(Real.log l2 : ℂ) * (riemannZeta s * PhiZ h s)‖ ≤ L * (C * X ^ ε) * κ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog20,
      ← mul_assoc]
    gcongr
  have hn2 : ‖deriv riemannZeta s * PhiZ h s‖ ≤ (C * X ^ ε) * κ := by
    rw [norm_mul]; gcongr
  have hn3 : ‖riemannZeta s * deriv (PhiZ h) s‖ ≤ (C * X ^ ε) * (κ * L) := by
    rw [norm_mul]; gcongr
  have hCX : 0 ≤ C * X ^ ε := mul_nonneg hC hX
  calc _ ≤ ‖(Real.log l2 : ℂ) * (riemannZeta s * PhiZ h s)‖ +
        (‖deriv riemannZeta s * PhiZ h s‖ + ‖riemannZeta s * deriv (PhiZ h) s‖) :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ L * (C * X ^ ε) * κ + ((C * X ^ ε) * κ + (C * X ^ ε) * (κ * L)) := by gcongr
    _ ≤ L * (C * X ^ ε) * κ + ((C * X ^ ε) * κ * L + (C * X ^ ε) * (κ * L)) := by
        have : 0 ≤ (C * X ^ ε) * κ := by positivity
        nlinarith
    _ = 3 * C * κ * L * X ^ ε := by ring

/-! ## The sums -/

theorem norm_D1c_le {l k' : ℕ} {s : ℂ} {b1 b2 : ℝ} (hb1 : 0 ≤ b1)
    (hF1 : ∀ d1 : ℕ, d1 ∣ l → ‖F1z k' d1 s‖ ≤ b1)
    (hF2 : ∀ d1 d2 : ℕ, d1 ∣ l → d2 ∣ l → ‖F2z (d1 * k') d2 s‖ ≤ b2) :
    ‖D1c l k' s‖ ≤ (tauJ 4 l : ℝ) * (b1 * b2) := by
  unfold D1c
  refine (norm_sum_le _ _).trans ?_
  have hb2 : 0 ≤ b2 := (norm_nonneg _).trans (hF2 1 1 (one_dvd l) (one_dvd l))
  calc _ ≤ ∑ _x ∈ l.divisorsAntidiagonal, b1 * b2 := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hx' := Nat.mem_divisorsAntidiagonal.mp hx
        have h1 : x.1 ∣ l := Dvd.intro _ hx'.1
        have h2 : x.2 ∣ l := Dvd.intro_left _ hx'.1
        rw [norm_mul]
        exact mul_le_mul (hF1 _ h1) (hF2 _ _ h1 h2) (norm_nonneg _) hb1
    _ = ((l.divisorsAntidiagonal.card : ℕ) : ℝ) * (b1 * b2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_two_fold_le l) (by positivity)

theorem norm_D2c_le (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) {l k' : ℕ} {s : ℂ} {b1 b2 b3 : ℝ}
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2)
    (hF1 : ∀ d1 : ℕ, d1 ∣ l → ‖F1z k' d1 s‖ ≤ b1)
    (hF2 : ∀ g d2 : ℕ, g ∣ l → d2 ∣ l → ‖F2z (g * k') d2 s‖ ≤ b2)
    (hB : ∀ a b : ℕ, a * b = l → ‖BZ P (ylen θ q) (a * k') b s‖ ≤ b3) :
    ‖D2c θ P q l k' s‖ ≤ (tauJ 4 l : ℝ) * (b1 * b2 * b2 * b3) := by
  unfold D2c
  rw [norm_neg, ← card_four_fold, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x' hx' => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x'' hx'' => ?_)
  have e1 := (Nat.mem_divisorsAntidiagonal.mp hx).1
  have e2 := (Nat.mem_divisorsAntidiagonal.mp hx').1
  have e3 := (Nat.mem_divisorsAntidiagonal.mp hx'').1
  have hd4 : x.1 * x'.1 * x''.1 * x''.2 = l := by rw [← e1, ← e2, ← e3]; ring
  have h1 : x.1 ∣ l := Dvd.intro _ e1
  have h2 : x'.1 ∣ l := (Dvd.intro _ e2).trans (Dvd.intro_left _ e1)
  have h12 : x.1 * x'.1 ∣ l := ⟨x''.1 * x''.2, by rw [← hd4]; ring⟩
  have h3 : x''.1 ∣ l := ⟨x.1 * x'.1 * x''.2, by rw [← hd4]; ring⟩
  rw [one_mul, norm_mul, norm_mul, norm_mul]
  have b1' := hF1 _ h1
  have b2' := hF2 _ _ h1 h2
  have b3' := hF2 _ _ h12 h3
  have b4' := hB _ _ hd4
  gcongr

/-! ## The bound -/

/-- **Lemma lem:Dnu, the bound** (lines 1118-1123): under `ZetaRHBounds`, for 0 < ε ≤ 1/16
    and P(0) = 0 there is C = C(ε,P) such that for all θ, q with y = q^θ ≥ 2, all l, k' ≥ 1
    and all s with 1/2+2ε ≤ σ ≤ 3/2 and (|t| ≥ 2 or |s − 1| ≥ 1/4),
      |D_ν(s;l,k')| ≤ C τ₄(l) κ(lk')³ (log 3lk')³ (|t|+3)^{5ε}   (ν = 1, 2),
    D_ν being the closed forms `D1c`, `D2c` (= the series on Re s > 1 for squarefree l prime
    to k', `Dser_a1_eq`, `Dser_a2_eq`). The hypothesis y ≥ 2 (needed by thm:mollsum for ν = 2)
    is required for the ν = 1 clause too. -/
theorem lemDnu_bound (hZ : ZetaRHBounds) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 16)
    {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (θ : ℝ) (q : ℕ), 2 ≤ ylen θ q → ∀ l k' : ℕ, 1 ≤ l → 1 ≤ k' →
      ∀ s : ℂ, 1 / 2 + 2 * ε ≤ s.re → s.re ≤ 3 / 2 → (2 ≤ |s.im| ∨ 1 / 4 ≤ ‖s - 1‖) →
        ‖D1c l k' s‖ ≤ C * ((tauJ 4 l : ℝ) * kappaH (l * k') ^ 3 *
          Real.log (3 * ((l * k' : ℕ) : ℝ)) ^ 3) * (|s.im| + 3) ^ (5 * ε) ∧
        ‖D2c θ P q l k' s‖ ≤ C * ((tauJ 4 l : ℝ) * kappaH (l * k') ^ 3 *
          Real.log (3 * ((l * k' : ℕ) : ℝ)) ^ 3) * (|s.im| + 3) ^ (5 * ε) := by
  obtain ⟨C, hC0, hC⟩ := zeta_region_bounds hZ hε hε1
  obtain ⟨M, hM0, hM⟩ := BZ_bound hZ hε hε1 hP0
  set c1 := C + 4
  set c2 := 3 * C
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  refine ⟨c1 * c2 + c1 * c2 ^ 2 * M, by positivity, ?_⟩
  intro θ q hy l k' hl hk s hs hs2 hreg
  obtain ⟨hs1, -, hz, hz', hLL⟩ := hC s hs hs2 hreg
  set N := l * k' with hNdef
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hsh : 1 / 2 ≤ s.re := by linarith
  set X := |s.im| + 3 with hXdef
  have hX : 1 ≤ X := by rw [hXdef]; linarith [abs_nonneg s.im]
  have hX1 : 0 ≤ X ^ ε := by positivity
  have hX2 : 0 ≤ X ^ (2 * ε) := by positivity
  set L := Real.log (3 * (N : ℝ)) with hLdef
  set κ := kappaH N with hκdef
  have hL1 : 1 ≤ L := one_le_log_three_mul hN
  have hκ1 : 1 ≤ κ := one_le_kappaH N
  have hlN : l ∣ N := Dvd.intro _ rfl
  have hkN : k' ∣ N := Dvd.intro_left _ rfl
  have hF1 : ∀ d1 : ℕ, d1 ∣ l → ‖F1z k' d1 s‖ ≤ c1 * X ^ (2 * ε) * L := fun d1 h =>
    norm_F1z_le hC0 hε hX hN hkN (h.trans hlN) hsh hLL
  have hF2 : ∀ g d2 : ℕ, g ∣ l → d2 ∣ l → ‖F2z (g * k') d2 s‖ ≤ c2 * κ * L * X ^ ε :=
    fun g d2 hg hd2 => norm_F2z_le hC0 hN (Nat.mul_dvd_mul_right hg k') (hd2.trans hlN) hsh hs1
      hX1 hz hz'
  have hB : ∀ a b : ℕ, a * b = l → ‖BZ P (ylen θ q) (a * k') b s‖ ≤ M * κ * X ^ ε := by
    intro a b hab
    have ha : 1 ≤ a := Nat.pos_of_ne_zero (left_ne_zero_of_mul (by omega : a * b ≠ 0))
    have hb : 1 ≤ b := Nat.pos_of_ne_zero (right_ne_zero_of_mul (by omega : a * b ≠ 0))
    have := hM (a * k') b (Nat.mul_pos ha (by omega)) hb (ylen θ q) hy s hs
    have hab' : a * k' * b = N := by rw [hNdef, ← hab]; ring
    rwa [hab'] at this
  have hX5 : X ^ (2 * ε) * X ^ ε * X ^ ε * X ^ ε = X ^ (5 * ε) := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith),
      ← Real.rpow_add (by linarith)]
    congr 1; ring
  have hX3 : X ^ (2 * ε) * X ^ ε ≤ X ^ (5 * ε) := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hτ0 : (0 : ℝ) ≤ tauJ 4 l := Nat.cast_nonneg _
  set R := (tauJ 4 l : ℝ) * κ ^ 3 * L ^ 3 * X ^ (5 * ε) with hRdef
  have hR0 : 0 ≤ R := by positivity
  have hfin : ∀ c : ℝ, (c1 * c2 + c1 * c2 ^ 2 * M) * ((tauJ 4 l : ℝ) * κ ^ 3 * L ^ 3) *
      X ^ (5 * ε) = (c1 * c2 + c1 * c2 ^ 2 * M) * R := fun _ => by rw [hRdef]; ring
  rw [hfin 0]
  constructor
  · have h := norm_D1c_le (by positivity) hF1 hF2
    have h' : (tauJ 4 l : ℝ) * (c1 * X ^ (2 * ε) * L * (c2 * κ * L * X ^ ε)) ≤ c1 * c2 * R :=
      by
      rw [hRdef]
      have := A1_arith hτ0 hκ1 hL1 hX1 hX2 hX3 hc1 hc2
      calc _ = (tauJ 4 l : ℝ) * (c1 * X ^ (2 * ε) * L * (c2 * κ * L * X ^ ε)) := rfl
        _ ≤ _ := this
        _ = _ := by ring
    calc _ ≤ _ := h
      _ ≤ _ := h'
      _ ≤ _ := by
          have : 0 ≤ c1 * c2 ^ 2 * M * R := by positivity
          nlinarith
  · have h := norm_D2c_le θ P q (by positivity) (by positivity) hF1 hF2 hB
    have hL23 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
    have he : (tauJ 4 l : ℝ) * (c1 * X ^ (2 * ε) * L * (c2 * κ * L * X ^ ε) *
        (c2 * κ * L * X ^ ε) * (M * κ * X ^ ε)) =
        c1 * c2 ^ 2 * M * ((tauJ 4 l : ℝ) * κ ^ 3 * L ^ 3 * X ^ (5 * ε)) := by
      rw [← hX5]; ring
    calc _ ≤ _ := h
      _ = _ := he
      _ = c1 * c2 ^ 2 * M * R := by rw [hRdef]
      _ ≤ _ := by
          have : 0 ≤ c1 * c2 * R := by positivity
          nlinarith

end ZetaGap.Paper1
