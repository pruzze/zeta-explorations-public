/-
  ZetaGap/Paper1/S5TwistOff.lean -- the off-diagonal part of the proof of Theorem
  thm:twisted of paper 1 (lines 1670-1685 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`;
  milestone M5d):

      The pairs with mh ≡ nk, mh ≠ nk, and those with mh ≡ −nk (mod q) have coefficients
      ±(q−1)/2. With a = mh, b = nk, the summand is ≪_P (ab)^{−1/2+C₀/L} times
      |𝒱_κ(mn/q)| ≪ (1+ab/W)^{−B}, W := y²q(1+|t|), and each a has at most τ(a)
      factorisations mh. Since C₀/L = c/log 2W with c ≤ 4C₀ for |t| ≤ q, Lemma lem:G
      bounds these terms by ≪ qW^{1/2+ε}q^{−1} ≪ yq^{1/2+ε}(1+|t|)^{1/2+ε}, for both
      classes and both parities. The term −1_{κ=0} of Lemma lem:orth contributes
      ≪ y(q(1+|t|))^{1/2+ε}.

  Result (`offSum_bound`): for q prime with L ≥ 8C₀, κ ≤ 1, |t| ≤ q and ‖α‖, ‖β‖ ≤ C₀/L,
      |offSum| ≤ K y q^{1/2+ε}(1+|t|)^{1/2+ε},
  K depending on θ, P, C₀, ε. Here `offSum` (S5TwistDefs.lean) is the first sum of Φ_κ
  after Lemma lem:orth with the diagonal a = b, q ∤ a removed (its factor (q−1)/2 is
  treated in the diagonal part).

  Proof. (1) For q an odd prime, |offCoef(a,b)| ≤ (q−1)·1_{GCond q a b} + 1
  (`norm_offCoef_le_two`). (2) With δ = C₀/L, each term is at most
  Pabs(P)² C_V (ab)^{−1/2+δ}(1+ab/W)^{−3}, a = mh, b = nk (`norm_twTerm_le_two`).
  (3) Σ_{h,k ≤ Y} Σ_{m,n} F(mh, nk) ≤ Σ_{a,b} τ(a)τ(b)F(a,b) for F ≥ 0 (`rearrange_two`).
  (4) The resulting sum is (q−1) times the sum of Lemma lem:G at q plus the same sum at
  modulus 1 (where every pair qualifies), both with B = 3 and c = δ log 2W, so
  c/log 2W = δ and c ≤ 4C₀ (`lemG_second`, with ε/2). (5) W^{1/2+ε/2} ≤
  y q^{1/2+ε}(1+|t|)^{1/2+ε} since y^ε = q^{θε} ≤ q^{ε/2}.
-/
import ZetaGap.Paper1.S5TwistDefs

open Complex Finset

namespace ZetaGap.Paper1

/-! ## The coefficient bound -/

/-- Every pair satisfies the condition of Lemma lem:G at modulus 1. -/
theorem GCond_one_two (a b : ℕ) : GCond 1 a b := Or.inr (one_dvd _)

/-- For q an odd prime: |offCoef(a,b)| ≤ (q−1)·1_{GCond q a b} + 1. -/
theorem norm_offCoef_le_two {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (κ a b : ℕ) :
    ‖offCoef q κ a b‖ ≤ ((q : ℝ) - 1) * (if GCond q a b then 1 else 0) + 1 := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
  have hQ : ‖((q : ℂ) - 1) / 2‖ = ((q : ℝ) - 1) / 2 := by
    have : ((q : ℂ) - 1) / 2 = ((((q : ℝ) - 1) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hI : ∀ (R : Prop) [Decidable R], ‖(if R then (1 : ℂ) else 0)‖ ≤ 1 := by
    intro R _; split_ifs <;> simp
  have hG0 : 0 ≤ ((q : ℝ) - 1) * (if GCond q a b then 1 else 0) := by
    have : (0 : ℝ) ≤ if GCond q a b then 1 else 0 := by split_ifs <;> norm_num
    exact mul_nonneg (by linarith) this
  have hndvd : ∀ x : ℕ, Nat.Coprime x q ↔ ¬ q ∣ x := fun x => by
    rw [Nat.coprime_comm]; exact hq.coprime_iff_not_dvd
  unfold offCoef orthCoef
  by_cases hc : Nat.Coprime (a * b) q
  · rw [ite_eq_left hc]
    by_cases hab : a = b
    · subst hab
      have hqa : ¬ q ∣ a := (hndvd a).1 (Nat.coprime_mul_iff_left.1 hc).1
      have h2a : ¬ q ∣ a + a := by
        rw [← two_mul]
        intro h
        rcases (Nat.Prime.dvd_mul hq).1 h with h | h
        · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h)
        · exact hqa h
      have e1 : (if a ≡ a [MOD q] then (1 : ℂ) else 0) = 1 := ite_eq_left (Nat.ModEq.refl a)
      have e2 : (if q ∣ a + a then (1 : ℂ) else 0) = 0 := ite_eq_right h2a
      have e3 : (if a = a ∧ ¬ q ∣ a then (1 : ℂ) else 0) = 1 := ite_eq_left ⟨rfl, hqa⟩
      rw [e1, e2, e3]
      have : ((q : ℂ) - 1) / 2 * (1 + (-1) ^ κ * 0) - (if κ = 0 then 1 else 0) -
          ((q : ℂ) - 1) / 2 * 1 = -(if κ = 0 then (1 : ℂ) else 0) := by ring
      rw [this, norm_neg]
      linarith [hI (κ = 0)]
    · have e3 : (if a = b ∧ ¬ q ∣ a then (1 : ℂ) else 0) = 0 := ite_eq_right (fun h => hab h.1)
      rw [e3, mul_zero, sub_zero]
      by_cases hG : GCond q a b
      · rw [ite_eq_left hG, mul_one]
        have hsum : ‖(if a ≡ b [MOD q] then (1 : ℂ) else 0) +
            (-1) ^ κ * (if q ∣ a + b then 1 else 0)‖ ≤ 2 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          linarith [hI (a ≡ b [MOD q]), hI (q ∣ a + b)]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, hQ]
        have := mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ ((q : ℝ) - 1) / 2)
        linarith [hI (κ = 0)]
      · rw [ite_eq_right hG, mul_zero, zero_add]
        have h1 : ¬ a ≡ b [MOD q] := fun h => hG (Or.inl ⟨h, hab⟩)
        have h2 : ¬ q ∣ a + b := fun h => hG (Or.inr h)
        have e1 : (if a ≡ b [MOD q] then (1 : ℂ) else 0) = 0 := ite_eq_right h1
        have e2 : (if q ∣ a + b then (1 : ℂ) else 0) = 0 := ite_eq_right h2
        rw [e1, e2]
        have : ((q : ℂ) - 1) / 2 * (0 + (-1) ^ κ * 0) - (if κ = 0 then 1 else 0) =
            -(if κ = 0 then (1 : ℂ) else 0) := by ring
        rw [this, norm_neg]
        exact hI (κ = 0)
  · rw [ite_eq_right hc]
    have : ¬ (a = b ∧ ¬ q ∣ a) := by
      rintro ⟨rfl, hqa⟩
      exact hc (Nat.Coprime.mul_left ((hndvd a).2 hqa) ((hndvd a).2 hqa))
    have e3 : (if a = b ∧ ¬ q ∣ a then (1 : ℂ) else 0) = 0 := ite_eq_right this
    rw [e3, mul_zero, sub_zero, norm_zero]
    linarith

/-! ## The term bound -/

/-- With δ ≥ ‖α‖, ‖β‖, δ ≤ 1/8, h, k ≤ y and m, n ≥ 1, a = mh, b = nk:
    |twTerm| ≤ Pabs(P)² C_V (ab)^{−1/2+δ}(1+ab/W)^{−3}, W = y²q(1+|t|). -/
theorem norm_twTerm_le_two {θ : ℝ} (hθ : 0 < θ) (P : Polynomial ℝ) {q : ℕ} (hq : 2 ≤ q)
    {κ : ℕ} (hκ : κ ≤ 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8) {α β : ℂ} (hα : ‖α‖ ≤ δ)
    (hβ : ‖β‖ ≤ δ) (t : ℝ) {CV : ℝ} (hCV0 : 0 ≤ CV)
    (hCV : ∀ κ : ℕ, κ ≤ 1 → ∀ α β : ℂ, ‖α‖ ≤ 1 / 8 → ‖β‖ ≤ 1 / 8 → ∀ t x : ℝ, 0 < x →
      ‖VK κ x α β t‖ ≤ CV * (1 + x / (1 + |t|)) ^ (-(3 : ℝ)))
    {h k : ℕ} (hh : 1 ≤ h) (hhy : (h : ℝ) ≤ ylen θ q) (hk : 1 ≤ k) (hky : (k : ℝ) ≤ ylen θ q)
    {p : ℕ × ℕ} (hm : 1 ≤ p.1) (hn : 1 ≤ p.2) :
    ‖twTerm θ P q κ α β t h k p‖ ≤ Pabs P ^ 2 * CV *
      ((((p.1 * h : ℕ) : ℝ) * ((p.2 * k : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ) + δ) *
        (1 + ((p.1 * h : ℕ) : ℝ) * ((p.2 * k : ℕ) : ℝ) /
          (ylen θ q * ylen θ q * q * (1 + |t|))) ^ (-(3 : ℝ))) := by
  have hq1 : 1 ≤ q := by omega
  have hα8 : ‖α‖ ≤ 1 / 8 := hα.trans hδ
  have hβ8 : ‖β‖ ≤ 1 / 8 := hβ.trans hδ
  refine (norm_twTerm_le θ P q κ hκ hα8 hβ8 t hCV hq1 hh hk hm hn).trans ?_
  have hb1 := abs_bcoef_le_Pabs hθ hq P hh
  have hb2 := abs_bcoef_le_Pabs hθ hq P hk
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm1 : (1 : ℝ) ≤ p.1 := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ p.2 := by exact_mod_cast hn
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hy0 : 0 < ylen θ q := lt_of_lt_of_le one_pos (hh1.trans hhy)
  have hT0 : (0 : ℝ) < 1 + |t| := by positivity
  set e : ℝ := -(1 / 2 : ℝ) + δ with he
  have eh : (h : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (h : ℝ) ^ e :=
    Real.rpow_le_rpow_of_exponent_le hh1 (by linarith)
  have ek : (k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (k : ℝ) ^ e :=
    Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
  have em : (p.1 : ℝ) ^ (-(1 / 2 + α.re)) ≤ (p.1 : ℝ) ^ e := by
    apply Real.rpow_le_rpow_of_exponent_le hm1
    have := (abs_le.1 ((abs_re_le_norm α).trans hα)).1
    linarith
  have en : (p.2 : ℝ) ^ (-(1 / 2 + β.re)) ≤ (p.2 : ℝ) ^ e := by
    apply Real.rpow_le_rpow_of_exponent_le hn1
    have := (abs_le.1 ((abs_re_le_norm β).trans hβ)).1
    linarith
  have eV : (1 + (p.1 : ℝ) * p.2 / q / (1 + |t|)) ^ (-(3 : ℝ)) ≤
      (1 + ((p.1 * h : ℕ) : ℝ) * ((p.2 * k : ℕ) : ℝ) /
          (ylen θ q * ylen θ q * q * (1 + |t|))) ^ (-(3 : ℝ)) := by
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
    have hsplit : ((p.1 * h : ℕ) : ℝ) * ((p.2 * k : ℕ) : ℝ) /
        (ylen θ q * ylen θ q * q * (1 + |t|)) =
        (p.1 : ℝ) * p.2 / q / (1 + |t|) * ((h : ℝ) * k / (ylen θ q * ylen θ q)) := by
      push_cast; field_simp
    rw [hsplit]
    have hhk : (h : ℝ) * k / (ylen θ q * ylen θ q) ≤ 1 :=
      div_le_one_of_le₀ (mul_le_mul hhy hky (by positivity) hy0.le) (by positivity)
    have h0 : 0 ≤ (p.1 : ℝ) * p.2 / q / (1 + |t|) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hhk h0]
  have hprod : (((p.1 * h : ℕ) : ℝ) * ((p.2 * k : ℕ) : ℝ)) ^ e =
      (h : ℝ) ^ e * (k : ℝ) ^ e * ((p.1 : ℝ) ^ e * (p.2 : ℝ) ^ e) := by
    push_cast
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
      (by positivity), Real.mul_rpow (by positivity) (by positivity)]
    ring
  have hP0 : 0 ≤ Pabs P := (abs_nonneg _).trans hb1
  rw [hprod]
  calc |bcoef θ P q h| * |bcoef θ P q k| * (h : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((p.1 : ℝ) ^ (-(1 / 2 + α.re)) * (p.2 : ℝ) ^ (-(1 / 2 + β.re)) *
          (CV * (1 + (p.1 : ℝ) * p.2 / q / (1 + |t|)) ^ (-(3 : ℝ))))
      ≤ Pabs P * Pabs P * (h : ℝ) ^ e * (k : ℝ) ^ e * ((p.1 : ℝ) ^ e * (p.2 : ℝ) ^ e *
          (CV * (1 + ((p.1 * h : ℕ) : ℝ) * ((p.2 * k : ℕ) : ℝ) /
            (ylen θ q * ylen θ q * q * (1 + |t|))) ^ (-(3 : ℝ)))) := by
        gcongr
    _ = _ := by ring

/-! ## The rearrangement Σ_{h,k} Σ_{m,n} F(mh, nk) ≤ Σ_{a,b} τ(a)τ(b) F(a,b) -/

/-- #{h ∈ [1, N] : h ∣ a} ≤ τ(a) for a ≠ 0. -/
theorem sum_dvd_le_card_divisors_two {a : ℕ} (ha : a ≠ 0) (N : ℕ) :
    ∑ h ∈ Icc 1 N, (if h ∣ a then (1 : ℝ) else 0) ≤ (a.divisors.card : ℝ) := by
  rw [Finset.sum_boole]
  exact_mod_cast Finset.card_le_card (fun h hh => by
    rw [mem_filter] at hh
    exact Nat.mem_divisors.2 ⟨hh.2, ha⟩)

/-- For F ≥ 0 vanishing when a coordinate is 0, with Σ τ(a)τ(b)F(a,b) convergent: each
    p ↦ F(mh, nk) is summable (h, k ≥ 1), and
    Σ_{h,k ∈ [1,N]} Σ_{m,n} F(mh, nk) ≤ Σ_{a,b} τ(a)τ(b)F(a,b). -/
theorem rearrange_two (F : ℕ × ℕ → ℝ) (hF0 : ∀ x, 0 ≤ F x)
    (hFz : ∀ x : ℕ × ℕ, x.1 = 0 ∨ x.2 = 0 → F x = 0)
    (hS : Summable fun x : ℕ × ℕ => (x.1.divisors.card : ℝ) * x.2.divisors.card * F x)
    (N : ℕ) :
    (∀ h k : ℕ, 1 ≤ h → 1 ≤ k → Summable fun p : ℕ × ℕ => F (p.1 * h, p.2 * k)) ∧
    ∑ h ∈ Icc 1 N, ∑ k ∈ Icc 1 N, ∑' p : ℕ × ℕ, F (p.1 * h, p.2 * k) ≤
      ∑' x : ℕ × ℕ, (x.1.divisors.card : ℝ) * x.2.divisors.card * F x := by
  have hle : ∀ x : ℕ × ℕ, F x ≤ (x.1.divisors.card : ℝ) * x.2.divisors.card * F x := by
    intro x
    by_cases hx : x.1 = 0 ∨ x.2 = 0
    · rw [hFz x hx, mul_zero]
    · push Not at hx
      have h1 : (1 : ℝ) ≤ x.1.divisors.card := by
        exact_mod_cast Finset.card_pos.2 (Nat.nonempty_divisors.2 hx.1)
      have h2 : (1 : ℝ) ≤ x.2.divisors.card := by
        exact_mod_cast Finset.card_pos.2 (Nat.nonempty_divisors.2 hx.2)
      exact le_mul_of_one_le_left (hF0 x) (one_le_mul_of_one_le_of_one_le h1 h2)
  have hFS : Summable F := hS.of_nonneg_of_le hF0 hle
  have hinj : ∀ h k : ℕ, 1 ≤ h → 1 ≤ k →
      Function.Injective (fun p : ℕ × ℕ => (p.1 * h, p.2 * k)) := by
    intro h k hh hk p p' hpp
    simp only [Prod.mk.injEq] at hpp
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right hh hpp.1) (Nat.eq_of_mul_eq_mul_right hk hpp.2)
  have hsumm : ∀ h k : ℕ, 1 ≤ h → 1 ≤ k → Summable fun p : ℕ × ℕ => F (p.1 * h, p.2 * k) :=
    fun h k hh hk => hFS.comp_injective (hinj h k hh hk)
  refine ⟨hsumm, ?_⟩
  set f : ℕ → ℕ → ℕ × ℕ → ℝ := fun h k x => if h ∣ x.1 ∧ k ∣ x.2 then F x else 0 with hf
  have hf0 : ∀ h k x, 0 ≤ f h k x := by
    intro h k x; simp only [hf]; split_ifs
    exacts [hF0 x, le_rfl]
  have hfF : ∀ h k x, f h k x ≤ F x := by
    intro h k x; simp only [hf]; split_ifs
    exacts [le_rfl, hF0 x]
  have hfS : ∀ h k, Summable (f h k) := fun h k => hFS.of_nonneg_of_le (hf0 h k) (hfF h k)
  have heq : ∀ h k : ℕ, 1 ≤ h → 1 ≤ k →
      ∑' p : ℕ × ℕ, F (p.1 * h, p.2 * k) = ∑' x, f h k x := by
    intro h k hh hk
    rw [← (hinj h k hh hk).tsum_eq (f := f h k)]
    · apply tsum_congr
      intro p
      simp only [hf]
      rw [ite_eq_left ⟨Dvd.intro_left _ rfl, Dvd.intro_left _ rfl⟩]
    · intro x hx
      rw [Function.mem_support] at hx
      by_cases hd : h ∣ x.1 ∧ k ∣ x.2
      · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hd
        refine ⟨(a, b), Prod.ext ?_ ?_⟩
        · simp only [ha]; ring
        · simp only [hb]; ring
      · exact absurd (by simp only [hf]; exact ite_eq_right hd) hx
  calc ∑ h ∈ Icc 1 N, ∑ k ∈ Icc 1 N, ∑' p : ℕ × ℕ, F (p.1 * h, p.2 * k)
      = ∑ h ∈ Icc 1 N, ∑ k ∈ Icc 1 N, ∑' x, f h k x := by
        apply sum_congr rfl; intro h hh; apply sum_congr rfl; intro k hk
        exact heq h k (mem_Icc.1 hh).1 (mem_Icc.1 hk).1
    _ = ∑' x, ∑ h ∈ Icc 1 N, ∑ k ∈ Icc 1 N, f h k x := by
        rw [Summable.tsum_finsetSum (fun h _ => summable_sum (fun k _ => hfS h k))]
        apply sum_congr rfl; intro h _
        rw [Summable.tsum_finsetSum (fun k _ => hfS h k)]
    _ ≤ _ := by
        refine Summable.tsum_le_tsum (fun x => ?_)
          (summable_sum fun h _ => summable_sum fun k _ => hfS h k) hS
        by_cases hx : x.1 = 0 ∨ x.2 = 0
        · rw [hFz x hx, mul_zero]
          apply le_of_eq
          apply sum_eq_zero; intro h _; apply sum_eq_zero; intro k _
          simp only [hf, hFz x hx, ite_self]
        · push Not at hx
          have hpt : ∀ h k, f h k x =
              (if h ∣ x.1 then (1 : ℝ) else 0) * (if k ∣ x.2 then (1 : ℝ) else 0) * F x := by
            intro h k
            by_cases h1 : h ∣ x.1 <;> by_cases h2 : k ∣ x.2 <;> simp [hf, h1, h2]
          have hfact : ∑ h ∈ Icc 1 N, ∑ k ∈ Icc 1 N, f h k x =
              (∑ h ∈ Icc 1 N, (if h ∣ x.1 then (1 : ℝ) else 0)) *
                (∑ k ∈ Icc 1 N, (if k ∣ x.2 then (1 : ℝ) else 0)) * F x := by
            simp_rw [hpt]
            rw [Finset.sum_mul_sum, Finset.sum_mul]
            apply sum_congr rfl; intro h _
            rw [Finset.sum_mul]
          rw [hfact]
          have hs1 := sum_dvd_le_card_divisors_two hx.1 N
          have hs2 := sum_dvd_le_card_divisors_two hx.2 N
          have hs10 : 0 ≤ ∑ h ∈ Icc 1 N, (if h ∣ x.1 then (1 : ℝ) else 0) :=
            sum_nonneg fun h _ => by split_ifs <;> norm_num
          have hs20 : 0 ≤ ∑ k ∈ Icc 1 N, (if k ∣ x.2 then (1 : ℝ) else 0) :=
            sum_nonneg fun h _ => by split_ifs <;> norm_num
          exact mul_le_mul_of_nonneg_right (mul_le_mul hs1 hs2 hs20 (by positivity)) (hF0 x)

/-! ## The majorant and Lemma lem:G -/

/-- The majorant on pairs (a,b):
    (ab)^{−1/2+δ}(1+ab/W)^{−3}((q−1)·1_{GCond q a b} + 1) for a, b ≥ 1, and 0 otherwise. -/
noncomputable def offMaj_two (q : ℕ) (δ W : ℝ) (x : ℕ × ℕ) : ℝ :=
  if 1 ≤ x.1 ∧ 1 ≤ x.2 then
    ((x.1 : ℝ) * x.2) ^ (-(1 / 2 : ℝ) + δ) * (1 + (x.1 : ℝ) * x.2 / W) ^ (-(3 : ℝ)) *
      (((q : ℝ) - 1) * (if GCond q x.1 x.2 then 1 else 0) + 1)
  else 0

theorem offMaj_nonneg_two {q : ℕ} (hq : 1 ≤ q) (δ : ℝ) {W : ℝ} (hW : 0 < W) (x : ℕ × ℕ) :
    0 ≤ offMaj_two q δ W x := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hc : (0 : ℝ) ≤ ((q : ℝ) - 1) * (if GCond q x.1 x.2 then 1 else 0) + 1 := by
    by_cases hG : GCond q x.1 x.2
    · rw [ite_eq_left hG]; linarith
    · rw [ite_eq_right hG]; norm_num
  have h1 : 0 ≤ 1 + (x.1 : ℝ) * x.2 / W := by positivity
  unfold offMaj_two
  by_cases hx : 1 ≤ x.1 ∧ 1 ≤ x.2
  · rw [ite_eq_left hx]; positivity
  · rw [ite_eq_right hx]

theorem offMaj_zero_two (q : ℕ) (δ W : ℝ) (x : ℕ × ℕ) (hx : x.1 = 0 ∨ x.2 = 0) :
    offMaj_two q δ W x = 0 := by
  unfold offMaj_two
  rw [ite_eq_right (by omega)]

/-- τ(a)τ(b) times the majorant is (q−1) times the summand of Lemma lem:G (second clause,
    B = 3) at modulus q plus the same summand at modulus 1, when c/log 2W = δ. -/
theorem tau_offMaj_two (q : ℕ) {δ W c : ℝ} (hcδ : c / Real.log (2 * W) = δ) (x : ℕ × ℕ) :
    (x.1.divisors.card : ℝ) * x.2.divisors.card * offMaj_two q δ W x =
      ((q : ℝ) - 1) * lemGTerm q W 3 c x + lemGTerm 1 W 3 c x := by
  unfold offMaj_two lemGTerm
  simp only [GCond_one_two, and_true, hcδ]
  by_cases hx : 1 ≤ x.1 ∧ 1 ≤ x.2
  · rw [ite_eq_left hx, ite_eq_left hx]
    by_cases hG : GCond q x.1 x.2
    · rw [ite_eq_left hG, ite_eq_left ⟨hx.1, hx.2, hG⟩]; ring
    · rw [ite_eq_right hG, ite_eq_right (fun h => hG h.2.2)]; ring
  · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right (fun h => hx ⟨h.1, h.2.1⟩)]; ring

/-! ## The off-diagonal bound -/

/-- **The off-diagonal part of Theorem thm:twisted** (lines 1670-1685): for q prime with
    L ≥ 8C₀, κ ≤ 1, |t| ≤ q and ‖α‖, ‖β‖ ≤ C₀/L,
    |offSum| ≤ K y q^{1/2+ε}(1+|t|)^{1/2+ε}, K depending on θ, P, C₀, ε. -/
theorem offSum_bound {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) (P : Polynomial ℝ) {C₀ : ℝ}
    (hC₀ : 1 ≤ C₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ q : ℕ, q.Prime → 8 * C₀ ≤ Lq q → ∀ κ : ℕ, κ ≤ 1 → ∀ t : ℝ, |t| ≤ q →
      ∀ α β : ℂ, ‖α‖ ≤ C₀ / Lq q → ‖β‖ ≤ C₀ / Lq q →
        ‖offSum θ P q κ α β t‖ ≤
          K * (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε)) := by
  obtain ⟨CV, hCV0, hCV⟩ := exists_norm_VK_le 3 (by norm_num)
  obtain ⟨CG, hCG0, hCG⟩ := lemG_second (ε / 2) (by positivity) (4 * C₀)
  have hP0 : 0 ≤ Pabs P := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set A : ℝ := Pabs P ^ 2 * CV with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨2 * CG * A, fun q hq hL κ hκ t ht α β hα hβ => ?_⟩
  -- the standing quantities
  have hq2 : 2 ≤ q := hq.two_le
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hq0 : (0 : ℝ) < q := by linarith
  have hL8 : 8 ≤ Lq q := by linarith
  have hqne2 : q ≠ 2 := by
    rintro rfl
    have : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    simp only [Lq, Nat.cast_ofNat] at hL8
    linarith
  have hLpos : 0 < Lq q := by linarith
  set δ : ℝ := C₀ / Lq q with hδdef
  have hδ0 : 0 ≤ δ := div_nonneg (by linarith) hLpos.le
  have hδ8 : δ ≤ 1 / 8 := by rw [hδdef, div_le_iff₀ hLpos]; linarith
  have hδL : δ * Lq q = C₀ := div_mul_cancel₀ _ hLpos.ne'
  have hα8 : ‖α‖ ≤ 1 / 8 := hα.trans hδ8
  set y : ℝ := ylen θ q with hydef
  have hy1 : 1 ≤ y := Real.one_le_rpow (by linarith) hθ.le
  have hy0 : 0 < y := by linarith
  set T : ℝ := 1 + |t| with hT
  have hT1 : 1 ≤ T := by linarith [abs_nonneg t]
  set W : ℝ := y * y * q * T with hW
  have hW1 : 1 ≤ W := by
    have : 1 ≤ y * y := one_le_mul_of_one_le_of_one_le hy1 hy1
    have : 1 ≤ y * y * q := one_le_mul_of_one_le_of_one_le this (by linarith)
    exact one_le_mul_of_one_le_of_one_le this hT1
  have hW0 : 0 < W := by linarith
  -- log 2W ≤ 4L, hence c := δ log 2W ≤ 4C₀
  have hyy : y * y ≤ q := by
    rw [hydef, ylen, ← Real.rpow_add hq0]
    calc (q : ℝ) ^ (θ + θ) ≤ (q : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = q := Real.rpow_one _
  have hTq : T ≤ 2 * q := by rw [hT]; linarith
  have h2W : 2 * W ≤ 4 * (q : ℝ) ^ 3 := by
    calc 2 * W = 2 * (y * y) * q * T := by rw [hW]; ring
      _ ≤ 2 * q * q * (2 * q) := by gcongr
      _ = 4 * (q : ℝ) ^ 3 := by ring
  have hlog2W0 : 0 < Real.log (2 * W) := Real.log_pos (by linarith)
  have hlog2W : Real.log (2 * W) ≤ 4 * Lq q := by
    calc Real.log (2 * W) ≤ Real.log (4 * (q : ℝ) ^ 3) := Real.log_le_log (by linarith) h2W
      _ = Real.log 4 + 3 * Lq q := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          simp [Lq]
      _ ≤ 4 * Lq q := by
          have : Real.log 4 ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
          linarith
  set c : ℝ := δ * Real.log (2 * W) with hcdef
  have hc0 : 0 ≤ c := mul_nonneg hδ0 hlog2W0.le
  have hcc : c ≤ 4 * C₀ := by
    calc c ≤ δ * (4 * Lq q) := mul_le_mul_of_nonneg_left hlog2W hδ0
      _ = 4 * C₀ := by rw [← hδL]; ring
  have hcW : c ≤ Real.log (2 * W) := by
    calc c ≤ 1 * Real.log (2 * W) := mul_le_mul_of_nonneg_right (by linarith) hlog2W0.le
      _ = _ := one_mul _
  have hcδ : c / Real.log (2 * W) = δ := by
    rw [hcdef, mul_div_assoc, div_self hlog2W0.ne', mul_one]
  -- Lemma lem:G at moduli q and 1
  obtain ⟨hS1, hB1⟩ := hCG q (by omega) W hW1 3 (by norm_num) c hc0 hcc hcW
  obtain ⟨hS2, hB2⟩ := hCG 1 le_rfl W hW1 3 (by norm_num) c hc0 hcc hcW
  have hτS : Summable fun x : ℕ × ℕ =>
      (x.1.divisors.card : ℝ) * x.2.divisors.card * offMaj_two q δ W x :=
    ((hS1.mul_left ((q : ℝ) - 1)).add hS2).congr fun x => (tau_offMaj_two q hcδ x).symm
  have hτB : ∑' x : ℕ × ℕ, (x.1.divisors.card : ℝ) * x.2.divisors.card * offMaj_two q δ W x ≤
      2 * CG * W ^ (1 / 2 + ε / 2) := by
    rw [tsum_congr (tau_offMaj_two q hcδ), Summable.tsum_add (hS1.mul_left _) hS2,
      Summable.tsum_mul_left _ hS1]
    have hX : 0 ≤ CG * W ^ (1 / 2 + ε / 2) := by positivity
    have h1 : ((q : ℝ) - 1) * ∑' x, lemGTerm q W 3 c x ≤
        ((q : ℝ) - 1) * (CG * W ^ (1 / 2 + ε / 2) / q) :=
      mul_le_mul_of_nonneg_left hB1 (by linarith)
    have h2 : ((q : ℝ) - 1) * (CG * W ^ (1 / 2 + ε / 2) / q) =
        CG * W ^ (1 / 2 + ε / 2) - CG * W ^ (1 / 2 + ε / 2) / q := by
      field_simp
    have h3 : 0 ≤ CG * W ^ (1 / 2 + ε / 2) / q := by positivity
    simp only [Nat.cast_one, div_one] at hB2
    linarith
  -- the rearrangement
  obtain ⟨hsumm, hrear⟩ := rearrange_two (offMaj_two q δ W)
    (offMaj_nonneg_two (q := q) (by omega) δ hW0) (offMaj_zero_two q δ W) hτS ⌊y⌋₊
  -- the pointwise bound
  have hpt : ∀ h ∈ Icc 1 ⌊y⌋₊, ∀ k ∈ Icc 1 ⌊y⌋₊, ∀ p : ℕ × ℕ,
      ‖twTerm θ P q κ α β t h k p * offCoef q κ (p.1 * h) (p.2 * k)‖ ≤
        A * offMaj_two q δ W (p.1 * h, p.2 * k) := by
    intro h hh k hk p
    have hM0 := offMaj_nonneg_two (q := q) (by omega) δ hW0 (p.1 * h, p.2 * k)
    rcases Nat.eq_zero_or_pos p.1 with hm | hm
    · rw [twTerm_zero_fst θ P q κ hα8 β t h k hm, zero_mul, norm_zero]
      exact mul_nonneg hA0 hM0
    rcases Nat.eq_zero_or_pos p.2 with hn | hn
    · rw [twTerm_zero_snd θ P q κ α (hβ.trans hδ8) t h k hn, zero_mul, norm_zero]
      exact mul_nonneg hA0 hM0
    have hh1 := (mem_Icc.1 hh).1
    have hk1 := (mem_Icc.1 hk).1
    have hhy : (h : ℝ) ≤ y :=
      (Nat.cast_le.2 (mem_Icc.1 hh).2).trans (Nat.floor_le hy0.le)
    have hky : (k : ℝ) ≤ y :=
      (Nat.cast_le.2 (mem_Icc.1 hk).2).trans (Nat.floor_le hy0.le)
    have htw := norm_twTerm_le_two hθ P hq2 hκ hδ0 hδ8 hα hβ t hCV0 hCV hh1 hhy hk1 hky hm hn
    have hcoef := norm_offCoef_le_two hq hqne2 κ (p.1 * h) (p.2 * k)
    have hmh : 1 ≤ p.1 * h := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hnk : 1 ≤ p.2 * k := Nat.one_le_iff_ne_zero.2 (by positivity)
    unfold offMaj_two
    rw [ite_eq_left ⟨hmh, hnk⟩, norm_mul]
    have hc0' : 0 ≤ ((q : ℝ) - 1) * (if GCond q (p.1 * h) (p.2 * k) then 1 else 0) + 1 :=
      (norm_nonneg _).trans hcoef
    calc ‖twTerm θ P q κ α β t h k p‖ * ‖offCoef q κ (p.1 * h) (p.2 * k)‖
        ≤ (A * ((((p.1 * h : ℕ) : ℝ) * ((p.2 * k : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ) + δ) *
            (1 + ((p.1 * h : ℕ) : ℝ) * ((p.2 * k : ℕ) : ℝ) / W) ^ (-(3 : ℝ)))) *
          (((q : ℝ) - 1) * (if GCond q (p.1 * h) (p.2 * k) then 1 else 0) + 1) :=
          mul_le_mul htw hcoef (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hsumN : ∀ h ∈ Icc 1 ⌊y⌋₊, ∀ k ∈ Icc 1 ⌊y⌋₊, Summable fun p : ℕ × ℕ =>
      ‖twTerm θ P q κ α β t h k p * offCoef q κ (p.1 * h) (p.2 * k)‖ :=
    fun h hh k hk => Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => hpt h hh k hk p)
      ((hsumm h k (mem_Icc.1 hh).1 (mem_Icc.1 hk).1).mul_left A)
  -- W^{1/2+ε/2} ≤ y q^{1/2+ε} (1+|t|)^{1/2+ε}
  have hWs : W ^ (1 / 2 + ε / 2) ≤ y * (q : ℝ) ^ (1 / 2 + ε) * T ^ (1 / 2 + ε) := by
    rw [hW, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
      (by positivity), Real.mul_rpow hy0.le hy0.le]
    have hys : y ^ (1 / 2 + ε / 2) * y ^ (1 / 2 + ε / 2) = y * y ^ ε := by
      rw [← Real.rpow_add hy0, show 1 / 2 + ε / 2 + (1 / 2 + ε / 2) = 1 + ε by ring,
        Real.rpow_add hy0, Real.rpow_one]
    have hyε : y ^ ε ≤ (q : ℝ) ^ (ε / 2) := by
      rw [hydef, ylen, ← Real.rpow_mul hq0.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
    have hqs : (q : ℝ) ^ (ε / 2) * (q : ℝ) ^ (1 / 2 + ε / 2) = (q : ℝ) ^ (1 / 2 + ε) := by
      rw [← Real.rpow_add hq0]; congr 1; ring
    have hTs : T ^ (1 / 2 + ε / 2) ≤ T ^ (1 / 2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
    calc y ^ (1 / 2 + ε / 2) * y ^ (1 / 2 + ε / 2) * (q : ℝ) ^ (1 / 2 + ε / 2) *
          T ^ (1 / 2 + ε / 2)
        = y * y ^ ε * (q : ℝ) ^ (1 / 2 + ε / 2) * T ^ (1 / 2 + ε / 2) := by rw [hys]
      _ ≤ y * (q : ℝ) ^ (ε / 2) * (q : ℝ) ^ (1 / 2 + ε / 2) * T ^ (1 / 2 + ε) := by gcongr
      _ = y * (q : ℝ) ^ (1 / 2 + ε) * T ^ (1 / 2 + ε) := by rw [mul_assoc y, hqs]
  -- the chain
  calc ‖offSum θ P q κ α β t‖
      ≤ ∑ h ∈ Icc 1 ⌊y⌋₊, ∑ k ∈ Icc 1 ⌊y⌋₊,
          ‖∑' p : ℕ × ℕ, twTerm θ P q κ α β t h k p * offCoef q κ (p.1 * h) (p.2 * k)‖ := by
        unfold offSum
        exact (norm_sum_le _ _).trans (sum_le_sum fun h _ => norm_sum_le _ _)
    _ ≤ ∑ h ∈ Icc 1 ⌊y⌋₊, ∑ k ∈ Icc 1 ⌊y⌋₊,
          ∑' p : ℕ × ℕ, A * offMaj_two q δ W (p.1 * h, p.2 * k) :=
        sum_le_sum fun h hh => sum_le_sum fun k hk =>
          (norm_tsum_le_tsum_norm (hsumN h hh k hk)).trans
            (Summable.tsum_le_tsum (hpt h hh k hk) (hsumN h hh k hk)
              ((hsumm h k (mem_Icc.1 hh).1 (mem_Icc.1 hk).1).mul_left A))
    _ = A * ∑ h ∈ Icc 1 ⌊y⌋₊, ∑ k ∈ Icc 1 ⌊y⌋₊,
          ∑' p : ℕ × ℕ, offMaj_two q δ W (p.1 * h, p.2 * k) := by
        rw [mul_sum]; apply sum_congr rfl; intro h hh
        rw [mul_sum]; apply sum_congr rfl; intro k hk
        exact Summable.tsum_mul_left A (hsumm h k (mem_Icc.1 hh).1 (mem_Icc.1 hk).1)
    _ ≤ A * ∑' x : ℕ × ℕ,
          (x.1.divisors.card : ℝ) * x.2.divisors.card * offMaj_two q δ W x :=
        mul_le_mul_of_nonneg_left hrear hA0
    _ ≤ A * (2 * CG * W ^ (1 / 2 + ε / 2)) := mul_le_mul_of_nonneg_left hτB hA0
    _ ≤ A * (2 * CG * (y * (q : ℝ) ^ (1 / 2 + ε) * T ^ (1 / 2 + ε))) := by gcongr
    _ = 2 * CG * A * (y * (q : ℝ) ^ (1 / 2 + ε) * T ^ (1 / 2 + ε)) := by ring

end ZetaGap.Paper1
