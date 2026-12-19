/-
  ZetaGap/Paper1/S5TwistExpand.lean -- the first step of the proof of Theorem thm:twisted
  of paper 1 (milestone M5d), lines 1661-1668: "Insert Proposition prop:afe and
  M(1/2+it,χ)M(1/2−it,χ̄) = Σ_{h,k≤y} b(h)b(k)χ(h)χ̄(k)h^{−1/2−it}k^{−1/2+it}; the terms with
  q ∣ mn vanish, and Lemma lem:orth applies with a = mh, b = nk. The interchanges are
  justified by the last bound of Lemma lem:stirling with B = 3."

  Results: Φ_κ(α,β,t) = Σ(α,β) + 𝒳_κ(α,β,t)Σ(−β,−α) (`PhiK_eq_twistSum`), where Σ is
  `twistSum`, the sum over h, k ≤ y and (m,n) ∈ ℕ × ℕ of the terms times the character sum
  c(mh,nk) (`orthCoef`); and the split of Σ into (q−1)/2 times the diagonal mh = nk (all
  terms, minus those with q ∣ m) and the rest (`twistSum_eq_diag_off`).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition).

  Junk values: every tsum is of a summable family (`summable_twTerm`, `summable_afeTerm`);
  the character sum is evaluated by Lemma lem:orth only when (ab,q) = 1 and is 0 otherwise
  (`sum_char_eq_orthCoef`).
-/
import ZetaGap.Paper1.S5TwistDefs

open Complex MeasureTheory Filter Topology Set DirichletCharacter Finset

namespace ZetaGap.Paper1

variable {q : ℕ} [NeZero q]

/-- The parity κ of a character with χ(−1) = (−1)^κ, κ ∈ {0,1}, is `kappa χ`. -/
theorem kappa_eq_of_parity {κ : ℕ} (hκ : κ ≤ 1) {χ : DirichletCharacter ℂ q}
    (h : χ (-1) = (-1) ^ κ) : kappa χ = κ := by
  unfold kappa
  interval_cases κ
  · simp only [pow_zero] at h; simp [h]
  · simp only [pow_one] at h
    rw [h, ite_eq_right (by norm_num)]

/-- M(1/2+it,χ)M(1/2−it,χ̄) = Σ_{h,k≤y} b(h)b(k)h^{−1/2−it}k^{−1/2+it}χ(h)χ̄(k) (line 1663). -/
theorem M_mul_M_eq (θ : ℝ) (P : Polynomial ℝ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    M θ P q χ (1 / 2 + t * I) * M θ P q χ⁻¹ (1 / 2 - t * I) =
      ∑ h ∈ Icc 1 ⌊ylen θ q⌋₊, ∑ k ∈ Icc 1 ⌊ylen θ q⌋₊,
        (bcoef θ P q h : ℂ) * (bcoef θ P q k : ℂ) * (h : ℂ) ^ (-(1 / 2 + t * I)) *
          (k : ℂ) ^ (-(1 / 2 - t * I)) * (χ h * χ⁻¹ k) := by
  unfold M
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The character sum Σ_{χ≠χ₀, χ(−1)=(−1)^κ} χ(a)χ̄(b) is `orthCoef q κ a b` for q prime
    (Lemma lem:orth when (ab,q) = 1; 0 otherwise). -/
theorem sum_char_eq_orthCoef (hq : q.Prime) {κ : ℕ} (hκ : κ ≤ 1) (a b : ℕ) :
    ∑ χ ∈ (nonprincipal q).filter (fun χ => χ (-1) = (-1) ^ κ), χ a * χ⁻¹ b =
      orthCoef q κ a b := by
  unfold orthCoef
  by_cases hab : Nat.Coprime (a * b) q
  · rw [ite_eq_left hab]; exact orth_nat hq hκ hab
  · rw [ite_eq_right hab]
    have hq1 := hq.one_lt
    have hdvd : q ∣ a * b := by
      by_contra hn
      exact hab ((Nat.Prime.coprime_iff_not_dvd hq).mpr hn).symm
    refine Finset.sum_eq_zero fun χ _ => ?_
    rcases (Nat.Prime.dvd_mul hq).mp hdvd with ha | hb
    · have : ((a : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff a q).mpr ha
      rw [this, char_zero_eq_zero hq1 χ, zero_mul]
    · have : ((b : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff b q).mpr hb
      rw [this, char_zero_eq_zero hq1 χ⁻¹, mul_zero]

/-- The interchange of the sum over χ with the sums over h, k, m, n (lines 1661-1668): for
    q prime, κ ≤ 1 and ‖α‖, ‖β‖ ≤ 1/8,
    Σ_χ (Σ_{m,n} χ(m)χ̄(n)m^{−s₁}n^{−s₂}𝒱_κ(mn/q)) M(1/2+it,χ)M(1/2−it,χ̄) = Σ(α,β). -/
theorem sum_afe_mul_M_eq (θ : ℝ) (P : Polynomial ℝ) (hq : q.Prime) {κ : ℕ} (hκ : κ ≤ 1)
    {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) :
    ∑ χ ∈ (nonprincipal q).filter (fun χ => χ (-1) = (-1) ^ κ),
        (∑' p : ℕ × ℕ, afeTerm κ χ α β t p) *
          (M θ P q χ (1 / 2 + t * I) * M θ P q χ⁻¹ (1 / 2 - t * I)) =
      twistSum θ P q κ α β t := by
  have hq1 := hq.one_lt
  simp_rw [M_mul_M_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold twistSum
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [← tsum_mul_right]
  rw [← Summable.tsum_finsetSum (fun χ _ => (summable_afeTerm hq1 κ χ hα hβ t).mul_right _)]
  congr 1
  funext p
  have e : ∀ χ : DirichletCharacter ℂ q,
      afeTerm κ χ α β t p * ((bcoef θ P q h : ℂ) * (bcoef θ P q k : ℂ) *
        (h : ℂ) ^ (-(1 / 2 + t * I)) * (k : ℂ) ^ (-(1 / 2 - t * I)) * (χ h * χ⁻¹ k)) =
      twTerm θ P q κ α β t h k p * (χ ((p.1 * h : ℕ) : ZMod q) * χ⁻¹ ((p.2 * k : ℕ) : ZMod q)) := by
    intro χ
    unfold afeTerm twTerm
    push_cast
    rw [map_mul, map_mul]
    ring
  rw [Finset.sum_congr rfl fun χ _ => e χ, ← Finset.mul_sum, sum_char_eq_orthCoef hq hκ]

/-- **Φ_κ after Proposition prop:afe and the mollifiers** (lines 1661-1668): for q prime,
    κ ≤ 1, ‖α‖, ‖β‖ ≤ 1/8 and real t, Φ_κ(α,β,t) = Σ(α,β) + 𝒳_κ(α,β,t) Σ(−β,−α). -/
theorem PhiK_eq_twistSum (θ : ℝ) (P : Polynomial ℝ) (hq : q.Prime) {κ : ℕ} (hκ : κ ≤ 1)
    {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) :
    PhiK θ P q κ α β t =
      twistSum θ P q κ α β t + XK κ q α β t * twistSum θ P q κ (-β) (-α) t := by
  have hβ' : ‖-β‖ ≤ 1 / 8 := by rwa [norm_neg]
  have hα' : ‖-α‖ ≤ 1 / 8 := by rwa [norm_neg]
  rw [← sum_afe_mul_M_eq θ P hq hκ hα hβ t, ← sum_afe_mul_M_eq θ P hq hκ hβ' hα' t,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  unfold PhiK
  refine Finset.sum_congr rfl fun χ hχ => ?_
  rw [Finset.mem_filter] at hχ
  have hχ1 : χ ≠ 1 := by
    have := hχ.1
    simpa [nonprincipal] using this
  have hk := kappa_eq_of_parity hκ hχ.2
  have := afe_prod hq hχ1 hα hβ t
  rw [hk] at this
  have e1 : (1 / 2 + α + t * I : ℂ) = s1 α t := rfl
  have e2 : (1 / 2 + β - t * I : ℂ) = s2 β t := rfl
  rw [e1, e2, this]
  ring

/-! ## The split into the diagonal and the rest -/

omit [NeZero q] in
/-- A crude bound for the character-sum coefficient: ‖c(a,b)‖ ≤ q. -/
theorem norm_orthCoef_le (hq : 1 ≤ q) (κ a b : ℕ) : ‖orthCoef q κ a b‖ ≤ q := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hite : ∀ (p : Prop) [Decidable p], ‖(if p then (1 : ℂ) else 0)‖ ≤ 1 := by
    intro p _; split_ifs <;> simp
  have hpow : ‖((-1 : ℂ)) ^ κ‖ = 1 := by simp
  have hqc : ‖((q : ℂ) - 1) / 2‖ = ((q : ℝ) - 1) / 2 := by
    rw [norm_div, show ((q : ℂ) - 1) = (((q : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    simp
  unfold orthCoef
  by_cases h : Nat.Coprime (a * b) q
  · rw [ite_eq_left h]
    calc ‖((q : ℂ) - 1) / 2 * ((if a ≡ b [MOD q] then 1 else 0) +
          (-1) ^ κ * (if q ∣ a + b then 1 else 0)) - (if κ = 0 then 1 else 0)‖
        ≤ ‖((q : ℂ) - 1) / 2‖ * (‖(if a ≡ b [MOD q] then (1 : ℂ) else 0)‖ +
            ‖((-1 : ℂ)) ^ κ‖ * ‖(if q ∣ a + b then (1 : ℂ) else 0)‖) +
          ‖(if κ = 0 then (1 : ℂ) else 0)‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul]
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
      _ ≤ ((q : ℝ) - 1) / 2 * (1 + 1 * 1) + 1 := by
          rw [hqc, hpow]
          have h1 := hite (a ≡ b [MOD q])
          have h2 := hite (q ∣ a + b)
          have h3 := hite (κ = 0)
          have : 0 ≤ ((q : ℝ) - 1) / 2 := by linarith
          gcongr
      _ = q := by ring
  · rw [ite_eq_right h, norm_zero]; positivity

omit [NeZero q] in
/-- The split of the coefficient (lines 1670, 1687): for h ≥ 1 prime to q,
    c(mh,nk) = (q−1)/2 (1_{mh=nk} − 1_{mh=nk, q∣m}) + c'(mh,nk), c' = `offCoef`. -/
theorem twTerm_mul_orthCoef_eq (θ : ℝ) (P : Polynomial ℝ) (hq : q.Prime) (κ : ℕ) (α β : ℂ)
    (t : ℝ) {h k : ℕ} (hhq : ¬ q ∣ h) (p : ℕ × ℕ) :
    twTerm θ P q κ α β t h k p * orthCoef q κ (p.1 * h) (p.2 * k) =
      ((q : ℂ) - 1) / 2 * ((if p.1 * h = p.2 * k then twTerm θ P q κ α β t h k p else 0) -
        (if p.1 * h = p.2 * k ∧ q ∣ p.1 then twTerm θ P q κ α β t h k p else 0)) +
      twTerm θ P q κ α β t h k p * offCoef q κ (p.1 * h) (p.2 * k) := by
  have hiff : q ∣ p.1 * h ↔ q ∣ p.1 := by
    constructor
    · intro hd
      rcases (Nat.Prime.dvd_mul hq).mp hd with h1 | h2
      · exact h1
      · exact absurd h2 hhq
    · intro hd; exact Dvd.dvd.mul_right hd h
  unfold offCoef
  by_cases he : p.1 * h = p.2 * k
  · by_cases hd : q ∣ p.1
    · have : ¬ (p.1 * h = p.2 * k ∧ ¬ q ∣ p.1 * h) := fun hh => hh.2 (hiff.mpr hd)
      rw [ite_eq_left he, ite_eq_left ⟨he, hd⟩, ite_eq_right this]
      ring
    · have : p.1 * h = p.2 * k ∧ ¬ q ∣ p.1 * h := ⟨he, fun hh => hd (hiff.mp hh)⟩
      have hn : ¬ (p.1 * h = p.2 * k ∧ q ∣ p.1) := fun hh => hd hh.2
      rw [ite_eq_left he, ite_eq_right hn, ite_eq_left this]
      ring
  · have h1 : ¬ (p.1 * h = p.2 * k ∧ q ∣ p.1) := fun hh => he hh.1
    have h2 : ¬ (p.1 * h = p.2 * k ∧ ¬ q ∣ p.1 * h) := fun hh => he hh.1
    rw [ite_eq_right he, ite_eq_right h1, ite_eq_right h2]
    ring

/-- **The diagonal and the rest** (lines 1670-1705): for q prime with ⌊y⌋ < q, κ ≤ 1 and
    ‖α‖, ‖β‖ ≤ 1/8,
    Σ(α,β) = (q−1)/2 (diagonal over all m, n − diagonal terms with q ∣ m) + off-diagonal. -/
theorem twistSum_eq_diag_off (θ : ℝ) (P : Polynomial ℝ) (hq : q.Prime)
    (hYq : ⌊ylen θ q⌋₊ < q) {κ : ℕ} (hκ : κ ≤ 1) {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8)
    (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) :
    twistSum θ P q κ α β t =
      ((q : ℂ) - 1) / 2 * (diagFull θ P q κ α β t - diagRest θ P q κ α β t) +
        offSum θ P q κ α β t := by
  have hq1 : 1 ≤ q := hq.one_lt.le
  unfold twistSum diagFull diagRest offSum
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hh hk
  have hhq : ¬ q ∣ h := fun hd => by
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hs := summable_twTerm θ P hq1 hκ hα hβ t hh.1 hk.1
  have hs1 : Summable fun p : ℕ × ℕ =>
      if p.1 * h = p.2 * k then twTerm θ P q κ α β t h k p else 0 := by
    refine Summable.of_norm_bounded hs.norm fun p => ?_
    split_ifs <;> simp
  have hs2 : Summable fun p : ℕ × ℕ =>
      if p.1 * h = p.2 * k ∧ q ∣ p.1 then twTerm θ P q κ α β t h k p else 0 := by
    refine Summable.of_norm_bounded hs.norm fun p => ?_
    split_ifs <;> simp
  have hs3 : Summable fun p : ℕ × ℕ =>
      twTerm θ P q κ α β t h k p * offCoef q κ (p.1 * h) (p.2 * k) := by
    have hq' : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    refine Summable.of_norm_bounded
      (g := fun p => ‖twTerm θ P q κ α β t h k p‖ * (2 * (q : ℝ))) (hs.norm.mul_right (2 * (q : ℝ))) fun p => ?_
    rw [norm_mul]
    gcongr
    unfold offCoef
    refine (norm_sub_le _ _).trans ?_
    have h1 := norm_orthCoef_le hq1 κ (p.1 * h) (p.2 * k)
    have h2 : ‖((q : ℂ) - 1) / 2 * (if p.1 * h = p.2 * k ∧ ¬ q ∣ p.1 * h then (1 : ℂ) else 0)‖
        ≤ q := by
      rw [norm_mul]
      have : ‖((q : ℂ) - 1) / 2‖ ≤ q := by
        rw [norm_div]
        have := norm_sub_le (q : ℂ) 1
        simp only [Complex.norm_natCast, norm_one] at this
        have h2 : ‖(2 : ℂ)‖ = 2 := by simp
        rw [h2]
        have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
        rw [div_le_iff₀ (by norm_num)]
        linarith
      have h3 : ‖(if p.1 * h = p.2 * k ∧ ¬ q ∣ p.1 * h then (1 : ℂ) else 0)‖ ≤ 1 := by
        split_ifs <;> simp
      calc _ ≤ (q : ℝ) * 1 := by gcongr
        _ = q := mul_one _
    linarith
  rw [← hs1.tsum_sub hs2, ← tsum_mul_left, ← ((hs1.sub hs2).mul_left _).tsum_add hs3]
  congr 1
  funext p
  exact twTerm_mul_orthCoef_eq θ P hq κ α β t hhq p

end ZetaGap.Paper1
