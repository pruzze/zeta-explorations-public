/-
  ZetaGap/Paper1/S4RedMellin.lean -- the first step of the proof of Proposition prop:reduction
  of paper 1 (Section 4.5, lines 1134-1155 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`;
  milestone M6d): Main_ν as a line integral on Re s = 3/2.

  Definition (lines 1136-1139): 𝒟(s) := Σ_{kl≤y} b(kl)μ(k)k^{s−1}/(lφ(k)) D(s;l,kq), over
  coprime squarefree k, l, written `calD θ P q D s` for a general D(s;l,k') (the series `Dser a`
  on Re s > 1, or the continuations `D1c`, `D2c` of Lemma lem:Dnu).

  Proved (lines 1148-1155):
  * `main2_column_eq_lineInt`: Σ_{(m,kq)=1} a(ml) W(m/kq) = (2πi)^{−1}∫_{(3/2)} Ŵ(s)(kq)^s
    D(s;l,kq) ds, "by Theorem thm:mellin(iii) at x = 3/2 and Fubini" (from M6b's
    `column_eq_lineInt` at the principal character modulo kq, both signs);
  * `MainNu_eq_lineInt`: Main_ν = ((q−1)/q)(2πi)^{−1}∫_{(3/2)} Ŵ(s)q^s 𝒟(s) ds, with the
    integrand integrable (`integrable_calD_integrand`), from (eq:Main2) (`MainNu_eq_Main2`).

  Junk values: the integrands are integrable on Re s = 3/2 (so `lineInt` is a genuine
  integral); k^{s−1}, (kq)^s, q^s have positive real bases; φ(k) ≥ 1 for k ≥ 1.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4DnuDefs
import ZetaGap.Paper1.S4Main2
import ZetaGap.Paper1.S4ColumnMellin

open DirichletCharacter Complex MeasureTheory

namespace ZetaGap.Paper1

/-- 𝒟(s) := Σ_{kl≤y} b(kl) μ(k) k^{s−1}/(l φ(k)) D(s;l,kq) (lines 1136-1139), the sum over
    coprime squarefree k, l with kl ≤ y, for a general D(s;l,k'). -/
noncomputable def calD (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) (D : ℕ → ℕ → ℂ → ℂ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, ∑ l ∈ Finset.Icc 1 ⌊ylen θ q⌋₊,
    (if k * l ≤ ⌊ylen θ q⌋₊ ∧ Squarefree k ∧ Squarefree l ∧ Nat.Coprime k l then
      (bcoef θ P q (k * l) : ℂ) * ((ArithmeticFunction.moebius k : ℤ) : ℂ) *
        (k : ℂ) ^ (s - 1) / ((l : ℂ) * ((Nat.totient k : ℕ) : ℂ)) * D l (k * q) s
    else 0)

/-- The principal character modulo kq at q is 0 (q > 1). -/
theorem one_char_q_eq_zero {k q : ℕ} (hq : 1 < q) :
    (1 : DirichletCharacter ℂ (k * q)) (q : ZMod (k * q)) = 0 := by
  rw [one_char_apply_nat, ite_eq_right]
  intro h
  have := Nat.Coprime.coprime_dvd_right (Dvd.intro_left k rfl) h
  rw [Nat.coprime_self] at this
  omega

/-- One sign of the column: Σ_{(m,kq)=1} a(lm) W_ε(m/kq) = (2πi)^{−1}∫_{(3/2)} Ŵ_ε(s)(kq)^s
    D(s;l,kq) ds, with the integrand integrable. -/
theorem main2_column_sign {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T)
    {q : ℕ} (hq : q.Prime) {a : ℕ → ℂ} (ha : SummableCoef a) {k l : ℕ} (hk : 0 < k)
    (hl : 0 < l) {ε : ℝ} (hε : |ε| = 1) :
    (∑' m : ℕ, (if Nat.Coprime m (k * q) then
        a (l * m) * W σ T ε ((m : ℝ) / ((k : ℝ) * (q : ℝ))) else 0)) =
      lineInt (fun s => What σ T ε s * ((((k : ℝ) * q : ℝ) : ℂ) ^ s) * Dser a l (k * q) s)
        (3 / 2) ∧
    Integrable (fun t : ℝ => What σ T ε (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
        ((((k : ℝ) * q : ℝ) : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) *
        Dser a l (k * q) (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) := by
  have hkl : 0 < k * l := Nat.mul_pos hk hl
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hcol := column_eq_lineInt hσ0 hT hadm hq ha hkl hl (1 : DirichletCharacter ℂ (k * q)) hε
  have hint := integrable_column_integrand hσ0 hT hadm hq ha hkl hl
    (1 : DirichletCharacter ℂ (k * q)) hε
  have hx : ((k * l : ℕ) : ℝ) * q / l = (k : ℝ) * q := by
    push_cast; field_simp
  have hbr : ∀ s : ℂ, Apsi a (1 : DirichletCharacter ℂ (k * q)) l s -
      (1 : DirichletCharacter ℂ (k * q)) (q : ZMod (k * q)) * (q : ℂ) ^ (-s) *
        Apsi a (1 : DirichletCharacter ℂ (k * q)) (l * q) s = Dser a l (k * q) s := by
    intro s
    rw [one_char_q_eq_zero hq.one_lt, zero_mul, zero_mul, sub_zero, Dser_eq_Apsi]
  simp only [hx, hbr] at hcol hint
  refine ⟨?_, hint⟩
  rw [← hcol]
  refine tsum_congr fun m => ?_
  rw [one_char_apply_nat]
  by_cases hc : Nat.Coprime m (k * q)
  · have hmq : Nat.Coprime m q := Nat.Coprime.coprime_dvd_right (Dvd.intro_left k rfl) hc
    rw [ite_eq_left hc, ite_eq_left hmq, ite_eq_left hc, mul_one]
    congr 2
    push_cast
    field_simp
  · rw [ite_eq_right hc]
    split_ifs <;> simp

/-- **The Mellin step of prop:reduction** (lines 1148-1152): Σ_{(m,kq)=1} a(ml) W(m/kq)
    = (2πi)^{−1}∫_{(3/2)} Ŵ(s)(kq)^s D(s;l,kq) ds, W = W_+ + W_−, Ŵ = Ŵ_+ + Ŵ_−. -/
theorem main2_column_eq_lineInt {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T)
    {q : ℕ} (hq : q.Prime) {a : ℕ → ℂ} (ha : SummableCoef a) {k l : ℕ} (hk : 0 < k)
    (hl : 0 < l) :
    (∑' m : ℕ, (if Nat.Coprime m (k * q) then
        a (l * m) * Wsum σ T ((m : ℝ) / ((k : ℝ) * (q : ℝ))) else 0)) =
      lineInt (fun s => Whatsum σ T s * ((((k : ℝ) * q : ℝ) : ℂ) ^ s) * Dser a l (k * q) s)
        (3 / 2) ∧
    Integrable (fun t : ℝ => Whatsum σ T (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
        ((((k : ℝ) * q : ℝ) : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) *
        Dser a l (k * q) (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) := by
  obtain ⟨h1, i1⟩ := main2_column_sign hσ0 hT hadm hq ha hk hl (ε := 1) (by simp)
  obtain ⟨h2, i2⟩ := main2_column_sign hσ0 hT hadm hq ha hk hl (ε := -1) (by simp)
  have hσ1 : σ ≤ 1 := by linarith [hadm.1]
  have : NeZero q := ⟨hq.ne_zero⟩
  -- summability of the two signs
  have hsum : ∀ ε : ℝ, |ε| = 1 → Summable fun m : ℕ => (if Nat.Coprime m (k * q) then
      a (l * m) * W σ T ε ((m : ℝ) / ((k : ℝ) * (q : ℝ))) else 0) := by
    intro ε hε
    by_contra hns
    have ha' : SummableCoef (fun n => if Nat.Coprime n k then a (l * n) else 0) := by
      refine (SummableCoef.comp_mul ha hl).of_nonneg_of_le (fun n => by positivity)
        fun n => mul_le_mul_of_nonneg_right (by dsimp only; split_ifs <;> simp) (by positivity)
    have hs := summable_column hσ0 hσ1 hT hq ha' hk (fun _ => if ε = 1 then 1 else 0)
      (fun _ => if ε = 1 then 0 else 1) (C₀ := 1) (fun _ => by split_ifs <;> simp)
      (fun _ => by split_ifs <;> simp)
    apply hns
    refine Summable.of_norm (hs.congr fun m => ?_)
    have hε' : ε = 1 ∨ ε = -1 := by
      rcases abs_eq (zero_le_one) |>.mp hε with h | h <;> simp [h]
    congr 1
    by_cases hc : Nat.Coprime m (k * q)
    · have hmq : Nat.Coprime m q := Nat.Coprime.coprime_dvd_right (Dvd.intro_left k rfl) hc
      have hmk : Nat.Coprime m k := Nat.Coprime.coprime_dvd_right (Dvd.intro q rfl) hc
      rw [ite_eq_left hmq, ite_eq_left hmk, ite_eq_left hc]
      rcases hε' with rfl | rfl <;> norm_num
    · rw [ite_eq_right hc]
      by_cases hmq : Nat.Coprime m q
      · have hmk : ¬ Nat.Coprime m k := fun h => hc (Nat.Coprime.mul_right h hmq)
        rw [ite_eq_left hmq, ite_eq_right hmk, zero_mul]
      · rw [ite_eq_right hmq]
  have e : (fun m : ℕ => (if Nat.Coprime m (k * q) then
      a (l * m) * Wsum σ T ((m : ℝ) / ((k : ℝ) * (q : ℝ))) else 0)) =
      fun m => (if Nat.Coprime m (k * q) then
        a (l * m) * W σ T 1 ((m : ℝ) / ((k : ℝ) * (q : ℝ))) else 0) +
      (if Nat.Coprime m (k * q) then
        a (l * m) * W σ T (-1) ((m : ℝ) / ((k : ℝ) * (q : ℝ))) else 0) := by
    funext m; unfold Wsum; split_ifs <;> ring
  refine ⟨?_, ?_⟩
  · rw [e, (hsum 1 (by simp)).tsum_add (hsum (-1) (by simp)), h1, h2]
    unfold lineInt
    rw [← mul_add, ← integral_add i1 i2]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [Whatsum]
    push_cast
    ring
  · refine (i1.add i2).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply, Whatsum]
    ring

/-! ## Main_ν as one line integral (lines 1153-1155) -/

theorem lineInt_const_mul (a : ℂ) (f : ℂ → ℂ) (c : ℝ) :
    lineInt (fun z => a * f z) c = a * lineInt f c := by
  unfold lineInt
  rw [integral_const_mul]; ring

theorem lineInt_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ) (c : ℝ)
    (hf : ∀ i ∈ S, Integrable (fun t : ℝ => f i ((c : ℂ) + (t : ℂ) * I))) :
    lineInt (fun z => ∑ i ∈ S, f i z) c = ∑ i ∈ S, lineInt (f i) c := by
  unfold lineInt
  rw [integral_finsetSum S hf, Finset.mul_sum]

/-- The (k,l)-term of Ŵ(s)q^s𝒟(s) is b(kl)/(kl)·μ(k)/φ(k) times Ŵ(s)(kq)^sD(s;l,kq). -/
theorem calD_term_eq (W D : ℂ → ℂ) (b μ : ℂ) {k l q : ℕ} (hk : 0 < k) (s : ℂ) :
    W s * (q : ℂ) ^ s * (b * μ * (k : ℂ) ^ (s - 1) / ((l : ℂ) * ((Nat.totient k : ℕ) : ℂ)) *
      D s) =
    b / ((k * l : ℕ) : ℂ) * (μ / ((Nat.totient k : ℕ) : ℂ)) *
      (W s * ((((k : ℝ) * q : ℝ) : ℂ) ^ s) * D s) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hcp : ((((k : ℝ) * q : ℝ) : ℂ) ^ s) = (k : ℂ) ^ s * (q : ℂ) ^ s := by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
    push_cast; ring
  rw [hcp, Complex.cpow_sub _ _ hk0, Complex.cpow_one]
  by_cases hl : (l : ℂ) = 0
  · simp [hl]
  by_cases hφ : ((Nat.totient k : ℕ) : ℂ) = 0
  · simp [hφ]
  push_cast
  field_simp

/-- **Main_ν = ((q−1)/q)(2πi)^{−1}∫_{(3/2)} Ŵ(s)q^s𝒟(s) ds** (lines 1153-1155), with
    𝒟 = `calD θ P q (Dser a)`, for a general coefficient a with Σ|a(n)|n^{−3/2} < ∞, q prime,
    y < q, σ admissible for T; the integrand is integrable. -/
theorem MainNu_eq_lineInt {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T)
    (θ : ℝ) (P : Polynomial ℝ) {q : ℕ} [NeZero q] (hq : q.Prime) (hyq : ylen θ q < q)
    {a : ℕ → ℂ} (ha : SummableCoef a) :
    MainNu θ P q σ T a = ((q : ℂ) - 1) / q *
      lineInt (fun s => Whatsum σ T s * (q : ℂ) ^ s * calD θ P q (Dser a) s) (3 / 2) ∧
    Integrable (fun t : ℝ => Whatsum σ T (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
      (q : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
      calD θ P q (Dser a) (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) := by
  have hσ1 : σ ≤ 1 := by linarith [hadm.1]
  set Y := ⌊ylen θ q⌋₊
  set cond : ℕ → ℕ → Prop := fun k l =>
    k * l ≤ Y ∧ Squarefree k ∧ Squarefree l ∧ Nat.Coprime k l
  -- the (k,l) pieces
  set g : ℕ → ℕ → ℂ → ℂ := fun k l s =>
    if cond k l then
      (bcoef θ P q (k * l) : ℂ) / ((k * l : ℕ) : ℂ) *
        (((ArithmeticFunction.moebius k : ℤ) : ℂ) / ((Nat.totient k : ℕ) : ℂ)) *
        (Whatsum σ T s * ((((k : ℝ) * q : ℝ) : ℂ) ^ s) * Dser a l (k * q) s)
    else 0 with hg
  have hpt : ∀ s : ℂ, Whatsum σ T s * (q : ℂ) ^ s * calD θ P q (Dser a) s =
      ∑ k ∈ Finset.Icc 1 Y, ∑ l ∈ Finset.Icc 1 Y, g k l s := by
    intro s
    unfold calD
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
    simp only [hg]
    split_ifs
    · exact calD_term_eq (Whatsum σ T) (Dser a l (k * q)) _ _ hk0 s
    · rw [mul_zero]
  have hint : ∀ k ∈ Finset.Icc 1 Y, ∀ l ∈ Finset.Icc 1 Y,
      Integrable (fun t : ℝ => g k l (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) := by
    intro k hk l hl
    have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
    have hl0 : 0 < l := (Finset.mem_Icc.mp hl).1
    simp only [hg]
    split_ifs
    · exact ((main2_column_eq_lineInt hσ0 hT hadm hq ha hk0 hl0).2.const_mul _)
    · exact integrable_zero _ _ _
  have hint2 : ∀ k ∈ Finset.Icc 1 Y, Integrable (fun t : ℝ =>
      ∑ l ∈ Finset.Icc 1 Y, g k l (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) :=
    fun k hk => integrable_finsetSum _ fun l hl => hint k hk l hl
  refine ⟨?_, ?_⟩
  · rw [MainNu_eq_Main2 hσ0 hσ1 hT θ P hq hyq ha]
    congr 1
    have hfun : (fun s => Whatsum σ T s * (q : ℂ) ^ s * calD θ P q (Dser a) s) =
        fun s => ∑ k ∈ Finset.Icc 1 Y, ∑ l ∈ Finset.Icc 1 Y, g k l s := funext hpt
    rw [hfun, lineInt_finset_sum (Finset.Icc 1 Y) (fun k s => ∑ l ∈ Finset.Icc 1 Y, g k l s)
      (3 / 2) hint2]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [lineInt_finset_sum (Finset.Icc 1 Y) (g k) (3 / 2) (hint k hk)]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
    have hl0 : 0 < l := (Finset.mem_Icc.mp hl).1
    simp only [hg]
    split_ifs with hc
    · rw [lineInt_const_mul, ← (main2_column_eq_lineInt hσ0 hT hadm hq ha hk0 hl0).1]
    · unfold lineInt; simp
  · have : (fun t : ℝ => Whatsum σ T (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
        (q : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
        calD θ P q (Dser a) (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ => ∑ k ∈ Finset.Icc 1 Y, ∑ l ∈ Finset.Icc 1 Y,
          g k l (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := funext fun t => hpt _
    rw [this]
    exact integrable_finsetSum _ hint2

end ZetaGap.Paper1
