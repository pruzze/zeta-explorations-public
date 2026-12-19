/-
  ZetaGap/Paper1/S4Shift.lean -- the algebraic core of the proof of Proposition prop:Anu of
  paper 1 (Section 4.4, lines 1001-1024; milestone M6c):

  * (eq:shift) (line 1004, proof lines 1006-1012): for arithmetic functions α, β and
    m, d ≥ 1, (α*β)(md) = Σ_{d₁d₂=d} Σ_{m₁m₂=m, (m₂,d₁)=1} α(m₁d₁) β(m₂d₂) (`eq_shift`),
    by the paper's bijection (d₁,d₂,m₁,m₂) ↦ (m₁d₁, m₂d₂) with inverse d₂ := (n₂,d),
    d₁ := d/d₂, mⱼ := nⱼ/dⱼ;
  * the factorisations on Re s > 1 (lines 1012-1024), for every character ψ (no primitivity)
    and d ≥ 1: A₁(s,ψ,d) = Σ_{d₁d₂=d} F₁(s;d₁)F₂(s;d₁;d₂) (`Apsi_a1_eq`) and
    A₂(s,ψ,d) = −Σ_{d₁d₂d₃d₄=d} F₁(s;d₁)F₂(s;d₁;d₂)F₂(s;d₁d₂;d₃)B(s,ψ,d₁d₂d₃,d₄)
    (`Apsi_a2_eq`), by (eq:shift) applied to −a₂ = Λ*(log*(log*b)) three times. Each step
    is a product of Dirichlet series (Mathlib's `LSeries_convolution'`) for the coefficient
    sequences m ↦ 1_{(m,g)=1} ψ(m) f(md) (`twShift`, `LSeries_twShift_conv`); the coprimality
    to g accumulates as g, gd₁, gd₁d₂;
  * the closed forms (lines 1016-1023): F₁(s;1) = −(L'/L)(s,ψ), F₁(s;p^a) = log p/(1−ψ(p)p^{−s}),
    F₁(s;d₁) = 0 otherwise, F₂(s;g;d₂) = log(d₂)L(s,ψ)Φ(s,ψ,g) − ∂_s(L(s,ψ)Φ(s,ψ,g)).

  Junk values: every `tsum` here is an absolutely convergent Dirichlet series on Re s > 1
  (`LSeriesSummable_twShift`, `summable_F1ser_term`, `summable_F2ser_term`); `Bsum` is a
  finite sum, and b(me) = 0 for m > y/e (`bArith_mul_eq_zero`), so its truncation m ≤ y/e is
  harmless (`Bsum_eq_LSeries`). `LFunction` is used only at Re s > 1, where it is the L-series
  (`LFunction_eq_LSeries`), and its derivative there is compared through
  `Filter.EventuallyEq.deriv_eq` on the open set s ≠ 1.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4NPDefs
import ZetaGap.Paper1.S4ColumnMellin
import ZetaGap.Paper1.S4Split

open DirichletCharacter Complex Finset LSeries ArithmeticFunction
open scoped LSeries.notation

namespace ZetaGap.Paper1

/-- If n₁n₂ = md then d/(n₂,d) divides n₁ (the inverse map of (eq:shift), line 1007). -/
theorem div_gcd_dvd_of_mul_eq {n1 n2 m d : ℕ} (h : n1 * n2 = m * d) (hd : 0 < d) :
    d / Nat.gcd n2 d ∣ n1 := by
  have hg : 0 < Nat.gcd n2 d := Nat.gcd_pos_of_pos_right n2 hd
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_left n2 d
  obtain ⟨c, hc⟩ := Nat.gcd_dvd_right n2 d
  have hcop : Nat.Coprime (n2 / Nat.gcd n2 d) (d / Nat.gcd n2 d) := Nat.coprime_div_gcd_div_gcd hg
  set g := Nat.gcd n2 d
  have e2 : n2 / g = b := by rw [hb]; exact Nat.mul_div_cancel_left b hg
  have e3 : d / g = c := by rw [hc]; exact Nat.mul_div_cancel_left c hg
  rw [e2, e3] at hcop
  rw [e3]
  have h' : n1 * b = m * c := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc g * (n1 * b) = n1 * (g * b) := by ring
      _ = n1 * n2 := by rw [← hb]
      _ = m * d := h
      _ = m * (g * c) := by rw [← hc]
      _ = g * (m * c) := by ring
  exact hcop.symm.dvd_of_dvd_mul_right ⟨m, by rw [h']; ring⟩

/-- **(eq:shift)** (line 1004, proof lines 1006-1012): for arithmetic functions α, β and
    m, d ≥ 1, (α*β)(md) = Σ_{d₁d₂=d} Σ_{m₁m₂=m, (m₂,d₁)=1} α(m₁d₁) β(m₂d₂), via the bijection
    (d₁,d₂,m₁,m₂) ↦ (m₁d₁, m₂d₂) onto the factorisations n₁n₂ = md, with inverse
    d₂ := (n₂,d), d₁ := d/d₂, mⱼ := nⱼ/dⱼ. -/
theorem eq_shift {R : Type*} [CommSemiring R] (α β : ArithmeticFunction R) {m d : ℕ}
    (hm : 0 < m) (hd : 0 < d) :
    (α * β) (m * d) = ∑ x ∈ d.divisorsAntidiagonal,
      ∑ y ∈ m.divisorsAntidiagonal.filter (fun y => Nat.Coprime y.2 x.1),
        α (y.1 * x.1) * β (y.2 * x.2) := by
  rw [ArithmeticFunction.mul_apply, Finset.sum_sigma']
  symm
  refine Finset.sum_nbij' (fun p => (p.2.1 * p.1.1, p.2.2 * p.1.2))
    (fun n => ⟨(d / Nat.gcd n.2 d, Nat.gcd n.2 d),
      (n.1 / (d / Nat.gcd n.2 d), n.2 / Nat.gcd n.2 d)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨d1, d2⟩, ⟨m1, m2⟩⟩ h
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, Finset.mem_filter] at h ⊢
    obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, -⟩ := h
    refine ⟨by rw [← h1, ← h2]; ring, by positivity⟩
  · rintro ⟨n1, n2⟩ h
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, Finset.mem_filter] at h ⊢
    obtain ⟨h, -⟩ := h
    have hg : 0 < Nat.gcd n2 d := Nat.gcd_pos_of_pos_right n2 hd
    obtain ⟨a, ha⟩ := div_gcd_dvd_of_mul_eq h hd
    obtain ⟨b, hb⟩ := Nat.gcd_dvd_left n2 d
    have hcop : Nat.Coprime (n2 / Nat.gcd n2 d) (d / Nat.gcd n2 d) :=
      Nat.coprime_div_gcd_div_gcd hg
    set g := Nat.gcd n2 d
    set c := d / g with hc
    have hcg : c * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_right n2 d)
    have hc0 : 0 < c := Nat.pos_of_ne_zero (by rintro h0; rw [h0, zero_mul] at hcg; omega)
    have e1 : n1 / c = a := by rw [ha]; exact Nat.mul_div_cancel_left a hc0
    have e2 : n2 / g = b := by rw [hb]; exact Nat.mul_div_cancel_left b hg
    rw [e1, e2]; rw [e2] at hcop
    refine ⟨⟨hcg, hd.ne'⟩, ⟨?_, hm.ne'⟩, hcop⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0 < c * g by rw [hcg]; exact hd)
    calc c * g * (a * b) = (c * a) * (g * b) := by ring
      _ = m * d := by rw [← ha, ← hb, h]
      _ = c * g * m := by rw [hcg]; ring
  · rintro ⟨⟨d1, d2⟩, ⟨m1, m2⟩⟩ h
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal, Finset.mem_filter] at h
    obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, hcop⟩ := h
    have hd1 : 0 < d1 := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hd2 : 0 < d2 := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hgcd : Nat.gcd (m2 * d2) d = d2 := by
      rw [← h1, Nat.gcd_mul_right, hcop, one_mul]
    simp only [hgcd]
    have e1 : d / d2 = d1 := by rw [← h1]; exact Nat.mul_div_cancel d1 hd2
    rw [e1, Nat.mul_div_cancel m1 hd1, Nat.mul_div_cancel m2 hd2]
  · rintro ⟨n1, n2⟩ h
    simp only [Nat.mem_divisorsAntidiagonal] at h
    obtain ⟨h, -⟩ := h
    simp only
    rw [Nat.div_mul_cancel (div_gcd_dvd_of_mul_eq h hd),
      Nat.div_mul_cancel (Nat.gcd_dvd_left n2 d)]
  · intro _ _; rfl

/-! ## The twisted shifted sequences -/

/-- m ↦ 1_{(m,g)=1} ψ(m) f(md), the coefficient sequence of Σ_{(m,g)=1} f(md) ψ(m) m^{−s}. -/
noncomputable def twShift {K : ℕ} (ψ : DirichletCharacter ℂ K) (g d : ℕ) (f : ℕ → ℂ) : ℕ → ℂ :=
  fun m => if Nat.Coprime m g then ψ (m : ZMod K) * f (m * d) else 0

/-- Both factors of a divisor pair of d are positive. -/
theorem pos_of_mem_dA {d : ℕ} {x : ℕ × ℕ} (hx : x ∈ d.divisorsAntidiagonal) :
    0 < x.1 ∧ 0 < x.2 := by
  rw [Nat.mem_divisorsAntidiagonal] at hx
  obtain ⟨h, hd⟩ := hx
  rw [← h] at hd
  exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul hd), Nat.pos_of_ne_zero (right_ne_zero_of_mul hd)⟩

/-- (eq:shift) for the Dirichlet convolution `⍟` of complex sequences (values at 0 ignored). -/
theorem conv_shift (f h : ℕ → ℂ) {m d : ℕ} (hm : 0 < m) (hd : 0 < d) :
    (f ⍟ h) (m * d) = ∑ x ∈ d.divisorsAntidiagonal,
      ∑ y ∈ m.divisorsAntidiagonal.filter (fun y => Nat.Coprime y.2 x.1),
        f (y.1 * x.1) * h (y.2 * x.2) := by
  rw [LSeries.convolution, eq_shift _ _ hm hd]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  have hx' := pos_of_mem_dA hx
  have hy' := pos_of_mem_dA (Finset.mem_filter.mp hy).1
  simp [toArithmeticFunction, (Nat.mul_pos hy'.1 hx'.1).ne', (Nat.mul_pos hy'.2 hx'.2).ne']

/-- The shift identity for the twisted sequences: for d ≥ 1,
    1_{(m,g)=1}ψ(m)(f⍟h)(md) = Σ_{d₁d₂=d} (1_{(·,g)=1}ψ f(·d₁) ⍟ 1_{(·,gd₁)=1}ψ h(·d₂))(m)
    (line 1012: ψ(m)m^{−s} is completely multiplicative, and (m₂,d₁)=1 ∧ (m₂,g)=1 is
    (m₂,gd₁)=1). -/
theorem twShift_conv {K : ℕ} (ψ : DirichletCharacter ℂ K) (g : ℕ) {d : ℕ} (hd : 0 < d)
    (f h : ℕ → ℂ) :
    twShift ψ g d (f ⍟ h) =
      ∑ x ∈ d.divisorsAntidiagonal, twShift ψ g x.1 f ⍟ twShift ψ (g * x.1) x.2 h := by
  funext m
  rw [Finset.sum_apply]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [twShift, LSeries.convolution_map_zero]
  simp only [fun (x : ℕ × ℕ) => congrFun (LSeries.convolution_def (twShift ψ g x.1 f)
    (twShift ψ (g * x.1) x.2 h)) m]
  conv_lhs => unfold twShift
  split_ifs with hmg
  · rw [conv_shift f h hm hd, Finset.mul_sum]
    unfold twShift
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hy' := (Nat.mem_divisorsAntidiagonal.mp hy).1
    have h1 : Nat.Coprime y.1 g := Nat.Coprime.coprime_dvd_left ⟨y.2, hy'.symm⟩ hmg
    have h2 : Nat.Coprime y.2 g := Nat.Coprime.coprime_dvd_left ⟨y.1, by rw [← hy']; ring⟩ hmg
    have hψ : ψ (m : ZMod K) = ψ (y.1 : ZMod K) * ψ (y.2 : ZMod K) := by
      rw [← map_mul, ← Nat.cast_mul, hy']
    rw [ite_eq_left h1, hψ]
    by_cases h3 : Nat.Coprime y.2 x.1
    · rw [ite_eq_left h3, ite_eq_left (Nat.Coprime.mul_right h2 h3)]; ring
    · rw [ite_eq_right h3, ite_eq_right (fun h => h3 (Nat.coprime_mul_iff_right.mp h).2)]; ring
  · symm
    unfold twShift
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y hy => ?_
    have hy' := (Nat.mem_divisorsAntidiagonal.mp hy).1
    by_cases h1 : Nat.Coprime y.1 g
    · have h2 : ¬ Nat.Coprime y.2 (g * x.1) := by
        intro h2
        exact hmg (hy' ▸ Nat.Coprime.mul_left h1 (Nat.coprime_mul_iff_right.mp h2).1)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

theorem twShift_neg {K : ℕ} (ψ : DirichletCharacter ℂ K) (g d : ℕ) (f : ℕ → ℂ) :
    twShift ψ g d (-f) = -twShift ψ g d f := by
  funext m; simp only [twShift, Pi.neg_apply]; split_ifs <;> simp

/-- If Σ f(n)n^{−s} converges absolutely and d ≥ 1, so does Σ_{(m,g)=1} ψ(m) f(md) m^{−s}:
    its terms are bounded by d^σ |f(md)| (md)^{−σ}. -/
theorem LSeriesSummable_twShift {K : ℕ} (ψ : DirichletCharacter ℂ K) (g : ℕ) {d : ℕ}
    (hd : 0 < d) {f : ℕ → ℂ} {s : ℂ} (hf : LSeriesSummable f s) :
    LSeriesSummable (twShift ψ g d f) s := by
  have hinj : Function.Injective fun m : ℕ => m * d := fun x y h => Nat.eq_of_mul_eq_mul_right hd h
  have hsum := ((hf.norm.comp_injective hinj).mul_left ((d : ℝ) ^ s.re))
  refine Summable.of_norm_bounded hsum fun m => ?_
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  simp only [Function.comp_apply, norm_term_eq]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  rw [ite_eq_right hm.ne', ite_eq_right (Nat.mul_pos hm hd).ne']
  have hmσ : 0 < (m : ℝ) ^ s.re := Real.rpow_pos_of_pos hmR _
  have hdσ : 0 < (d : ℝ) ^ s.re := Real.rpow_pos_of_pos hdR _
  have e : ((m * d : ℕ) : ℝ) ^ s.re = (m : ℝ) ^ s.re * (d : ℝ) ^ s.re := by
    rw [Nat.cast_mul, Real.mul_rpow hmR.le hdR.le]
  rw [e]
  unfold twShift
  split_ifs
  · rw [norm_mul]
    have := ψ.norm_le_one (m : ZMod K)
    calc ‖ψ (m : ZMod K)‖ * ‖f (m * d)‖ / (m : ℝ) ^ s.re
        ≤ 1 * ‖f (m * d)‖ / (m : ℝ) ^ s.re := by gcongr
      _ = (d : ℝ) ^ s.re * (‖f (m * d)‖ / ((m : ℝ) ^ s.re * (d : ℝ) ^ s.re)) := by
        field_simp
  · rw [norm_zero, zero_div]; positivity

/-- L-series form of the shift: Σ_{(m,g)=1} ψ(m)(f⍟h)(md)m^{−s}
    = Σ_{d₁d₂=d} [Σ_{(m,g)=1} ψ(m)f(md₁)m^{−s}] [Σ_{(m,gd₁)=1} ψ(m)h(md₂)m^{−s}]. -/
theorem LSeries_twShift_conv {K : ℕ} (ψ : DirichletCharacter ℂ K) (g : ℕ) {d : ℕ} (hd : 0 < d)
    {f h : ℕ → ℂ} {s : ℂ} (hf : LSeriesSummable f s) (hh : LSeriesSummable h s) :
    LSeries (twShift ψ g d (f ⍟ h)) s = ∑ x ∈ d.divisorsAntidiagonal,
      LSeries (twShift ψ g x.1 f) s * LSeries (twShift ψ (g * x.1) x.2 h) s := by
  rw [twShift_conv ψ g hd, LSeries_sum fun x hx =>
    (LSeriesSummable_twShift ψ g (pos_of_mem_dA hx).1 hf).convolution
      (LSeriesSummable_twShift ψ (g * x.1) (pos_of_mem_dA hx).2 hh)]
  exact Finset.sum_congr rfl fun x hx => LSeries_convolution'
    (LSeriesSummable_twShift ψ g (pos_of_mem_dA hx).1 hf)
    (LSeriesSummable_twShift ψ (g * x.1) (pos_of_mem_dA hx).2 hh)

/-! ## Identification of A, F₁, F₂, B with L-series of shifted sequences -/

theorem Apsi_eq_LSeries (a : ℕ → ℂ) {K : ℕ} (ψ : DirichletCharacter ℂ K) (d : ℕ) (s : ℂ) :
    Apsi a ψ d s = LSeries (twShift ψ 1 d a) s := by
  unfold Apsi LSeries
  refine tsum_congr fun m => ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [term_of_ne_zero hm, ite_eq_right hm]
    simp only [twShift, ite_eq_left (Nat.coprime_one_right m)]
    rw [Complex.cpow_neg, div_eq_mul_inv, mul_comm d m]; ring

/-- The terms of F₁(s;d₁) are the terms of the L-series of m ↦ ψ(m)Λ(md₁). -/
theorem F1ser_term_eq {K : ℕ} (ψ : DirichletCharacter ℂ K) (d1 : ℕ) (s : ℂ) :
    (fun m : ℕ => (ArithmeticFunction.vonMangoldt (m * d1) : ℂ) * ψ (m : ZMod K) * (m : ℂ) ^ (-s))
      = term (twShift ψ 1 d1 (cplxAF vonMangoldt)) s := by
  funext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [term_of_ne_zero hm]
    simp only [twShift, ite_eq_left (Nat.coprime_one_right m), cplxAF]
    rw [Complex.cpow_neg, div_eq_mul_inv]; ring

theorem F1ser_eq_LSeries {K : ℕ} (ψ : DirichletCharacter ℂ K) (d1 : ℕ) (s : ℂ) :
    F1ser ψ d1 s = LSeries (twShift ψ 1 d1 (cplxAF vonMangoldt)) s := by
  unfold F1ser LSeries
  exact tsum_congr fun m => congrFun (F1ser_term_eq ψ d1 s) m

/-- The terms of F₂(s;g;d₂) are the terms of the L-series of m ↦ 1_{(m,g)=1}ψ(m)log(md₂). -/
theorem F2ser_term_eq {K : ℕ} (ψ : DirichletCharacter ℂ K) (g d2 : ℕ) (s : ℂ) :
    (fun m : ℕ => if Nat.Coprime m g then
      ((Real.log ((m : ℝ) * d2) : ℝ) : ℂ) * ψ (m : ZMod K) * (m : ℂ) ^ (-s) else 0)
      = term (twShift ψ g d2 (cplxAF ArithmeticFunction.log)) s := by
  funext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [term_of_ne_zero hm]
    simp only [twShift, cplxAF, ArithmeticFunction.log_apply, Nat.cast_mul]
    split_ifs
    · rw [Complex.cpow_neg, div_eq_mul_inv]; ring
    · rw [zero_div]

theorem F2ser_eq_LSeries {K : ℕ} (ψ : DirichletCharacter ℂ K) (g d2 : ℕ) (s : ℂ) :
    F2ser ψ g d2 s = LSeries (twShift ψ g d2 (cplxAF ArithmeticFunction.log)) s := by
  unfold F2ser LSeries
  exact tsum_congr fun m => congrFun (F2ser_term_eq ψ g d2 s) m

theorem ylen_nonneg (θ : ℝ) (q : ℕ) : 0 ≤ ylen θ q := by unfold ylen; positivity

/-- b(me) = 0 for m > y/e (e ≥ 1): the restriction m ≤ y/e in B(s,ψ,d,e) (line 957) is
    harmless. -/
theorem bArith_mul_eq_zero (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) {e m : ℕ} (he : 0 < e)
    (hm : ⌊ylen θ q / e⌋₊ < m) : bArith θ P q (m * e) = 0 := by
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have h1 : ylen θ q / e < m := (Nat.floor_lt (div_nonneg (ylen_nonneg θ q) heR.le)).mp hm
  have h2 : ylen θ q < ((m * e : ℕ) : ℝ) := by
    rw [Nat.cast_mul]; exact (div_lt_iff₀ heR).mp h1
  rw [bArith_apply, bcoef, ite_eq_right (not_le.mpr h2)]

/-- B(s,ψ,d,e) = Σ_{(m,d)=1} b(me)ψ(m)m^{−s} over all m ≥ 1 (line 957), as an L-series. -/
theorem Bsum_eq_LSeries (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) {K : ℕ}
    (ψ : DirichletCharacter ℂ K) (g : ℕ) {e : ℕ} (he : 0 < e) (s : ℂ) :
    Bsum P (ylen θ q) ψ g e s = LSeries (twShift ψ g e (cplxAF (bArith θ P q))) s := by
  unfold LSeries Bsum
  rw [tsum_eq_sum (s := (Finset.Icc 1 ⌊ylen θ q / e⌋₊).filter (fun m => Nat.Coprime m g))]
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    have hm0 : m ≠ 0 := by omega
    rw [term_of_ne_zero hm0]
    simp only [twShift, ite_eq_left hm.2, cplxAF, bArith_apply, bcoef_eq_bY]
    rw [Complex.cpow_neg, div_eq_mul_inv]; ring
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    rw [term_of_ne_zero hm0]
    simp only [twShift]
    split_ifs with hc
    · have hlt : ⌊ylen θ q / e⌋₊ < m := by
        by_contra h; exact hm ⟨⟨by omega, by omega⟩, hc⟩
      simp [cplxAF, bArith_mul_eq_zero θ P q he hlt]
    · rw [zero_div]

/-! ## Summability on Re s > 1 -/

theorem LSeriesSummable_cplx_vonMangoldt {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (cplxAF vonMangoldt) s :=
  cplx_vonMangoldt ▸ LSeriesSummable_vonMangoldt hs

theorem LSeriesSummable_cplx_log {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (cplxAF ArithmeticFunction.log) s := by
  have h : logMul (1 : ℕ → ℂ) = cplxAF ArithmeticFunction.log := by
    rw [cplx_log]; funext n; simp [logMul]
  rw [← h]
  exact LSeriesSummable_logMul_of_lt_re
    (by rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast hs)

theorem LSeriesSummable_cplx_b (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) (s : ℂ) :
    LSeriesSummable (cplxAF (bArith θ P q)) s := by
  refine summable_of_ne_finset_zero (s := Finset.Icc 1 ⌊ylen θ q / 1⌋₊) fun n hn => ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [term_of_ne_zero hn0]
    have hlt : ⌊ylen θ q / (1 : ℕ)⌋₊ < n := by
      rw [Finset.mem_Icc, not_and_or] at hn
      push_cast
      omega
    have := bArith_mul_eq_zero θ P q one_pos hlt
    rw [mul_one] at this
    simp [cplxAF, this]

/-- The terms of F₁(s;d₁) are absolutely summable for Re s > 1. -/
theorem summable_F1ser_term {K : ℕ} (ψ : DirichletCharacter ℂ K) {d1 : ℕ} (hd1 : 0 < d1)
    {s : ℂ} (hs : 1 < s.re) :
    Summable fun m : ℕ =>
      (ArithmeticFunction.vonMangoldt (m * d1) : ℂ) * ψ (m : ZMod K) * (m : ℂ) ^ (-s) := by
  rw [F1ser_term_eq]
  exact (LSeriesSummable_twShift ψ 1 hd1 (LSeriesSummable_cplx_vonMangoldt hs))

/-- The terms of F₂(s;g;d₂) are absolutely summable for Re s > 1. -/
theorem summable_F2ser_term {K : ℕ} (ψ : DirichletCharacter ℂ K) (g : ℕ) {d2 : ℕ} (hd2 : 0 < d2)
    {s : ℂ} (hs : 1 < s.re) :
    Summable fun m : ℕ => if Nat.Coprime m g then
      ((Real.log ((m : ℝ) * d2) : ℝ) : ℂ) * ψ (m : ZMod K) * (m : ℂ) ^ (-s) else 0 := by
  rw [F2ser_term_eq]
  exact (LSeriesSummable_twShift ψ g hd2 (LSeriesSummable_cplx_log hs))

/-! ## The factorisations (lines 1012-1024) -/

/-- **A₁(s,ψ,d) = Σ_{d₁d₂=d} F₁(s;d₁) F₂(s;d₁;d₂)** for Re s > 1 (line 1024, "the same holds
    for A₁ with two factors"): (eq:shift) applied to a₁ = Λ*log. -/
theorem Apsi_a1_eq {K : ℕ} (ψ : DirichletCharacter ℂ K) {d : ℕ} (hd : 0 < d) {s : ℂ}
    (hs : 1 < s.re) :
    Apsi (cplxAF a1) ψ d s = ∑ x ∈ d.divisorsAntidiagonal, F1ser ψ x.1 s * F2ser ψ x.1 x.2 s := by
  rw [Apsi_eq_LSeries, a1, cplx_mul, LSeries_twShift_conv ψ 1 hd
    (LSeriesSummable_cplx_vonMangoldt hs) (LSeriesSummable_cplx_log hs)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [one_mul, F1ser_eq_LSeries, F2ser_eq_LSeries]

/-- **A₂(s,ψ,d) = −Σ_{d₁d₂d₃d₄=d} F₁(s;d₁) F₂(s;d₁;d₂) F₂(s;d₁d₂;d₃) B(s,ψ,d₁d₂d₃,d₄)** for
    Re s > 1 (lines 1012-1015): (eq:shift) applied three times to −a₂ = Λ*(log*(log*b)). The
    fourfold factorisation d₁d₂d₃d₄ = d is written as the nested divisor antidiagonals
    d = d₁·r, r = d₂·r', r' = d₃·d₄. -/
theorem Apsi_a2_eq (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) {K : ℕ} (ψ : DirichletCharacter ℂ K)
    {d : ℕ} (hd : 0 < d) {s : ℂ} (hs : 1 < s.re) :
    Apsi (cplxAF (a2 θ P q)) ψ d s = -∑ x ∈ d.divisorsAntidiagonal,
      ∑ x' ∈ x.2.divisorsAntidiagonal, ∑ x'' ∈ x'.2.divisorsAntidiagonal,
        F1ser ψ x.1 s * F2ser ψ x.1 x'.1 s * F2ser ψ (x.1 * x'.1) x''.1 s *
          Bsum P (ylen θ q) ψ (x.1 * x'.1 * x''.1) x''.2 s := by
  have hΛ := LSeriesSummable_cplx_vonMangoldt hs
  have hl := LSeriesSummable_cplx_log hs
  have hb := LSeriesSummable_cplx_b θ P q s
  have hlb := hl.convolution hb
  have hllb := hl.convolution hlb
  have hassoc : vonMangoldt * ArithmeticFunction.log * ArithmeticFunction.log * bArith θ P q =
      vonMangoldt * (ArithmeticFunction.log * (ArithmeticFunction.log * bArith θ P q)) := by
    simp only [mul_assoc]
  rw [Apsi_eq_LSeries, a2, hassoc, cplx_neg, cplx_mul, cplx_mul, cplx_mul, twShift_neg,
    LSeries_neg, LSeries_twShift_conv ψ 1 hd hΛ hllb]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [LSeries_twShift_conv ψ _ (pos_of_mem_dA hx).2 hl hlb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' hx' => ?_
  rw [LSeries_twShift_conv ψ _ (pos_of_mem_dA hx').2 hl hb, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x'' hx'' => ?_
  rw [Bsum_eq_LSeries θ P q ψ _ (pos_of_mem_dA hx'').2, F1ser_eq_LSeries, F2ser_eq_LSeries,
    F2ser_eq_LSeries]
  simp only [one_mul]
  ring

/-! ## The closed forms of F₁ and F₂ (lines 1016-1023) -/

/-- **F₁(s;1) = −(L'/L)(s,ψ)** for Re s > 1 (line 1017). -/
theorem F1ser_one {K : ℕ} [NeZero K] (ψ : DirichletCharacter ℂ K) {s : ℂ} (hs : 1 < s.re) :
    F1ser ψ 1 s = -(deriv (LFunction ψ) s / LFunction ψ s) := by
  have h : twShift ψ 1 1 (cplxAF vonMangoldt) = ↗ψ * ↗Λ := by
    funext m; simp [twShift, cplxAF]
  rw [F1ser_eq_LSeries, h, LSeries_twist_vonMangoldt_eq ψ hs, ← LFunction_eq_LSeries ψ hs,
    ← deriv_LFunction_eq_deriv_LSeries ψ hs, neg_div]

theorem natCast_pow_cpow (p j : ℕ) (s : ℂ) : (((p ^ j : ℕ) : ℂ)) ^ s = ((p : ℂ) ^ s) ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_cpow, ih, pow_succ]

/-- **F₁(s;p^a) = log p/(1 − ψ(p)p^{−s})** for a ≥ 1 and Re s > 1 (line 1017): Λ(mp^a) ≠ 0 only
    for m = p^j, where it is log p, and the geometric series converges. -/
theorem F1ser_prime_pow {K : ℕ} (ψ : DirichletCharacter ℂ K) {p a : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) {s : ℂ} (hs : 1 < s.re) :
    F1ser ψ (p ^ a) s = (Real.log p : ℂ) / (1 - ψ (p : ZMod K) * (p : ℂ) ^ (-s)) := by
  have hξ1 : ‖ψ (p : ZMod K) * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
    have h1 := ψ.norm_le_one (p : ZMod K)
    have h2 : (p : ℝ) ^ (-s.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
    have h3 : 0 ≤ (p : ℝ) ^ (-s.re) := by positivity
    calc ‖ψ (p : ZMod K)‖ * (p : ℝ) ^ (-s.re) ≤ 1 * (p : ℝ) ^ (-s.re) := by gcongr
      _ < 1 := by linarith
  have hsupp : Function.support (fun m : ℕ => (vonMangoldt (m * p ^ a) : ℂ) * ψ (m : ZMod K) *
      (m : ℂ) ^ (-s)) ⊆ Set.range (fun j : ℕ => p ^ j) := by
    intro m hm
    have hΛ : vonMangoldt (m * p ^ a) ≠ 0 := by
      intro h; apply hm; simp [h]
    rw [vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
    obtain ⟨r, k, hr, -, hrk⟩ := hΛ
    have hpr : p = r := by
      have : p ∣ r ^ k := hrk ▸ Dvd.dvd.mul_left (dvd_pow_self p (by omega)) m
      exact (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow this)
    subst hpr
    have : m ∣ p ^ k := hrk ▸ Dvd.intro _ rfl
    obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp this
    exact ⟨i, rfl⟩
  have hterm : ∀ j : ℕ, (vonMangoldt (p ^ j * p ^ a) : ℂ) * ψ ((p ^ j : ℕ) : ZMod K) *
      ((p ^ j : ℕ) : ℂ) ^ (-s) = (Real.log p : ℂ) * (ψ (p : ZMod K) * (p : ℂ) ^ (-s)) ^ j := by
    intro j
    rw [← pow_add, vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hp, Nat.cast_pow,
      map_pow, natCast_pow_cpow, mul_pow]
    ring
  unfold F1ser
  rw [← (Nat.pow_right_injective hp.two_le).tsum_eq hsupp, tsum_congr hterm, tsum_mul_left,
    tsum_geometric_of_norm_lt_one hξ1, div_eq_mul_inv]

/-- **F₁(s;d₁) = 0 unless d₁ = 1 or d₁ is a prime power** (line 1018), for every s: Λ(md₁) = 0,
    since md₁ = r^k forces d₁ ∣ r^k, i.e. d₁ = r^i. -/
theorem F1ser_eq_zero {K : ℕ} (ψ : DirichletCharacter ℂ K) {d1 : ℕ} (h1 : d1 ≠ 1)
    (hpp : ¬ IsPrimePow d1) (s : ℂ) : F1ser ψ d1 s = 0 := by
  unfold F1ser
  have h : ∀ m : ℕ, vonMangoldt (m * d1) = 0 := by
    intro m
    by_contra hne
    rw [← ne_eq, vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hne
    obtain ⟨r, k, hr, -, hrk⟩ := hne
    have : d1 ∣ r ^ k := hrk ▸ Dvd.intro_left m rfl
    obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hr).mp this
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact h1 (pow_zero r)
    · exact hpp ((isPrimePow_nat_iff _).mpr ⟨r, i, hr, hi, rfl⟩)
  simp [h]

/-- ∏_{p ∣ Kg} (1 − ψ(p)p^{−u}) = Φ(u,ψ,g): the factors with p ∣ K, p ∤ g are 1 since
    ψ(p) = 0. -/
theorem prod_primeFactors_mul_eq_PhiE {K : ℕ} [NeZero K] (ψ : DirichletCharacter ℂ K) {g : ℕ}
    (hg : 0 < g) (u : ℂ) :
    ∏ p ∈ (K * g).primeFactors, (1 - ψ (p : ZMod K) * (p : ℂ) ^ (-u)) = PhiE ψ g u := by
  unfold PhiE
  rw [Nat.primeFactors_mul (NeZero.ne K) hg.ne']
  symm
  refine Finset.prod_subset Finset.subset_union_right fun p hp hpg => ?_
  have hpK : p ∈ K.primeFactors := by
    rcases Finset.mem_union.mp hp with h | h
    · exact h
    · exact absurd h hpg
  have hnu : ¬ IsUnit (p : ZMod K) := by
    rw [ZMod.isUnit_iff_coprime, Nat.Prime.coprime_iff_not_dvd (Nat.prime_of_mem_primeFactors hpK),
      not_not]
    exact Nat.dvd_of_mem_primeFactors hpK
  rw [MulChar.map_nonunit _ hnu, zero_mul, sub_zero]

/-- The character ψ lifted to modulus Kg: its value at m is 1_{(m,g)=1} ψ(m). -/
theorem changeLevel_apply_nat {K : ℕ} (ψ : DirichletCharacter ℂ K) (g : ℕ) (m : ℕ) :
    changeLevel (Dvd.intro g rfl : K ∣ K * g) ψ (m : ZMod (K * g)) =
      if Nat.Coprime m g then ψ (m : ZMod K) else 0 := by
  by_cases hc : Nat.Coprime m (K * g)
  · have hcg : Nat.Coprime m g := Nat.Coprime.coprime_dvd_right (Dvd.intro_left K rfl) hc
    rw [ite_eq_left hcg]
    have := changeLevel_eq_cast_of_dvd' ψ (Dvd.intro g rfl : K ∣ K * g) (a := (m : ℤ))
      (Nat.isCoprime_iff_coprime.mpr hc)
    simpa using this
  · have hnu : ¬ IsUnit (m : ZMod (K * g)) := by rwa [ZMod.isUnit_iff_coprime]
    rw [MulChar.map_nonunit _ hnu]
    split_ifs with hcg
    · have hcK : ¬ Nat.Coprime m K := fun h => hc (Nat.Coprime.mul_right h hcg)
      rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
    · rfl

/-- **F₂(s;g;d₂) = log(d₂) L(s,ψ)Φ(s,ψ,g) − ∂_s(L(s,ψ)Φ(s,ψ,g))** for Re s > 1 (lines
    1021-1023): Σ_{(m,g)=1} ψ(m)m^{−s} is the L-series of ψ lifted to modulus Kg, which is
    L(s,ψ)Φ(s,ψ,g) (Mathlib's `LFunction_changeLevel`), and log(md₂) = log m + log d₂. -/
theorem F2ser_eq {K : ℕ} [NeZero K] (ψ : DirichletCharacter ℂ K) {g d2 : ℕ} (hg : 0 < g)
    (hd2 : 0 < d2) {s : ℂ} (hs : 1 < s.re) :
    F2ser ψ g d2 s = (Real.log d2 : ℂ) * (LFunction ψ s * PhiE ψ g s) -
      deriv (fun u => LFunction ψ u * PhiE ψ g u) s := by
  have : NeZero (K * g) := ⟨Nat.mul_ne_zero (NeZero.ne K) hg.ne'⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : DirichletCharacter ℂ (K * g),
      χ = changeLevel (Dvd.intro g rfl : K ∣ K * g) ψ := ⟨_, rfl⟩
  have hval : ∀ m : ℕ, χ (m : ZMod (K * g)) = if Nat.Coprime m g then ψ (m : ZMod K) else 0 :=
    fun m => hχ ▸ changeLevel_apply_nat ψ g m
  have hL : ∀ u : ℂ, u ≠ 1 → LFunction χ u = LFunction ψ u * PhiE ψ g u := fun u hu => by
    rw [hχ, LFunction_changeLevel _ ψ (Or.inr hu), prod_primeFactors_mul_eq_PhiE ψ hg]
  have hs1 : s ≠ 1 := by intro h; rw [h, one_re] at hs; exact lt_irrefl _ hs
  have hderiv : deriv (LFunction χ) s = deriv (fun u => LFunction ψ u * PhiE ψ g u) s := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with u hu using hL u hu
  have hcongr : LSeries (twShift ψ g d2 (cplxAF ArithmeticFunction.log)) s =
      LSeries ((Real.log d2 : ℂ) • ↗χ + ↗χ * cplxAF ArithmeticFunction.log) s := by
    refine LSeries_congr (fun {m} hm => ?_) s
    simp only [twShift, cplxAF, ArithmeticFunction.log_apply, Pi.add_apply, Pi.smul_apply,
      Pi.mul_apply, smul_eq_mul, hval m]
    split_ifs
    · rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hm) (by exact_mod_cast hd2.ne'),
        Complex.ofReal_add]
      ring
    · simp
  rw [F2ser_eq_LSeries, hcongr,
    LSeries_add (((LSeriesSummable_iff (NeZero.ne _) χ).mpr hs).smul _)
      (cplx_log ▸ LSeriesSummable_twist_log χ hs),
    LSeries_smul, cplx_log, LSeries_twist_log_eq χ hs, hderiv, ← LFunction_eq_LSeries χ hs,
    hL s hs1]
  ring

end ZetaGap.Paper1
