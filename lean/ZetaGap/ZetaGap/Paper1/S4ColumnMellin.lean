/-
  ZetaGap/Paper1/S4ColumnMellin.lean -- the first step of the proof of Proposition
  prop:nonprincipal of paper 1 (Section 4.4, lines 1036-1054; milestone M6b):

    "Fix a squarefree k ≤ y, K ∣ k with K > 1, a primitive ψ modulo K, d ∣ k and a sign.
     Splitting N according to q ∣ N, Theorem thm:mellin(iii) on Re s = 3/2 and Fubini give
       Σ_{(N,q)=1} a_ν(dN) ψ(N) W_±(dN/kq)
         = (2πi)^{−1} ∫_{(3/2)} Ŵ_±(s) (kq/d)^s [A_ν(s,ψ,d) − ψ(q) q^{−s} A_ν(s,ψ,dq)] ds."

  with A_ν(s,ψ,d) := Σ_{m≥1} a_ν(md) ψ(m) m^{−s} (Proposition prop:Anu, line 995). This is the
  first consumer of M4d's `W_eq_lineInt` (Theorem 3.5(iii)). It is proved for any coefficient
  a with Σ|a(n)|n^{−3/2} < ∞, any k, d ≥ 1 and any character ψ (no primitivity, squarefreeness
  or d ∣ k is needed for this step); a_ν satisfy the hypothesis (`summableCoef_a1`,
  `summableCoef_a2`). The rest of the proposition (the line shift to Re s = 1/2 + 2ε, which
  needs the continuation and bound of Proposition prop:Anu) is not formalised here.

  `Apsi a ψ d s` is A(s,ψ,d), with the m = 0 term excluded explicitly; on Re s = 3/2 its series
  converges absolutely (`summable_Apsi_term`), and the line integrand is integrable
  (`integrable_column_integrand`), so neither the `tsum` nor `lineInt` is a junk value.
  `coprime_part_eq` is the splitting of N according to q ∣ N.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.KernelInversion
import ZetaGap.Paper1.S4Exact

open DirichletCharacter Complex Finset MeasureTheory Filter

namespace ZetaGap.Paper1

/-- A_ν(s,ψ,d) := Σ_{m≥1} a(dm) ψ(m) m^{−s} (line 995; the paper writes a(md)), for a general
    coefficient a. A `tsum`: it is the paper's A(s,ψ,d) where the series converges (for a = a_ν,
    Re s > 1; it is used on Re s = 3/2), not the continuation of Proposition prop:Anu to
    Re s > 1/2, which is `A1cont`, `A2cont` (S4AnuDefs.lean). -/
noncomputable def Apsi (a : ℕ → ℂ) {K : ℕ} (ψ : DirichletCharacter ℂ K) (d : ℕ) (s : ℂ) : ℂ :=
  ∑' m : ℕ, if m = 0 then 0 else a (d * m) * ψ (m : ZMod K) * (m : ℂ) ^ (-s)

/-- Σ_m |a(dm)| m^{−3/2} < ∞ from Σ_n |a(n)| n^{−3/2} < ∞ (d ≥ 1). -/
theorem summable_sub {a : ℕ → ℂ} (ha : SummableCoef a) {d : ℕ} (hd : 0 < d) :
    Summable fun m : ℕ => ‖a (d * m)‖ * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hinj : Function.Injective fun m : ℕ => d * m := fun x y h => Nat.eq_of_mul_eq_mul_left hd h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := (ha.comp_injective hinj).mul_left ((d : ℝ) ^ (3 / 2 : ℝ))
  refine h1.congr fun m => ?_
  have e1 : (((d * m : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ)) =
      (d : ℝ) ^ (-(3 / 2 : ℝ)) * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [Nat.cast_mul, Real.mul_rpow hd'.le (Nat.cast_nonneg m)]
  have e2 : (d : ℝ) ^ (3 / 2 : ℝ) * (d : ℝ) ^ (-(3 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hd']; simp
  change (d : ℝ) ^ (3 / 2 : ℝ) * (‖a (d * m)‖ * (((d * m : ℕ) : ℝ)) ^ (-(3 / 2 : ℝ))) = _
  rw [e1]
  calc (d : ℝ) ^ (3 / 2 : ℝ) * (‖a (d * m)‖ * ((d : ℝ) ^ (-(3 / 2 : ℝ)) * (m : ℝ) ^ (-(3 / 2 : ℝ))))
      = ((d : ℝ) ^ (3 / 2 : ℝ) * (d : ℝ) ^ (-(3 / 2 : ℝ))) * (‖a (d * m)‖ * (m : ℝ) ^ (-(3 / 2 : ℝ))) := by
        ring
    _ = _ := by rw [e2, one_mul]

/-- The terms of A(s,ψ,d) on Re s = 3/2 are dominated by |a(dm)| m^{−3/2}. -/
theorem norm_Apsi_term_le (a : ℕ → ℂ) {K : ℕ} (ψ : DirichletCharacter ℂ K) (d : ℕ) {s : ℂ}
    (hs : s.re = 3 / 2) (m : ℕ) :
    ‖(if m = 0 then 0 else a (d * m) * ψ (m : ZMod K) * (m : ℂ) ^ (-s))‖ ≤
      ‖a (d * m)‖ * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
  split_ifs with hm
  · rw [norm_zero]; positivity
  · rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm), neg_re, hs]
    have := ψ.norm_le_one (m : ZMod K)
    have h0 : (0 : ℝ) ≤ (m : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
    calc ‖a (d * m)‖ * ‖ψ (m : ZMod K)‖ * (m : ℝ) ^ (-(3 / 2 : ℝ))
        ≤ ‖a (d * m)‖ * 1 * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by gcongr
      _ = _ := by ring

theorem summable_Apsi_term {a : ℕ → ℂ} (ha : SummableCoef a) {K : ℕ} (ψ : DirichletCharacter ℂ K)
    {d : ℕ} (hd : 0 < d) {s : ℂ} (hs : s.re = 3 / 2) :
    Summable fun m : ℕ => (if m = 0 then 0 else a (d * m) * ψ (m : ZMod K) * (m : ℂ) ^ (-s)) :=
  (summable_sub ha hd).of_norm_bounded (norm_Apsi_term_le a ψ d hs)

/-- Σ_{(N,q)=1} a(dN)ψ(N)N^{−s} = A(s,ψ,d) − ψ(q) q^{−s} A(s,ψ,dq) on Re s = 3/2 (q prime):
    split N according to q ∣ N (line 1048). -/
theorem coprime_part_eq {q : ℕ} (hq : q.Prime) {a : ℕ → ℂ} (ha : SummableCoef a) {K : ℕ}
    (ψ : DirichletCharacter ℂ K) {d : ℕ} (hd : 0 < d) {s : ℂ} (hs : s.re = 3 / 2) :
    ∑' N : ℕ, (if Nat.Coprime N q then a (d * N) * ψ (N : ZMod K) * (N : ℂ) ^ (-s) else 0) =
      Apsi a ψ d s - ψ (q : ZMod K) * (q : ℂ) ^ (-s) * Apsi a ψ (d * q) s := by
  set f : ℕ → ℂ := fun m => if m = 0 then 0 else a (d * m) * ψ (m : ZMod K) * (m : ℂ) ^ (-s)
    with hf
  have hfsn : Summable fun m => ‖f m‖ :=
    (summable_sub ha hd).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_Apsi_term_le a ψ d hs)
  have hq0 : 0 < q := hq.pos
  -- the multiples of q
  have hmul : ∑' M : ℕ, f (q * M) = ψ (q : ZMod K) * (q : ℂ) ^ (-s) * Apsi a ψ (d * q) s := by
    unfold Apsi
    rw [← tsum_mul_left]
    congr 1; funext M
    simp only [hf]
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    · rw [ite_eq_right (Nat.mul_ne_zero hq0.ne' hM.ne'), ite_eq_right hM.ne']
      have hqM : ((q * M : ℕ) : ℂ) ^ (-s) = (q : ℂ) ^ (-s) * (M : ℂ) ^ (-s) := by
        push_cast
        rw [← Complex.natCast_mul_cpow]
      rw [hqM, show d * (q * M) = d * q * M by ring]
      push_cast
      rw [map_mul]; ring
  have hsplit : ∀ N : ℕ, f N = (if Nat.Coprime N q then a (d * N) * ψ (N : ZMod K) *
      (N : ℂ) ^ (-s) else 0) + (if q ∣ N then f N else 0) := by
    intro N
    by_cases hc : Nat.Coprime N q
    · have hnd : ¬ q ∣ N := fun h => (Nat.Prime.coprime_iff_not_dvd hq).mp hc.symm h
      rw [ite_eq_left hc, ite_eq_right hnd, add_zero]
      have hN : N ≠ 0 := by rintro rfl; rw [Nat.coprime_zero_left] at hc; exact hq.one_lt.ne' hc
      simp only [hf, ite_eq_right hN]
    · have hdv : q ∣ N := by
        by_contra h; exact hc ((Nat.Prime.coprime_iff_not_dvd hq).mpr h).symm
      rw [ite_eq_right hc, ite_eq_left hdv, zero_add]
  have hs1 : Summable fun N : ℕ => (if Nat.Coprime N q then a (d * N) * ψ (N : ZMod K) *
      (N : ℂ) ^ (-s) else 0) := by
    refine Summable.of_norm (hfsn.of_nonneg_of_le (fun _ => norm_nonneg _) fun N => ?_)
    by_cases hc : Nat.Coprime N q
    · have hN : N ≠ 0 := by rintro rfl; rw [Nat.coprime_zero_left] at hc; exact hq.one_lt.ne' hc
      rw [ite_eq_left hc]; simp only [hf, ite_eq_right hN]; exact le_rfl
    · rw [ite_eq_right hc, norm_zero]; exact norm_nonneg _
  have hs2 : Summable fun N : ℕ => (if q ∣ N then f N else 0) := by
    refine Summable.of_norm (hfsn.of_nonneg_of_le (fun _ => norm_nonneg _) fun N => ?_)
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have htot : Apsi a ψ d s = ∑' N : ℕ, f N := rfl
  have hq2 : ∑' N : ℕ, (if q ∣ N then f N else 0) = ∑' M : ℕ, f (q * M) := by
    rw [← (Function.Injective.tsum_eq (g := fun M : ℕ => q * M)
      (fun x y h => Nat.eq_of_mul_eq_mul_left hq0 h) (f := fun N => if q ∣ N then f N else 0) ?_)]
    · congr 1; funext M; simp
    · intro N hN
      by_contra hr; apply hN
      simp only
      rw [ite_eq_right]; rintro ⟨M, rfl⟩; exact hr ⟨M, rfl⟩
  rw [htot, ← hmul, ← hq2, tsum_congr hsplit, hs1.tsum_add hs2]
  ring

/-- Integrability and the identity of `column_eq_lineInt`, proved together. -/
theorem column_aux {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T)
    {q : ℕ} (hq : q.Prime) {a : ℕ → ℂ} (ha : SummableCoef a) {k d : ℕ} (hk : 0 < k)
    (hd : 0 < d) {K : ℕ} (ψ : DirichletCharacter ℂ K) {ε : ℝ} (hε : |ε| = 1) :
    Integrable (fun t : ℝ => What σ T ε (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
        (((k * q / d : ℝ) : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) *
        (Apsi a ψ d (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) - ψ (q : ZMod K) *
          (q : ℂ) ^ (-(((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) *
          Apsi a ψ (d * q) (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I))) ∧
    ∑' N : ℕ, (if Nat.Coprime N q then
        a (d * N) * ψ (N : ZMod K) * W σ T ε ((d * N : ℕ) / (k * q)) else 0) =
      lineInt (fun s => What σ T ε s * (((k * q / d : ℝ) : ℂ) ^ s) *
        (Apsi a ψ d s - ψ (q : ZMod K) * (q : ℂ) ^ (-s) * Apsi a ψ (d * q) s)) (3 / 2) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : (0 : ℝ) < k * q / d := by positivity
  set z : ℝ → ℂ := fun t => ((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I with hz
  have hzre : ∀ t, (z t).re = 3 / 2 := fun t => by simp [hz]
  -- the N-th term as a line integral
  set G : ℕ → ℝ → ℂ := fun N t => if Nat.Coprime N q then
    a (d * N) * ψ (N : ZMod K) * (What σ T ε (z t) * (((k * q / d : ℝ) : ℂ) ^ (z t)) *
      (N : ℂ) ^ (-(z t))) else 0 with hG
  have hpow : ∀ (N : ℕ), 0 < N → ∀ w : ℂ,
      Complex.exp (-w * (Real.log ((d * N : ℕ) / (k * q)) : ℂ)) =
        ((k * q / d : ℝ) : ℂ) ^ w * (N : ℂ) ^ (-w) := by
    intro N hN w
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hc.ne'),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hN.ne'), ← Complex.exp_add,
      ← Complex.ofReal_log hc.le, ← Complex.ofReal_natCast, ← Complex.ofReal_log hN0.le]
    congr 1
    have : Real.log ((d * N : ℕ) / (k * q)) = Real.log N - Real.log (k * q / d) := by
      push_cast
      rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity)
        (by positivity), Real.log_mul (by positivity) (by positivity)]
      ring
    rw [this]; push_cast; ring
  have hterm : ∀ N : ℕ, (if Nat.Coprime N q then
      a (d * N) * ψ (N : ZMod K) * W σ T ε ((d * N : ℕ) / (k * q)) else 0) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, G N t := by
    intro N
    simp only [hG]
    by_cases hcN : Nat.Coprime N q
    · have hN : 0 < N := Nat.pos_of_ne_zero (by
        rintro rfl; rw [Nat.coprime_zero_left] at hcN; exact hq.one_lt.ne' hcN)
      have hr : (0 : ℝ) < ((d * N : ℕ) : ℝ) / (k * q) := by
        have : (0 : ℝ) < ((d * N : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd hN
        positivity
      rw [ite_eq_left hcN, W_eq_lineInt (x := 3 / 2) hσ0 hT hadm hε (by norm_num) (by norm_num) hr]
      unfold lineInt
      rw [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_left_comm]
      congr 1
      rw [← integral_const_mul]
      congr 1; funext t
      simp only [ite_eq_left hcN, hz]
      rw [hpow N hN]
      ring
    · simp [ite_eq_right hcN]
  -- integrability and the dominating series
  have hWint : Integrable fun t : ℝ => What σ T ε (z t) :=
    verticalIntegrable_What hσ0 hT hadm hε (by norm_num) (by norm_num)
  have hnormG : ∀ N t, ‖G N t‖ ≤ (k * q / d : ℝ) ^ (3 / 2 : ℝ) *
      (‖a (d * N)‖ * (N : ℝ) ^ (-(3 / 2 : ℝ))) * ‖What σ T ε (z t)‖ := by
    intro N t
    simp only [hG]
    split_ifs with hcN
    · have hN : 0 < N := Nat.pos_of_ne_zero (by
        rintro rfl; rw [Nat.coprime_zero_left] at hcN; exact hq.one_lt.ne' hcN)
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hN,
        Complex.norm_cpow_eq_rpow_re_of_pos hc, neg_re, hzre]
      have := ψ.norm_le_one (N : ZMod K)
      have h0 : 0 ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
      have h1 : 0 ≤ (k * q / d : ℝ) ^ (3 / 2 : ℝ) := by positivity
      calc ‖a (d * N)‖ * ‖ψ (N : ZMod K)‖ * (‖What σ T ε (z t)‖ * (k * q / d : ℝ) ^ (3 / 2 : ℝ) *
            (N : ℝ) ^ (-(3 / 2 : ℝ)))
          ≤ ‖a (d * N)‖ * 1 * (‖What σ T ε (z t)‖ * (k * q / d : ℝ) ^ (3 / 2 : ℝ) *
            (N : ℝ) ^ (-(3 / 2 : ℝ))) := by gcongr
        _ = _ := by ring
    · rw [norm_zero]; positivity
  have hGmeas : ∀ N, AEStronglyMeasurable (G N) volume := by
    intro N
    simp only [hG]
    split_ifs
    · refine AEStronglyMeasurable.const_mul ?_ _
      refine (hWint.aestronglyMeasurable.mul ?_).mul ?_
      · exact (Continuous.aestronglyMeasurable (by
          refine Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hc.ne'))))
      · rcases Nat.eq_zero_or_pos N with rfl | hN
        · exact aestronglyMeasurable_const.congr (Eventually.of_forall fun t => by
            simp only; rw [Nat.cast_zero, Complex.zero_cpow]; intro h; have := congrArg Complex.re h; simp [hz] at this)
        · exact (Continuous.aestronglyMeasurable (by
            refine Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hN.ne'))))
    · exact aestronglyMeasurable_const
  have hGint : ∀ N, Integrable (G N) := fun N =>
    Integrable.mono' ((hWint.norm).const_mul _) (hGmeas N) (Eventually.of_forall (hnormG N))
  have hGsum : Summable fun N => ∫ t, ‖G N t‖ := by
    refine (((summable_sub ha hd).mul_left ((k * q / d : ℝ) ^ (3 / 2 : ℝ))).mul_right
      (∫ t, ‖What σ T ε (z t)‖)).of_nonneg_of_le (fun N => integral_nonneg fun t => norm_nonneg _)
      (fun N => ?_)
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _)
      ((hWint.norm).const_mul _) (Eventually.of_forall (hnormG N))
  -- the integrand is Σ_N G_N
  have hpt : ∀ t : ℝ, What σ T ε (z t) * (((k * q / d : ℝ) : ℂ) ^ (z t)) *
      (Apsi a ψ d (z t) - ψ (q : ZMod K) * (q : ℂ) ^ (-(z t)) * Apsi a ψ (d * q) (z t)) =
      ∑' N : ℕ, G N t := by
    intro t
    simp only [hG]
    rw [← coprime_part_eq hq ha ψ hd (hzre t), ← tsum_mul_left]
    congr 1; funext N
    split_ifs <;> ring
  set S := ∑' N : ℕ, ‖a (d * N)‖ * (N : ℝ) ^ (-(3 / 2 : ℝ))
  have hsumt : ∀ t, Summable fun N => ‖G N t‖ := fun t =>
    (((summable_sub ha hd).mul_left ((k * q / d : ℝ) ^ (3 / 2 : ℝ))).mul_right
      ‖What σ T ε (z t)‖).of_nonneg_of_le (fun N => norm_nonneg _) (fun N => hnormG N t)
  refine ⟨?_, ?_⟩
  · -- integrability of the integrand
    simp_rw [show ∀ t : ℝ, ((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I = z t from fun t => rfl, hpt]
    have hmeas : AEStronglyMeasurable (fun t => ∑' N : ℕ, G N t) volume :=
      aestronglyMeasurable_of_tendsto_ae (u := atTop)
        (f := fun M t => ∑ N ∈ Finset.range M, G N t)
        (fun M => Finset.aestronglyMeasurable_fun_sum _ fun N _ => hGmeas N)
        (Eventually.of_forall fun t => ((hsumt t).of_norm).hasSum.tendsto_sum_nat)
    refine Integrable.mono' ((hWint.norm).const_mul ((k * q / d : ℝ) ^ (3 / 2 : ℝ) * S)) hmeas
      (Eventually.of_forall fun t => ?_)
    refine (norm_tsum_le_tsum_norm (hsumt t)).trans ?_
    calc ∑' N, ‖G N t‖ ≤ ∑' N, (k * q / d : ℝ) ^ (3 / 2 : ℝ) *
          (‖a (d * N)‖ * (N : ℝ) ^ (-(3 / 2 : ℝ))) * ‖What σ T ε (z t)‖ :=
          (hsumt t).tsum_le_tsum (fun N => hnormG N t)
            (((summable_sub ha hd).mul_left _).mul_right _)
      _ = _ := by rw [tsum_mul_right, tsum_mul_left]
  · rw [tsum_congr hterm, tsum_mul_left, integral_tsum_of_summable_integral_norm hGint hGsum]
    unfold lineInt
    rw [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun t => (hpt t).symm)

/-- **The first display of the proof of Proposition prop:nonprincipal** (lines 1047-1054): for
    q prime, k, d ≥ 1, a character ψ modulo K, each sign ε = ±1, σ admissible for T, and
    Σ|a(n)|n^{−3/2} < ∞,
      Σ_{(N,q)=1} a(dN) ψ(N) W_ε(dN/kq)
        = (2πi)^{−1} ∫_{(3/2)} Ŵ_ε(s) (kq/d)^s [A(s,ψ,d) − ψ(q) q^{−s} A(s,ψ,dq)] ds,
    by Theorem 3.5(iii) on Re s = 3/2 (`W_eq_lineInt`) and Fubini. The integrand is integrable
    (`integrable_column_integrand`), so `lineInt` is not Lean's junk value. `Admissible`
    (WeightTail.lean) uses c₂ = 600 and is stronger than the paper's admissibility, so this is
    weaker than the paper on σ ∈ (1/2400, about 1/117]. -/
theorem column_eq_lineInt {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T)
    {q : ℕ} (hq : q.Prime) {a : ℕ → ℂ} (ha : SummableCoef a) {k d : ℕ} (hk : 0 < k)
    (hd : 0 < d) {K : ℕ} (ψ : DirichletCharacter ℂ K) {ε : ℝ} (hε : |ε| = 1) :
    ∑' N : ℕ, (if Nat.Coprime N q then
        a (d * N) * ψ (N : ZMod K) * W σ T ε ((d * N : ℕ) / (k * q)) else 0) =
      lineInt (fun s => What σ T ε s * (((k * q / d : ℝ) : ℂ) ^ s) *
        (Apsi a ψ d s - ψ (q : ZMod K) * (q : ℂ) ^ (-s) * Apsi a ψ (d * q) s)) (3 / 2) :=
  (column_aux hσ0 hT hadm hq ha hk hd ψ hε).2

/-- The integrand of `column_eq_lineInt` is integrable on Re s = 3/2. -/
theorem integrable_column_integrand {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T)
    (hadm : Admissible σ T) {q : ℕ} (hq : q.Prime) {a : ℕ → ℂ} (ha : SummableCoef a) {k d : ℕ}
    (hk : 0 < k) (hd : 0 < d) {K : ℕ} (ψ : DirichletCharacter ℂ K) {ε : ℝ} (hε : |ε| = 1) :
    Integrable (fun t : ℝ => What σ T ε (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) *
        (((k * q / d : ℝ) : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) *
        (Apsi a ψ d (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) - ψ (q : ZMod K) *
          (q : ℂ) ^ (-(((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) *
          Apsi a ψ (d * q) (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I))) :=
  (column_aux hσ0 hT hadm hq ha hk hd ψ hε).1

end ZetaGap.Paper1
