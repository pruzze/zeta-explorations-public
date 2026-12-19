/-
  ZetaGap/Paper1/S4Nonprincipal.lean -- Proposition prop:nonprincipal of paper 1 (Section 4.4,
  lines 1036-1069 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`; milestone M6c):

    Suppose that L(s,ψ) ≠ 0 for Re s > 1/2 for every primitive character ψ of conductor K with
    1 < K ≤ y, and let y < q. For 0 < ε ≤ 1/16, |E_ν| ≪_{ε,P} 𝒦 y^{1+ε} q^{1/2+ε}.

  The proof (lines 1046-1068) after M6b's `column_eq_lineInt` (the N-column as a line integral
  on Re s = 3/2):
  * `column_shift_bound`: the bracket A_ν(s,ψ,d) − ψ(q)q^{−s}A_ν(s,ψ,dq) is replaced by its
    continuation (Proposition prop:Anu, S4Anu.lean), the line is moved to Re s = 1/2+2ε by
    M3b's `lineIntegral_shift` (horizontal segments → 0 because |Ŵ_±| ≤ C_W𝒦(1+|t|)^{−2},
    Theorem 3.5(ii) = M4d's `What_bound`, against the bracket's (|t|+3)^{5ε} ≤ 3(1+|t|)^{1/2}),
    and the integral there is ≤ colC 𝒦 (kq/d)^{1/2+2ε}(dqK)^{5ε};
  * `norm_decompTerm_le`: |τ(ψ̄)| = K^{1/2} (`norm_gaussSum_inv_of_primitive`, S4Kappa.lean,
    proved for composite K), |ψ̄(±q)| ≤ 1, (eq:delta) (`norm_deltaKD_le`, M6b), and
    (d,k/K)d^{−1/2} ≤ (k/K)^{1/2} (`dterm_le`); the number of primitive characters of
    conductor K summed over K ∣ k is φ(k) (`sum_primCount_le`);
  * `norm_Enu_le_of_columns`: the sum over k ≤ y and both signs with |b(k)| ≤ B_P, τ(k) ≪ k^ε
    (M5b's `exists_card_divisors_le`, S5Divisor.lean) and the exponent count
    k^{−1}·k^{1/2}(kq)^{1/2+2ε}(k²q)^{5ε}·k^ε = k^{13ε}q^{1/2+7ε} (`exponent_identity`; the
    paper writes (kq)^{12ε} there and "renames ε");
  * `propNonprincipal` (explicit exponents y^{1+13ε}q^{1/2+7ε}) and `propNonprincipal'` (the
    paper's form, any η > 0).

  Hypotheses carried by `propNonprincipal`: `LindelofBounds` (the literature input of Lemma
  lem:lindelof), the proposition's own hypothesis on the zeros of L(s,ψ) (`hGRH`), and the
  standing assumptions (σ admissible for T, q prime, y = q^θ with 2 ≤ y < q, P(0) = 0,
  q q̄ ≡ 1 (mod k) for k ≤ y, the latter as in M6b's `Enu_eq_decomp`).

  Junk values: every `lineInt` has an integrable integrand (majorant (1+|t|)^{−3/2}); the
  `tsum`s are M6b's absolutely convergent columns; d, k, K, q ≥ 1 so every real power has a
  positive base and no division by zero occurs (φ(k) ≥ 1, √K > 0).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4Mollsum
import ZetaGap.Paper1.S4ColumnMellin
import ZetaGap.Paper1.S4Decomp
import ZetaGap.Paper1.KernelLargeT
import ZetaGap.Paper1.S4Kappa
import ZetaGap.Paper1.S4Anu

open DirichletCharacter Complex MeasureTheory Filter Topology Set

namespace ZetaGap.Paper1

/-- I₀ := ∫ (1+|t|)^{−3/2} dt. -/
noncomputable def intI0 : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ))

theorem intI0_nonneg : 0 ≤ intI0 := integral_nonneg fun _ => by positivity

/-- The constant of the column bound: (2π)^{−1} · 6 · C_W · C_A · I₀. -/
noncomputable def colC (CW CA : ℝ) : ℝ := (2 * Real.pi)⁻¹ * 6 * CW * CA * intI0

/-- (|t|+3)^{5ε} ≤ 3 (1+|t|)^{1/2} for 0 ≤ 5ε ≤ 1/2. -/
theorem abs_add_three_rpow_le {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 16) (t : ℝ) :
    (|t| + 3) ^ (5 * ε) ≤ 3 * (1 + |t|) ^ (1 / 2 : ℝ) := by
  have h1 : (|t| + 3) ^ (5 * ε) ≤ (3 * (1 + |t|)) ^ (5 * ε) :=
    Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg t]) (by linarith)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
  have h2 : (3 : ℝ) ^ (5 * ε) ≤ 3 := by
    calc (3 : ℝ) ^ (5 * ε) ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 3 := Real.rpow_one 3
  have h3 : (1 + |t|) ^ (5 * ε) ≤ (1 + |t|) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by linarith)
  calc (|t| + 3) ^ (5 * ε) ≤ 3 ^ (5 * ε) * (1 + |t|) ^ (5 * ε) := h1
    _ ≤ 3 * (1 + |t|) ^ (1 / 2 : ℝ) := mul_le_mul h2 h3 (by positivity) (by norm_num)

theorem one_add_abs_half_div_sq (t : ℝ) :
    (1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|) ^ 2 = (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
  have hA : 0 < 1 + |t| := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_sub hA]; norm_num

set_option maxHeartbeats 1000000 in
-- the line shift and the strip bounds elaborate slowly
/-- **The line shift of the proof of Proposition prop:nonprincipal** (lines 1055-1058), for an
    abstract continuation: if A₁, A₂ are holomorphic on Re s > 1/2, equal to A(s,ψ,d),
    A(s,ψ,dq) on Re s > 1, and bounded by C_A(dK(|t|+3))^{5ε}, C_A(dqK(|t|+3))^{5ε} on
    σ ≥ 1/2+2ε, then with |Ŵ_±(z)| ≤ C_W 𝒦(1+|Im z|)^{−2} on 1/2 ≤ Re z ≤ 3/2 (Theorem
    3.5(ii)), the N-column is ≤ colC · 𝒦 (kq/d)^{1/2+2ε} (dqK)^{5ε}. -/
theorem column_shift_bound {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T)
    {q : ℕ} (hq : q.Prime) {a : ℕ → ℂ} (ha : SummableCoef a) {k d : ℕ} (hk : 0 < k)
    (hd : 0 < d) (hdk : d ≤ k) {K : ℕ} (hK : 1 ≤ K) (ψ : DirichletCharacter ℂ K) {sg : ℝ}
    (hsg : |sg| = 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 16) {A1 A2 : ℂ → ℂ} {CA : ℝ}
    (hCA : 0 ≤ CA)
    (hA1d : DifferentiableOn ℂ A1 {s | 1 / 2 < s.re})
    (hA2d : DifferentiableOn ℂ A2 {s | 1 / 2 < s.re})
    (hA1e : ∀ s : ℂ, 1 < s.re → A1 s = Apsi a ψ d s)
    (hA2e : ∀ s : ℂ, 1 < s.re → A2 s = Apsi a ψ (d * q) s)
    (hA1b : ∀ s : ℂ, 1 / 2 + 2 * ε ≤ s.re →
      ‖A1 s‖ ≤ CA * ((d : ℝ) * K * (|s.im| + 3)) ^ (5 * ε))
    (hA2b : ∀ s : ℂ, 1 / 2 + 2 * ε ≤ s.re →
      ‖A2 s‖ ≤ CA * (((d * q : ℕ) : ℝ) * K * (|s.im| + 3)) ^ (5 * ε))
    {CW : ℝ} (hCW : 0 ≤ CW)
    (hW : ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 3 / 2 →
      ‖What σ T sg z‖ ≤ CW * Kcal σ T / (1 + |z.im|) ^ 2) :
    ‖∑' N : ℕ, (if Nat.Coprime N q then
        a (d * N) * ψ (N : ZMod K) * W σ T sg ((d * N : ℕ) / (k * q)) else 0)‖ ≤
      colC CW CA * Kcal σ T * ((k * q / d : ℝ)) ^ (1 / 2 + 2 * ε) *
        ((d : ℝ) * q * K) ^ (5 * ε) := by
  rw [column_eq_lineInt hσ0 hT hadm hq ha hk hd ψ hsg]
  have hσ1 : σ ≤ 1 := by linarith [hadm.1]
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdk' : (d : ℝ) ≤ k := by exact_mod_cast hdk
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set x : ℝ := k * q / d with hx
  have hx1 : 1 ≤ x := by
    rw [hx, le_div_iff₀ hd', one_mul]; nlinarith
  have hx0 : 0 < x := by linarith
  set c : ℝ := 1 / 2 + 2 * ε with hc
  set H : ℂ → ℂ := fun s => What σ T sg s * ((x : ℂ) ^ s) *
    (A1 s - ψ (q : ZMod K) * (q : ℂ) ^ (-s) * A2 s) with hH
  have hline : lineInt (fun s => What σ T sg s * ((x : ℂ) ^ s) *
      (Apsi a ψ d s - ψ (q : ZMod K) * (q : ℂ) ^ (-s) * Apsi a ψ (d * q) s)) (3 / 2) =
      lineInt H (3 / 2) := by
    unfold lineInt
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun (t : ℝ) => ?_)
    have hre : 1 < (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I).re := by simp; norm_num
    simp only [hH, hA1e _ hre, hA2e _ hre]
  rw [hline]
  set Kc := Kcal σ T
  have hKc : 0 < Kc := Kcal_pos hσ0 hT.le
  set D : ℝ := ((d : ℝ) * q * K) ^ (5 * ε) with hD
  have hD0 : 0 ≤ D := by positivity
  -- the bracket
  have hbr : ∀ s : ℂ, c ≤ s.re →
      ‖A1 s - ψ (q : ZMod K) * (q : ℂ) ^ (-s) * A2 s‖ ≤
        6 * CA * D * (1 + |s.im|) ^ (1 / 2 : ℝ) := by
    intro s hs
    have h1 := hA1b s hs
    have h2 := hA2b s hs
    have hqs : ‖ψ (q : ZMod K) * (q : ℂ) ^ (-s)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hq.pos, neg_re]
      have : (q : ℝ) ^ (-s.re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1 (by linarith)
      exact mul_le_one₀ (ψ.norm_le_one _) (by positivity) this
    have hm1 : ((d : ℝ) * K * (|s.im| + 3)) ^ (5 * ε) ≤ D * (|s.im| + 3) ^ (5 * ε) := by
      rw [hD, ← Real.mul_rpow (by positivity) (by positivity)]
      apply Real.rpow_le_rpow (by positivity) _ (by linarith)
      have : (d : ℝ) * K ≤ d * q * K := by
        have := mul_le_mul_of_nonneg_left hq1 hd'.le
        nlinarith
      nlinarith [abs_nonneg s.im]
    have hm2 : (((d * q : ℕ) : ℝ) * K * (|s.im| + 3)) ^ (5 * ε) = D * (|s.im| + 3) ^ (5 * ε) := by
      rw [hD, ← Real.mul_rpow (by positivity) (by positivity)]; push_cast; ring_nf
    have h3 := abs_add_three_rpow_le hε.le hε1 s.im
    calc ‖A1 s - ψ (q : ZMod K) * (q : ℂ) ^ (-s) * A2 s‖
        ≤ ‖A1 s‖ + ‖ψ (q : ZMod K) * (q : ℂ) ^ (-s)‖ * ‖A2 s‖ := by
          rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ CA * (D * (|s.im| + 3) ^ (5 * ε)) + 1 * (CA * (D * (|s.im| + 3) ^ (5 * ε))) := by
          gcongr
          · exact h1.trans (mul_le_mul_of_nonneg_left hm1 hCA)
          · rw [← hm2]; exact h2
      _ = 2 * CA * D * (|s.im| + 3) ^ (5 * ε) := by ring
      _ ≤ 2 * CA * D * (3 * (1 + |s.im|) ^ (1 / 2 : ℝ)) := by gcongr
      _ = 6 * CA * D * (1 + |s.im|) ^ (1 / 2 : ℝ) := by ring
  -- the pointwise bound on c ≤ Re s ≤ 3/2
  have hpt : ∀ s : ℂ, c ≤ s.re → s.re ≤ 3 / 2 →
      ‖H s‖ ≤ 6 * CW * CA * Kc * D * x ^ s.re * (1 + |s.im|) ^ (-(3 / 2 : ℝ)) := by
    intro s hs1 hs2
    have hW' := hW s (by linarith) hs2
    simp only [hH, norm_mul]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hb := hbr s hs1
    have hA : 0 < 1 + |s.im| := by positivity
    calc ‖What σ T sg s‖ * x ^ s.re * ‖A1 s - ψ (q : ZMod K) * (q : ℂ) ^ (-s) * A2 s‖
        ≤ (CW * Kc / (1 + |s.im|) ^ 2) * x ^ s.re * (6 * CA * D * (1 + |s.im|) ^ (1 / 2 : ℝ)) := by
          gcongr
      _ = 6 * CW * CA * Kc * D * x ^ s.re * ((1 + |s.im|) ^ (1 / 2 : ℝ) / (1 + |s.im|) ^ 2) := by
          ring
      _ = _ := by rw [one_add_abs_half_div_sq]
  -- shift from 3/2 to c
  have hcd : c ≤ 3 / 2 := by linarith
  have hHd : DifferentiableOn ℂ H {s : ℂ | 1 / 2 < s.re} := by
    intro s hs
    simp only [Set.mem_ofPred_eq] at hs
    have h1 : DifferentiableAt ℂ (What σ T sg) s := differentiableAt_What hσ0 hσ1 hT hsg (by linarith)
    have hopen : {s : ℂ | 1 / 2 < s.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    have h2 : DifferentiableAt ℂ (fun s : ℂ => (x : ℂ) ^ s) s :=
      DifferentiableAt.const_cpow differentiableAt_id (Or.inl (by exact_mod_cast hx0.ne'))
    have h3 : DifferentiableAt ℂ (fun s : ℂ => (q : ℂ) ^ (-s)) s :=
      DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl (by exact_mod_cast hq.ne_zero))
    exact ((h1.mul h2).mul ((hA1d s hs).differentiableAt hopen |>.sub
      ((differentiableAt_const _).mul h3 |>.mul ((hA2d s hs).differentiableAt hopen)))).differentiableWithinAt
  have hUs : ∀ s : ℂ, c ≤ s.re → s.re ≤ 3 / 2 → s ∈ {s : ℂ | 1 / 2 < s.re} := fun s h1 _ => by
    show 1 / 2 < s.re; linarith
  set M : ℝ := 6 * CW * CA * Kc * D * x ^ (3 / 2 : ℝ)
  have hM : 0 ≤ M := by positivity
  have hB : ∀ u v : ℝ, c ≤ u → u ≤ 3 / 2 → ‖H (u + v * I)‖ ≤ M * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by
    intro u v hu1 hu2
    have hre : ((u : ℂ) + v * I).re = u := by simp
    have him : ((u : ℂ) + v * I).im = v := by simp
    have := hpt (u + v * I) (by rw [hre]; exact hu1) (by rw [hre]; exact hu2)
    rw [hre, him] at this
    refine this.trans ?_
    have hxu : x ^ u ≤ x ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hu2
    have : 0 ≤ (1 + |v|) ^ (-(3 / 2 : ℝ)) := by positivity
    calc 6 * CW * CA * Kc * D * x ^ u * (1 + |v|) ^ (-(3 / 2 : ℝ))
        ≤ 6 * CW * CA * Kc * D * x ^ (3 / 2 : ℝ) * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by gcongr
      _ = _ := rfl
  have htop : Tendsto (fun v => M * (1 + |v|) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_add_abs_rpow_atTop.const_mul M
  have hbot : Tendsto (fun v => M * (1 + |v|) ^ (-(3 / 2 : ℝ))) atBot (𝓝 0) := by
    simpa using tendsto_one_add_abs_rpow_atBot.const_mul M
  have hshift := lineIntegral_shift (G := H) hcd hHd hUs hB
    (integrable_one_add_abs_rpow.const_mul M) htop hbot
  have heq : lineInt H (3 / 2) = lineInt H c := by
    unfold lineInt; rw [hshift]
  rw [heq]
  -- bound on Re s = c
  have hlinec : ∀ v : ℝ, ‖H (c + v * I)‖ ≤
      6 * CW * CA * Kc * D * x ^ c * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by
    intro v
    have hre : ((c : ℂ) + v * I).re = c := by simp
    have him : ((c : ℂ) + v * I).im = v := by simp
    have := hpt (c + v * I) (by rw [hre]) (by rw [hre]; exact hcd)
    rwa [hre, him] at this
  have hint : ∫ v : ℝ, ‖H (c + v * I)‖ ≤ 6 * CW * CA * Kc * D * x ^ c * intI0 := by
    calc ∫ v : ℝ, ‖H (c + v * I)‖
        ≤ ∫ v : ℝ, 6 * CW * CA * Kc * D * x ^ c * (1 + |v|) ^ (-(3 / 2 : ℝ)) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_one_add_abs_rpow.const_mul _) (Eventually.of_forall hlinec)
      _ = 6 * CW * CA * Kc * D * x ^ c * intI0 := by rw [integral_const_mul]; rfl
  calc ‖lineInt H c‖ ≤ (2 * Real.pi)⁻¹ * ∫ v : ℝ, ‖H (c + v * I)‖ := norm_lineInt_le H c
    _ ≤ (2 * Real.pi)⁻¹ * (6 * CW * CA * Kc * D * x ^ c * intI0) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = colC CW CA * Kc * x ^ c * D := by unfold colC; ring

/-! ## The assembly over d, ψ, K, k -/

/-- The number of primitive characters modulo K (0 for K = 0). -/
noncomputable def primCount (K : ℕ) : ℝ :=
  if h : K ≠ 0 then haveI : NeZero K := ⟨h⟩;
    ((Finset.univ.filter fun ψ : DirichletCharacter ℂ K => ψ.conductor = K).card : ℝ)
  else 0

theorem primCount_nonneg (K : ℕ) : 0 ≤ primCount K := by
  unfold primCount; split_ifs <;> positivity

/-- Σ_{K∣k, K>1} #{primitive ψ mod K} ≤ φ(k) (line 1062-1064). -/
theorem sum_primCount_le {k : ℕ} (hk : 0 < k) :
    ∑ K ∈ k.divisors.filter (1 < ·), primCount K ≤ Nat.totient k := by
  rw [← sum_card_primitive hk]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun K _ _ => primCount_nonneg K

/-- The d-term: (d,k/K)/φ(k) · (kq/d)^c (dqK)^η ≤ √(k/K)/φ(k) · (kq)^c (k²q)^η for d ∣ k,
    K ∣ k, c ≥ 1/2, η ≥ 0 (lines 1061-1062: "Σ_{d∣k}(d,k/K)d^{−1/2} ≤ τ(k)(k/K)^{1/2}"). -/
theorem dterm_le {k K d q : ℕ} (hk : 0 < k) (hKk : K ∣ k) (hK0 : 0 < K) (hd : d ∈ k.divisors)
    (hq : 1 ≤ q) {c η : ℝ} (hc : 1 / 2 ≤ c) (hη : 0 ≤ η) :
    (Nat.gcd d (k / K) : ℝ) / Nat.totient k * ((k * q / d : ℝ)) ^ c * ((d : ℝ) * q * K) ^ η ≤
      Real.sqrt ((k : ℝ) / K) / Nat.totient k * ((k : ℝ) * q) ^ c * ((k : ℝ) ^ 2 * q) ^ η := by
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hdk : d ≤ k := Nat.divisor_le hd
  have hKle : K ≤ k := Nat.le_of_dvd hk hKk
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.2 hk
  set g := Nat.gcd d (k / K)
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hd0
  have hgd : (g : ℝ) ≤ d := by exact_mod_cast Nat.le_of_dvd hd0 (Nat.gcd_dvd_left _ _)
  have hkK : 0 < k / K := Nat.div_pos hKle hK0
  have hgk : (g : ℝ) ≤ (k : ℝ) / K := by
    rw [← Nat.cast_div hKk (by exact_mod_cast hK0.ne')]
    exact_mod_cast Nat.le_of_dvd hkK (Nat.gcd_dvd_right _ _)
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg0
  -- (kq/d)^c ≤ (kq)^c / √d
  have h1 : ((k * q / d : ℝ)) ^ c ≤ ((k : ℝ) * q) ^ c / Real.sqrt d := by
    rw [Real.div_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hd' hc
  -- g/√d ≤ √(k/K)
  have h2 : (g : ℝ) / Real.sqrt d ≤ Real.sqrt ((k : ℝ) / K) := by
    have hsd : Real.sqrt g ≤ Real.sqrt d := Real.sqrt_le_sqrt hgd
    have hsg : 0 < Real.sqrt g := Real.sqrt_pos.2 hg'
    calc (g : ℝ) / Real.sqrt d ≤ g / Real.sqrt g := div_le_div_of_nonneg_left hg'.le hsg hsd
      _ = Real.sqrt g := by rw [div_eq_iff hsg.ne', Real.mul_self_sqrt hg'.le]
      _ ≤ Real.sqrt ((k : ℝ) / K) := Real.sqrt_le_sqrt hgk
  -- (dqK)^η ≤ (k²q)^η
  have h3 : ((d : ℝ) * q * K) ^ η ≤ ((k : ℝ) ^ 2 * q) ^ η := by
    apply Real.rpow_le_rpow (by positivity) _ hη
    have : (d : ℝ) ≤ k := by exact_mod_cast hdk
    have : (K : ℝ) ≤ k := by exact_mod_cast hKle
    have : (0 : ℝ) ≤ q := by positivity
    calc (d : ℝ) * q * K ≤ k * q * k := by gcongr
      _ = (k : ℝ) ^ 2 * q := by ring
  calc (g : ℝ) / Nat.totient k * ((k * q / d : ℝ)) ^ c * ((d : ℝ) * q * K) ^ η
      ≤ (g : ℝ) / Nat.totient k * (((k : ℝ) * q) ^ c / Real.sqrt d) * ((k : ℝ) ^ 2 * q) ^ η := by
        gcongr
    _ = (g : ℝ) / Real.sqrt d / Nat.totient k * ((k : ℝ) * q) ^ c * ((k : ℝ) ^ 2 * q) ^ η := by
        ring
    _ ≤ Real.sqrt ((k : ℝ) / K) / Nat.totient k * ((k : ℝ) * q) ^ c * ((k : ℝ) ^ 2 * q) ^ η := by
        gcongr

/-- **The K-term of (eq:decomp) bounded** (lines 1059-1066): if every column (ψ primitive modulo
    K, d ∣ k) is ≤ M (kq/d)^c (dqK)^η, then |decompTerm| ≤ #prim(K) τ(k) √k/φ(k) · M (kq)^c
    (k²q)^η, using |τ(ψ̄)| = K^{1/2}, |ψ̄(±q)| ≤ 1 and (eq:delta). -/
theorem norm_decompTerm_le {σ T : ℝ} {q : ℕ} (hq : 1 ≤ q) (a : ℕ → ℂ) {k : ℕ} (hk : 0 < k)
    {K : ℕ} (hK : K ∈ k.divisors) (ε : ℤ) {M c η : ℝ} (hM : 0 ≤ M) (hc : 1 / 2 ≤ c)
    (hη : 0 ≤ η)
    (hcol : ∀ [NeZero K] (ψ : DirichletCharacter ℂ K), ψ.conductor = K → ∀ d ∈ k.divisors,
      ‖∑' N : ℕ, (if Nat.Coprime N q then
        a (d * N) * ψ (N : ZMod K) * W σ T (ε : ℝ) ((d * N : ℕ) / (k * q)) else 0)‖ ≤
        M * ((k * q / d : ℝ)) ^ c * ((d : ℝ) * q * K) ^ η) :
    ‖decompTerm σ T q a k ε K‖ ≤ primCount K * (k.divisors.card : ℝ) * Real.sqrt k /
      Nat.totient k * M * ((k : ℝ) * q) ^ c * ((k : ℝ) ^ 2 * q) ^ η := by
  have hK0 : 0 < K := Nat.pos_of_mem_divisors hK
  have hKk : K ∣ k := Nat.dvd_of_mem_divisors hK
  have hφ : (0 : ℝ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.2 hk
  unfold decompTerm primCount
  rw [dite_eq_left hK0.ne', dite_eq_left hK0.ne']
  have : NeZero K := ⟨hK0.ne'⟩
  set R : ℝ := Real.sqrt ((k : ℝ) / K) / Nat.totient k * ((k : ℝ) * q) ^ c *
    ((k : ℝ) ^ 2 * q) ^ η with hR
  have hR0 : 0 ≤ R := by positivity
  refine (norm_sum_le _ _).trans ?_
  have hψ : ∀ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ K => ψ.conductor = K),
      ‖gaussSum ψ⁻¹ ZMod.stdAddChar * ψ⁻¹ ((ε * q : ℤ) : ZMod K) *
        ∑ d ∈ k.divisors, deltaKD K k d ψ *
          ∑' N : ℕ, (if Nat.Coprime N q then
            a (d * N) * ψ (N : ZMod K) * W σ T (ε : ℝ) ((d * N : ℕ) / (k * q)) else 0)‖ ≤
        Real.sqrt K * ((k.divisors.card : ℝ) * (M * R)) := by
    intro ψ hψ
    have hcond : ψ.conductor = K := (Finset.mem_filter.1 hψ).2
    rw [norm_mul, norm_mul, norm_gaussSum_inv_of_primitive hcond]
    have h1 : ‖ψ⁻¹ ((ε * q : ℤ) : ZMod K)‖ ≤ 1 := ψ⁻¹.norm_le_one _
    have h2 : ‖∑ d ∈ k.divisors, deltaKD K k d ψ *
          ∑' N : ℕ, (if Nat.Coprime N q then
            a (d * N) * ψ (N : ZMod K) * W σ T (ε : ℝ) ((d * N : ℕ) / (k * q)) else 0)‖ ≤
        (k.divisors.card : ℝ) * (M * R) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ d ∈ k.divisors, ‖deltaKD K k d ψ *
            ∑' N : ℕ, (if Nat.Coprime N q then
              a (d * N) * ψ (N : ZMod K) * W σ T (ε : ℝ) ((d * N : ℕ) / (k * q)) else 0)‖
          ≤ ∑ _d ∈ k.divisors, M * R := by
            refine Finset.sum_le_sum fun d hd => ?_
            rw [norm_mul]
            have hδ := norm_deltaKD_le k d ψ
            have hcl := hcol ψ hcond d hd
            have hdt := dterm_le hk hKk hK0 hd hq hc hη
            calc ‖deltaKD K k d ψ‖ * ‖∑' N : ℕ, (if Nat.Coprime N q then
                  a (d * N) * ψ (N : ZMod K) * W σ T (ε : ℝ) ((d * N : ℕ) / (k * q)) else 0)‖
                ≤ ((Nat.gcd d (k / K) : ℝ) / Nat.totient k) *
                    (M * ((k * q / d : ℝ)) ^ c * ((d : ℝ) * q * K) ^ η) :=
                  mul_le_mul hδ hcl (norm_nonneg _) (by positivity)
              _ = M * ((Nat.gcd d (k / K) : ℝ) / Nat.totient k * ((k * q / d : ℝ)) ^ c *
                    ((d : ℝ) * q * K) ^ η) := by ring
              _ ≤ M * R := mul_le_mul_of_nonneg_left hdt hM
        _ = (k.divisors.card : ℝ) * (M * R) := by rw [Finset.sum_const, nsmul_eq_mul]
    calc Real.sqrt K * ‖ψ⁻¹ ((ε * q : ℤ) : ZMod K)‖ * ‖∑ d ∈ k.divisors, deltaKD K k d ψ *
          ∑' N : ℕ, (if Nat.Coprime N q then
            a (d * N) * ψ (N : ZMod K) * W σ T (ε : ℝ) ((d * N : ℕ) / (k * q)) else 0)‖
        ≤ Real.sqrt K * 1 * ((k.divisors.card : ℝ) * (M * R)) := by gcongr
      _ = _ := by ring
  calc ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ K => ψ.conductor = K),
        ‖gaussSum ψ⁻¹ ZMod.stdAddChar * ψ⁻¹ ((ε * q : ℤ) : ZMod K) *
          ∑ d ∈ k.divisors, deltaKD K k d ψ *
            ∑' N : ℕ, (if Nat.Coprime N q then
              a (d * N) * ψ (N : ZMod K) * W σ T (ε : ℝ) ((d * N : ℕ) / (k * q)) else 0)‖
      ≤ ∑ _ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ K => ψ.conductor = K),
          Real.sqrt K * ((k.divisors.card : ℝ) * (M * R)) := Finset.sum_le_sum hψ
    _ = ((Finset.univ.filter fun ψ : DirichletCharacter ℂ K => ψ.conductor = K).card : ℝ) *
          (Real.sqrt K * ((k.divisors.card : ℝ) * (M * R))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((Finset.univ.filter fun ψ : DirichletCharacter ℂ K => ψ.conductor = K).card : ℝ) *
          (k.divisors.card : ℝ) * Real.sqrt k / Nat.totient k * M * ((k : ℝ) * q) ^ c *
            ((k : ℝ) ^ 2 * q) ^ η := by
        have hsq : Real.sqrt K * Real.sqrt ((k : ℝ) / K) = Real.sqrt k := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg K), mul_div_cancel₀ _
            (by exact_mod_cast hK0.ne' : (K : ℝ) ≠ 0)]
        rw [hR, ← hsq]
        ring

/-- The exponent count of line 1066: k^ε · k^{−1} · √k · (kq)^{1/2+2ε} · (k²q)^{5ε}
    = k^{13ε} q^{1/2+7ε}. -/
theorem exponent_identity {k q : ℝ} (hk : 0 < k) (hq : 0 < q) (ε : ℝ) :
    k ^ ε * k⁻¹ * Real.sqrt k * (k * q) ^ (1 / 2 + 2 * ε) * (k ^ 2 * q) ^ (5 * ε) =
      k ^ (13 * ε) * q ^ (1 / 2 + 7 * ε) := by
  rw [Real.mul_rpow hk.le hq.le, Real.mul_rpow (by positivity) hq.le, Real.sqrt_eq_rpow,
    ← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hk.le]
  have e1 : k ^ ε * k ^ (-1 : ℝ) * k ^ (1 / 2 : ℝ) * (k ^ (1 / 2 + 2 * ε) * q ^ (1 / 2 + 2 * ε)) *
      (k ^ (((2 : ℕ) : ℝ) * (5 * ε)) * q ^ (5 * ε)) =
      (k ^ ε * k ^ (-1 : ℝ) * k ^ (1 / 2 : ℝ) * k ^ (1 / 2 + 2 * ε) *
        k ^ (((2 : ℕ) : ℝ) * (5 * ε))) * (q ^ (1 / 2 + 2 * ε) * q ^ (5 * ε)) := by ring
  rw [e1, ← Real.rpow_add hk, ← Real.rpow_add hk, ← Real.rpow_add hk, ← Real.rpow_add hk,
    ← Real.rpow_add hq]
  congr 1 <;> congr 1 <;> push_cast <;> ring

/-- **The assembly of Proposition prop:nonprincipal** (lines 1059-1068), for a general
    coefficient a: if every column (squarefree k ≤ y, K ∣ k with K > 1, ψ primitive modulo K,
    d ∣ k, each sign) is ≤ M (kq/d)^{1/2+2ε} (dqK)^{5ε}, and τ(k) ≤ C_τ k^ε, then
    |E| ≤ 2 B_P M C_τ y^{1+13ε} q^{1/2+7ε}, B_P = Σ|p_i| ≥ |b(k)|. -/
theorem norm_Enu_le_of_columns {σ T : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hT : 0 < T) (θ : ℝ)
    (P : Polynomial ℝ) {q : ℕ} [NeZero q] (hq : q.Prime) (hy : ylen θ q < q) {a : ℕ → ℂ}
    (ha : SummableCoef a) (qb : ℕ → ℤ)
    (hqb : ∀ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, (q : ℤ) * qb k ≡ 1 [ZMOD k])
    {ε M Cτ : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hCτ : 0 ≤ Cτ)
    (hτ : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ Cτ * (k : ℝ) ^ ε)
    (hcol : ∀ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, Squarefree k → ∀ K ∈ k.divisors, 1 < K →
      ∀ sg : ℤ, (sg = 1 ∨ sg = -1) → ∀ [NeZero K] (ψ : DirichletCharacter ℂ K),
      ψ.conductor = K → ∀ d ∈ k.divisors,
      ‖∑' N : ℕ, (if Nat.Coprime N q then
        a (d * N) * ψ (N : ZMod K) * W σ T (sg : ℝ) ((d * N : ℕ) / (k * q)) else 0)‖ ≤
        M * ((k * q / d : ℝ)) ^ (1 / 2 + 2 * ε) * ((d : ℝ) * q * K) ^ (5 * ε)) :
    ‖Enu θ P q σ T a qb‖ ≤
      2 * Pbound P * M * Cτ * ylen θ q ^ (1 + 13 * ε) * (q : ℝ) ^ (1 / 2 + 7 * ε) := by
  rw [Enu_eq_decomp hσ0 hσ1 hT θ P hq hy ha qb hqb]
  set y := ylen θ q with hydef
  have hy0 : 0 ≤ y := by rw [hydef]; unfold ylen; positivity
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hPb := Pbound_nonneg P
  set Z : ℝ := 2 * Pbound P * M * Cτ * y ^ (13 * ε) * (q : ℝ) ^ (1 / 2 + 7 * ε) with hZ
  have hterm : ∀ k ∈ Finset.Icc 1 ⌊y⌋₊,
      ‖(bcoef θ P q k : ℂ) / k * (if Squarefree k then
        (∑ K ∈ k.divisors.filter (1 < ·), decompTerm σ T q a k 1 K) +
        (∑ K ∈ k.divisors.filter (1 < ·), decompTerm σ T q a k (-1) K) else 0)‖ ≤ Z := by
    intro k hk
    obtain ⟨hk1, hky⟩ := Finset.mem_Icc.1 hk
    have hk0 : 0 < k := hk1
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
    have hky' : (k : ℝ) ≤ y := (Nat.le_floor_iff hy0).1 hky
    have hφ : (0 : ℝ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.2 hk0
    split_ifs with hsq
    swap
    · rw [mul_zero, norm_zero]; rw [hZ]; positivity
    set V : ℝ := (k.divisors.card : ℝ) * Real.sqrt k / Nat.totient k * M *
      ((k : ℝ) * q) ^ (1 / 2 + 2 * ε) * ((k : ℝ) ^ 2 * q) ^ (5 * ε) with hV
    have hV0 : 0 ≤ V := by positivity
    have hsign : ∀ sg : ℤ, (sg = 1 ∨ sg = -1) →
        ‖∑ K ∈ k.divisors.filter (1 < ·), decompTerm σ T q a k sg K‖ ≤ Nat.totient k * V := by
      intro sg hsg
      refine (norm_sum_le _ _).trans ?_
      calc ∑ K ∈ k.divisors.filter (1 < ·), ‖decompTerm σ T q a k sg K‖
          ≤ ∑ K ∈ k.divisors.filter (1 < ·), primCount K * V := by
            refine Finset.sum_le_sum fun K hK => ?_
            obtain ⟨hKd, hK1⟩ := Finset.mem_filter.1 hK
            have := norm_decompTerm_le (σ := σ) (T := T) hq1 a hk0 hKd sg hM
              (c := 1 / 2 + 2 * ε) (η := 5 * ε) (by linarith) (by linarith)
              (fun ψ hψ d hd => hcol k hk hsq K hKd hK1 sg hsg ψ hψ d hd)
            calc ‖decompTerm σ T q a k sg K‖ ≤ primCount K * (k.divisors.card : ℝ) *
                  Real.sqrt k / Nat.totient k * M * ((k : ℝ) * q) ^ (1 / 2 + 2 * ε) *
                  ((k : ℝ) ^ 2 * q) ^ (5 * ε) := this
              _ = primCount K * V := by rw [hV]; ring
        _ = (∑ K ∈ k.divisors.filter (1 < ·), primCount K) * V := by rw [Finset.sum_mul]
        _ ≤ Nat.totient k * V := mul_le_mul_of_nonneg_right (sum_primCount_le hk0) hV0
    have hb : ‖(bcoef θ P q k : ℂ) / k‖ ≤ Pbound P / k := by
      rw [norm_div, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]
      exact div_le_div_of_nonneg_right (abs_bcoef_le θ P q k) hk'.le
    have hτk := hτ k hk1
    have hexp := exponent_identity hk' hq' ε
    have hk13 : (k : ℝ) ^ (13 * ε) ≤ y ^ (13 * ε) :=
      Real.rpow_le_rpow hk'.le hky' (by linarith)
    rw [norm_mul]
    calc ‖(bcoef θ P q k : ℂ) / k‖ * ‖(∑ K ∈ k.divisors.filter (1 < ·), decompTerm σ T q a k 1 K) +
          (∑ K ∈ k.divisors.filter (1 < ·), decompTerm σ T q a k (-1) K)‖
        ≤ Pbound P / k * (Nat.totient k * V + Nat.totient k * V) :=
          mul_le_mul hb ((norm_add_le _ _).trans (add_le_add (hsign 1 (Or.inl rfl))
            (hsign (-1) (Or.inr rfl)))) (norm_nonneg _) (by positivity)
      _ = 2 * Pbound P * M * (k.divisors.card : ℝ) * ((k : ℝ)⁻¹ * Real.sqrt k *
            ((k : ℝ) * q) ^ (1 / 2 + 2 * ε) * ((k : ℝ) ^ 2 * q) ^ (5 * ε)) := by
          rw [hV]; field_simp; ring
      _ ≤ 2 * Pbound P * M * (Cτ * (k : ℝ) ^ ε) * ((k : ℝ)⁻¹ * Real.sqrt k *
            ((k : ℝ) * q) ^ (1 / 2 + 2 * ε) * ((k : ℝ) ^ 2 * q) ^ (5 * ε)) := by gcongr
      _ = 2 * Pbound P * M * Cτ * ((k : ℝ) ^ ε * (k : ℝ)⁻¹ * Real.sqrt k *
            ((k : ℝ) * q) ^ (1 / 2 + 2 * ε) * ((k : ℝ) ^ 2 * q) ^ (5 * ε)) := by ring
      _ = 2 * Pbound P * M * Cτ * ((k : ℝ) ^ (13 * ε) * (q : ℝ) ^ (1 / 2 + 7 * ε)) := by
          rw [hexp]
      _ ≤ 2 * Pbound P * M * Cτ * (y ^ (13 * ε) * (q : ℝ) ^ (1 / 2 + 7 * ε)) := by gcongr
      _ = Z := by rw [hZ]; ring
  have hqq : ‖((q : ℂ) - 1) / q‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, div_le_one hq']
    have : ((q : ℂ) - 1) = (((q - 1 : ℕ) : ℝ) : ℂ) := by
      push_cast [Nat.cast_sub hq1]; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.sub_le q 1
  rw [norm_mul]
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  have hcard : ((Finset.Icc 1 ⌊y⌋₊).card : ℝ) ≤ y := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le hy0
  calc ‖((q : ℂ) - 1) / q‖ * ‖∑ k ∈ Finset.Icc 1 ⌊y⌋₊, (bcoef θ P q k : ℂ) / k *
        (if Squarefree k then
          (∑ K ∈ k.divisors.filter (1 < ·), decompTerm σ T q a k 1 K) +
          (∑ K ∈ k.divisors.filter (1 < ·), decompTerm σ T q a k (-1) K) else 0)‖
      ≤ 1 * ∑ _k ∈ Finset.Icc 1 ⌊y⌋₊, Z :=
        mul_le_mul hqq ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)) (norm_nonneg _)
          zero_le_one
    _ = ((Finset.Icc 1 ⌊y⌋₊).card : ℝ) * Z := by rw [one_mul, Finset.sum_const, nsmul_eq_mul]
    _ ≤ y * Z := mul_le_mul_of_nonneg_right hcard hZ0
    _ = 2 * Pbound P * M * Cτ * y ^ (1 + 13 * ε) * (q : ℝ) ^ (1 / 2 + 7 * ε) := by
        rw [hZ]
        rcases hy0.lt_or_eq with hpos | hzero
        · rw [Real.rpow_add hpos, Real.rpow_one]; ring
        · rw [← hzero, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]; ring

/-! ## Proposition prop:nonprincipal -/

/-- Proposition prop:nonprincipal for a coefficient a with an abstract continuation `Ac` of
    A(s,ψ,d) satisfying the conclusions of Proposition prop:Anu with constant C_A. -/
theorem nonprincipal_general {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 16) {CA CW Cτ : ℝ}
    (hCA : 0 ≤ CA) (hCW : 0 ≤ CW) (hCτ : 0 ≤ Cτ)
    (hWb : ∀ (σ T : ℝ), 0 < σ → 0 < T → Admissible σ T → ∀ (sg : ℝ), |sg| = 1 → ∀ z : ℂ,
      1 / 2 ≤ z.re → z.re ≤ 3 / 2 → ‖What σ T sg z‖ ≤ CW * Kcal σ T / (1 + |z.im|) ^ 2)
    (hτ : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) ≤ Cτ * (k : ℝ) ^ ε)
    {σ T : ℝ} (hσ0 : 0 < σ) (hT : 0 < T) (hadm : Admissible σ T) (θ : ℝ) (P : Polynomial ℝ)
    {q : ℕ} [NeZero q] (hq : q.Prime) (hy : ylen θ q < q) {a : ℕ → ℂ} (ha : SummableCoef a)
    (Ac : ∀ (K : ℕ) [NeZero K], DirichletCharacter ℂ K → ℕ → ℂ → ℂ)
    (hAc : ∀ (K : ℕ) [NeZero K] (ψ : DirichletCharacter ℂ K), 2 ≤ K → ψ ≠ 1 →
      (∀ s : ℂ, 1 / 2 < s.re → LFunction ψ s ≠ 0) → ∀ d : ℕ, 1 ≤ d →
      DifferentiableOn ℂ (Ac K ψ d) {s | 1 / 2 < s.re} ∧
      (∀ s : ℂ, 1 < s.re → Ac K ψ d s = Apsi a ψ d s) ∧
      (∀ s : ℂ, 1 / 2 + 2 * ε ≤ s.re →
        ‖Ac K ψ d s‖ ≤ CA * ((d : ℝ) * K * (|s.im| + 3)) ^ (5 * ε)))
    (hGRH : ∀ (K : ℕ) [NeZero K] (ψ : DirichletCharacter ℂ K), ψ.conductor = K → 1 < K →
      (K : ℝ) ≤ ylen θ q → ∀ s : ℂ, 1 / 2 < s.re → LFunction ψ s ≠ 0)
    (qb : ℕ → ℤ) (hqb : ∀ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, (q : ℤ) * qb k ≡ 1 [ZMOD k]) :
    ‖Enu θ P q σ T a qb‖ ≤ 2 * Pbound P * colC CW CA * Cτ * Kcal σ T *
      ylen θ q ^ (1 + 13 * ε) * (q : ℝ) ^ (1 / 2 + 7 * ε) := by
  have hσ1 : σ ≤ 1 := by linarith [hadm.1]
  have hy0 : 0 ≤ ylen θ q := by unfold ylen; positivity
  have hcolC : 0 ≤ colC CW CA := by
    unfold colC; have := intI0_nonneg; positivity
  have hM : 0 ≤ colC CW CA * Kcal σ T := mul_nonneg hcolC (Kcal_pos hσ0 hT.le).le
  have h := norm_Enu_le_of_columns hσ0 hσ1 hT θ P hq hy ha qb hqb hε hM hCτ hτ ?_
  · calc ‖Enu θ P q σ T a qb‖ ≤ 2 * Pbound P * (colC CW CA * Kcal σ T) * Cτ *
          ylen θ q ^ (1 + 13 * ε) * (q : ℝ) ^ (1 / 2 + 7 * ε) := h
      _ = _ := by ring
  intro k hk hsq K hKd hK1 sg hsg _ ψ hψ d hd
  obtain ⟨hk1, hky⟩ := Finset.mem_Icc.1 hk
  have hk0 : 0 < k := hk1
  have hKk : K ≤ k := Nat.divisor_le hKd
  have hKy : (K : ℝ) ≤ ylen θ q :=
    le_trans (by exact_mod_cast hKk) ((Nat.le_floor_iff hy0).1 hky)
  have hnz := hGRH K ψ hψ hK1 hKy
  have hψ1 : ψ ≠ 1 := by
    rintro rfl; rw [DirichletCharacter.conductor_one] at hψ; omega
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hdq : 1 ≤ d * q := Nat.mul_pos hd0 hq.pos
  obtain ⟨hA1d, hA1e, hA1b⟩ := hAc K ψ hK1 hψ1 hnz d hd0
  obtain ⟨hA2d, hA2e, hA2b⟩ := hAc K ψ hK1 hψ1 hnz (d * q) hdq
  have hsg' : |(sg : ℝ)| = 1 := by rcases hsg with rfl | rfl <;> simp
  have := column_shift_bound hσ0 hT hadm hq ha hk0 hd0 (Nat.divisor_le hd) (by omega) ψ hsg' hε
    hε1 hCA hA1d hA2d hA1e hA2e hA1b hA2b hCW (hWb σ T hσ0 hT hadm _ hsg')
  calc _ ≤ colC CW CA * Kcal σ T * ((k * q / d : ℝ)) ^ (1 / 2 + 2 * ε) *
        ((d : ℝ) * q * K) ^ (5 * ε) := this
    _ = _ := rfl

/-- **Proposition prop:nonprincipal** (lines 1036-1044), with explicit exponents: for
    0 < ε ≤ 1/16 there is C(ε,P) such that for σ admissible for T, q prime, 2 ≤ y = q^θ < q,
    and q̄ with q q̄ ≡ 1 (mod k) for k ≤ y, if L(s,ψ) ≠ 0 on Re s > 1/2 for every primitive ψ
    of conductor 1 < K ≤ y, then
      |E_ν| ≤ C 𝒦 y^{1+13ε} q^{1/2+7ε}   (ν = 1, 2).
    Hypotheses carried: `LindelofBounds` (Lemma lem:lindelof, Titchmarsh §14.2 for L(s,ψ)) and
    the GRH-type hypothesis of the proposition (`hGRH`); P(0) = 0. The paper's statement
    |E_ν| ≪ 𝒦 y^{1+ε}q^{1/2+ε} after renaming ε is `propNonprincipal'`. -/
theorem propNonprincipal (hL : LindelofBounds) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 16)
    {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ T : ℝ), 0 < σ → 0 < T → Admissible σ T → ∀ (θ : ℝ) (q : ℕ)
      [NeZero q], q.Prime → 2 ≤ ylen θ q → ylen θ q < q →
      (∀ (K : ℕ) [NeZero K] (ψ : DirichletCharacter ℂ K), ψ.conductor = K → 1 < K →
        (K : ℝ) ≤ ylen θ q → ∀ s : ℂ, 1 / 2 < s.re → LFunction ψ s ≠ 0) →
      ∀ qb : ℕ → ℤ, (∀ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, (q : ℤ) * qb k ≡ 1 [ZMOD k]) →
        ‖Enu θ P q σ T (cplxAF a1) qb‖ ≤
          C * Kcal σ T * ylen θ q ^ (1 + 13 * ε) * (q : ℝ) ^ (1 / 2 + 7 * ε) ∧
        ‖Enu θ P q σ T (cplxAF (a2 θ P q)) qb‖ ≤
          C * Kcal σ T * ylen θ q ^ (1 + 13 * ε) * (q : ℝ) ^ (1 / 2 + 7 * ε) := by
  obtain ⟨CA, hCA, hA⟩ := propAnu hL hε hε1 hP0
  obtain ⟨CW, hCW, hW⟩ := What_bound
  obtain ⟨Cτ, hCτ1, hτ⟩ := exists_card_divisors_le ε hε
  have hcolC : 0 ≤ colC CW CA := by
    unfold colC; have := intI0_nonneg; positivity
  refine ⟨2 * Pbound P * colC CW CA * Cτ, by have := Pbound_nonneg P; positivity, ?_⟩
  intro σ T hσ0 hT hadm θ q _ hq hy2 hy hGRH qb hqb
  constructor
  · have := nonprincipal_general hε hε1 hCA hCW (by linarith) hW hτ hσ0 hT hadm θ P hq hy
      summableCoef_a1 (fun K _ ψ d => A1cont ψ d)
      (fun K _ ψ hK hψ hnz d hd => ⟨differentiableOn_A1cont hψ hnz d,
        fun s hs => A1cont_eq ψ hd hs,
        fun s hs => (hA θ q hy2 K ψ hK hψ hnz d hd s hs).1⟩) hGRH qb hqb
    calc _ ≤ _ := this
      _ = _ := by ring
  · have := nonprincipal_general hε hε1 hCA hCW (by linarith) hW hτ hσ0 hT hadm θ P hq hy
      (summableCoef_a2 θ P q) (fun K _ ψ d => A2cont θ P q ψ d)
      (fun K _ ψ hK hψ hnz d hd => ⟨differentiableOn_A2cont θ P q hψ hnz d,
        fun s hs => A2cont_eq θ P q ψ hd hs,
        fun s hs => (hA θ q hy2 K ψ hK hψ hnz d hd s hs).2⟩) hGRH qb hqb
    calc _ ≤ _ := this
      _ = _ := by ring

/-- **Proposition prop:nonprincipal** in the paper's form (lines 1040-1044, "rename ε"): for
    every η > 0 there is C(η,P) with |E_ν| ≤ C 𝒦 y^{1+η} q^{1/2+η}, under the hypotheses of
    `propNonprincipal`. -/
theorem propNonprincipal' (hL : LindelofBounds) {η : ℝ} (hη : 0 < η) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ T : ℝ), 0 < σ → 0 < T → Admissible σ T → ∀ (θ : ℝ) (q : ℕ)
      [NeZero q], q.Prime → 2 ≤ ylen θ q → ylen θ q < q →
      (∀ (K : ℕ) [NeZero K] (ψ : DirichletCharacter ℂ K), ψ.conductor = K → 1 < K →
        (K : ℝ) ≤ ylen θ q → ∀ s : ℂ, 1 / 2 < s.re → LFunction ψ s ≠ 0) →
      ∀ qb : ℕ → ℤ, (∀ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, (q : ℤ) * qb k ≡ 1 [ZMOD k]) →
        ‖Enu θ P q σ T (cplxAF a1) qb‖ ≤
          C * Kcal σ T * ylen θ q ^ (1 + η) * (q : ℝ) ^ (1 / 2 + η) ∧
        ‖Enu θ P q σ T (cplxAF (a2 θ P q)) qb‖ ≤
          C * Kcal σ T * ylen θ q ^ (1 + η) * (q : ℝ) ^ (1 / 2 + η) := by
  set ε : ℝ := min (η / 13) (1 / 16) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε1 : ε ≤ 1 / 16 := min_le_right _ _
  have hε13 : 13 * ε ≤ η := by have := min_le_left (η / 13) (1 / 16); linarith
  obtain ⟨C, hC, h⟩ := propNonprincipal hL hε hε1 hP0
  refine ⟨C, hC, ?_⟩
  intro σ T hσ0 hT hadm θ q _ hq hy2 hy hGRH qb hqb
  obtain ⟨h1, h2⟩ := h σ T hσ0 hT hadm θ q hq hy2 hy hGRH qb hqb
  have hK := (Kcal_pos hσ0 hT.le).le
  have hy1 : 1 ≤ ylen θ q := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
  have e1 : ylen θ q ^ (1 + 13 * ε) ≤ ylen θ q ^ (1 + η) :=
    Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
  have e2 : (q : ℝ) ^ (1 / 2 + 7 * ε) ≤ (q : ℝ) ^ (1 / 2 + η) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have hmono : C * Kcal σ T * ylen θ q ^ (1 + 13 * ε) * (q : ℝ) ^ (1 / 2 + 7 * ε) ≤
      C * Kcal σ T * ylen θ q ^ (1 + η) * (q : ℝ) ^ (1 / 2 + η) := by
    have : 0 ≤ ylen θ q ^ (1 + 13 * ε) := by positivity
    gcongr
  exact ⟨h1.trans hmono, h2.trans hmono⟩

end ZetaGap.Paper1
