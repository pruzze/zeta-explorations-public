/-
  ZetaGap/Paper1/S5SsumEuler.lean -- the Euler product A of Lemma lem:Ssum of paper 1
  (milestone M5e), lines 1581-1588 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`.

  With a = 1+ξ+z, b = 1+η+w, c = 1+ξ+η and s = 1+z+w (so c − a − b = −s), the d-th term of
  the series `Hser` (S5SsumADefs.lean) is a multiplicative function of d which vanishes off
  the squarefree integers and equals p^{−s} λ_p at a prime p, where
  λ_p = (1 − p^{−c})/((1 − p^{−a})(1 − p^{−b})) (J_c(p) = p^c − 1, E_p(a) = 1 − p^{−a}).
  For ‖ξ‖, ‖η‖ ≤ 1/8 and Re z, Re w ≥ 1 the terms are O(d^{−5/2}) (divisor bound), so the
  Euler product (Mathlib `EulerProduct.eulerProduct_hasProd`) gives
  H = ∏_p (1 + p^{−s}λ_p); multiplying by the Euler product of ζ(s)
  (`riemannZeta_eulerProduct_hasProd`) term by term gives

      H(ξ,η,z,w) = ζ(1+z+w) A(ξ,η,z,w),   A = ∏_p (1 + p^{−s}λ_p)(1 − p^{−s})

  (`Hser_eq_zeta_mul_Afun`). Everything here is unconditional.

  The analytic properties of A (`aprops_Afun : AProps Afun`): on `AOpen` (with ‖ξ‖,‖η‖ ≤ 1/8)
  all of Re a, Re b, Re c, Re s are ≥ 9/16, and the identity
  Aloc p − 1 = (W(X + Y − XY − C) − W²(1 − C))/((1 − X)(1 − Y)), X = p^{−a}, Y = p^{−b},
  C = p^{−c}, W = p^{−s}, gives |Aloc p − 1| ≤ 96 p^{−9/8} (`norm_Aloc_sub_one_le_sea`),
  summable over the primes and uniform on `AOpen`. The product then converges locally
  uniformly (Mathlib `Summable.hasProdLocallyUniformlyOn_one_add`), which gives holomorphy in
  z and in w (`TendstoLocallyUniformlyOn.differentiableOn`) and joint continuity in (z,w);
  |A| ≤ exp(Σ_p 96 p^{−9/8}) on `AOpen` ⊇ `AClosed`. For the Lipschitz bound at 0
  (A(0,0,0,0) = 1, every local factor being 1 there), the function
  t ↦ A(tξ, tη, tz, tw) is holomorphic and bounded on the disc |t| < 1/(8m),
  m = max(‖ξ‖,‖η‖,‖z‖,‖w‖), and the Schwarz lemma
  (`Complex.dist_le_div_mul_dist_of_mapsTo_ball`) at t = 1 gives |A − 1| ≤ 8(B+1) m.
-/
import ZetaGap.Paper1.S5SsumADefs

open Complex

namespace ZetaGap.Paper1

/-! ## The local factors: |Aloc p − 1| ≤ 96 p^{−9/8} on `AOpen` -/

/-- The algebraic core of the local bound. -/
theorem norm_alg_sub_one_le_sea {X Y C W : ℂ} {r : ℝ} (hr1 : r ≤ 1)
    (hX : ‖X‖ ≤ r) (hY : ‖Y‖ ≤ r) (hC : ‖C‖ ≤ r) (hW : ‖W‖ ≤ r)
    (hX1 : 1 / 4 ≤ ‖1 - X‖) (hY1 : 1 / 4 ≤ ‖1 - Y‖) :
    ‖(1 + W * ((1 - C) / ((1 - X) * (1 - Y)))) * (1 - W) - 1‖ ≤ 96 * r ^ 2 := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hX
  have hX0 : 1 - X ≠ 0 := fun h => by rw [h, norm_zero] at hX1; norm_num at hX1
  have hY0 : 1 - Y ≠ 0 := fun h => by rw [h, norm_zero] at hY1; norm_num at hY1
  have hid : (1 + W * ((1 - C) / ((1 - X) * (1 - Y)))) * (1 - W) - 1 =
      (W * (X + Y - X * Y - C) - W ^ 2 * (1 - C)) / ((1 - X) * (1 - Y)) := by
    field_simp
    ring
  rw [hid, norm_div, norm_mul, div_le_iff₀ (by positivity)]
  have hnum : ‖W * (X + Y - X * Y - C) - W ^ 2 * (1 - C)‖ ≤ 6 * r ^ 2 := by
    have h1 : ‖X + Y - X * Y - C‖ ≤ 4 * r := by
      have : ‖X * Y‖ ≤ r := by
        rw [norm_mul]
        calc ‖X‖ * ‖Y‖ ≤ r * 1 := mul_le_mul hX (hY.trans hr1) (norm_nonneg _) hr0
          _ = r := mul_one r
      calc ‖X + Y - X * Y - C‖ ≤ ‖X‖ + ‖Y‖ + ‖X * Y‖ + ‖C‖ := by
            refine (norm_sub_le _ _).trans ?_
            gcongr
            refine (norm_sub_le _ _).trans ?_
            gcongr
            exact norm_add_le _ _
        _ ≤ 4 * r := by linarith
    have h2 : ‖1 - C‖ ≤ 2 := by
      calc ‖1 - C‖ ≤ ‖(1 : ℂ)‖ + ‖C‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
    calc ‖W * (X + Y - X * Y - C) - W ^ 2 * (1 - C)‖
        ≤ ‖W‖ * ‖X + Y - X * Y - C‖ + ‖W‖ ^ 2 * ‖1 - C‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_pow]
      _ ≤ r * (4 * r) + r ^ 2 * 2 := by
          gcongr
      _ = 6 * r ^ 2 := by ring
  calc ‖W * (X + Y - X * Y - C) - W ^ 2 * (1 - C)‖ ≤ 6 * r ^ 2 := hnum
    _ = 96 * r ^ 2 * (1 / 4 * (1 / 4)) := by ring
    _ ≤ 96 * r ^ 2 * (‖1 - X‖ * ‖1 - Y‖) := by gcongr

/-- |p^{−s}| ≤ p^{−9/16} for Re s ≥ 9/16. -/
theorem norm_prime_cpow_le_sea {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 9 / 16 ≤ s.re) :
    ‖(p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-(9 / 16 : ℝ)) := by
  rw [norm_natCast_cpow_of_pos hp.pos, neg_re]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)

/-- **The local bound**: |Aloc p − 1| ≤ 96 p^{−9/8} on `AOpen`, for ‖ξ‖, ‖η‖ ≤ 1/8. -/
theorem norm_Aloc_sub_one_le_sea {p : ℕ} (hp : p.Prime) {ξ η z w : ℂ} (hξ : ‖ξ‖ ≤ 1 / 8)
    (hη : ‖η‖ ≤ 1 / 8) (hA : AOpen ξ η z w) :
    ‖Aloc p ξ η z w - 1‖ ≤ 96 * (p : ℝ) ^ (-(9 / 8 : ℝ)) := by
  obtain ⟨h1, h2, h3⟩ := hA
  simp only [add_re] at h1 h2 h3
  have hξr := (abs_le.1 ((abs_re_le_norm ξ).trans hξ)).1
  have hηr := (abs_le.1 ((abs_re_le_norm η).trans hη)).1
  have ha : 9 / 16 ≤ (1 + ξ + z).re := by simp only [add_re, one_re]; linarith
  have hb : 9 / 16 ≤ (1 + η + w).re := by simp only [add_re, one_re]; linarith
  have hs : 9 / 16 ≤ (1 + z + w).re := by simp only [add_re, one_re]; linarith
  have hc : 9 / 16 ≤ (1 + ξ + η).re := by simp only [add_re, one_re]; linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hr1 : (p : ℝ) ^ (-(9 / 16 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num)
  have := norm_alg_sub_one_le_sea hr1 (norm_prime_cpow_le_sea hp ha) (norm_prime_cpow_le_sea hp hb)
    (norm_prime_cpow_le_sea hp hc) (norm_prime_cpow_le_sea hp hs)
    (norm_one_sub_prime_cpow_ge hp (by linarith)) (norm_one_sub_prime_cpow_ge hp (by linarith))
  unfold Aloc
  refine this.trans (le_of_eq ?_)
  rw [sq, ← Real.rpow_add (by linarith)]
  norm_num

theorem summable_prime_rpow_sea :
    Summable fun p : Nat.Primes => (96 : ℝ) * (p : ℝ) ^ (-(9 / 8 : ℝ)) :=
  ((Real.summable_nat_rpow.2 (by norm_num : -(9 / 8 : ℝ) < -1)).comp_injective
    Subtype.val_injective).mul_left 96

/-! ## Generic facts on products ∏'_p F_p with |F_p − 1| ≤ u_p summable -/

theorem tendstoLocallyUniformlyOn_prod_sea {α : Type*} [TopologicalSpace α]
    [LocallyCompactSpace α] {K : Set α} (hK : IsOpen K) (F : Nat.Primes → α → ℂ)
    {u : Nat.Primes → ℝ} (hu : Summable u) (hb : ∀ p, ∀ x ∈ K, ‖F p x - 1‖ ≤ u p)
    (hc : ∀ p, ContinuousOn (F p) K) :
    TendstoLocallyUniformlyOn (fun s x => ∏ p ∈ s, F p x) (fun x => ∏' p, F p x)
      Filter.atTop K := by
  have := hu.hasProdLocallyUniformlyOn_one_add (f := fun p x => F p x - 1) hK
    (Filter.Eventually.of_forall hb) (fun p => (hc p).sub continuousOn_const)
  simp only [add_sub_cancel] at this
  exact hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.1 this

theorem continuousOn_tprod_sea {α : Type*} [TopologicalSpace α]
    [LocallyCompactSpace α] {K : Set α} (hK : IsOpen K) (F : Nat.Primes → α → ℂ)
    {u : Nat.Primes → ℝ} (hu : Summable u) (hb : ∀ p, ∀ x ∈ K, ‖F p x - 1‖ ≤ u p)
    (hc : ∀ p, ContinuousOn (F p) K) :
    ContinuousOn (fun x => ∏' p, F p x) K :=
  (tendstoLocallyUniformlyOn_prod_sea hK F hu hb hc).continuousOn
    (Filter.Eventually.frequently (Filter.Eventually.of_forall fun s =>
      continuousOn_finsetProd s fun p _ => hc p))

theorem differentiableOn_tprod_sea {K : Set ℂ} (hK : IsOpen K) (F : Nat.Primes → ℂ → ℂ)
    {u : Nat.Primes → ℝ} (hu : Summable u) (hb : ∀ p, ∀ x ∈ K, ‖F p x - 1‖ ≤ u p)
    (hd : ∀ p, DifferentiableOn ℂ (F p) K) :
    DifferentiableOn ℂ (fun x => ∏' p, F p x) K := by
  refine (tendstoLocallyUniformlyOn_prod_sea hK F hu hb fun p =>
    (hd p).continuousOn).differentiableOn
    (Filter.Eventually.of_forall fun s => ?_) hK
  exact DifferentiableOn.fun_finsetProd (u := s) (f := F) fun p _ => hd p

theorem norm_tprod_le_sea (F : Nat.Primes → ℂ) {u : Nat.Primes → ℝ} (hu : Summable u)
    (hb : ∀ p, ‖F p - 1‖ ≤ u p) :
    ‖∏' p, F p‖ ≤ Real.exp (∑' p, u p) := by
  have hu0 : ∀ p, 0 ≤ u p := fun p => (norm_nonneg _).trans (hb p)
  have hM : Multipliable F := by
    have := multipliable_one_add_of_summable (f := fun p => F p - 1)
      (hu.of_nonneg_of_le (fun _ => norm_nonneg _) hb)
    simpa using this
  have hfin : ∀ s : Finset Nat.Primes, ‖∏ p ∈ s, F p‖ ≤ Real.exp (∑' p, u p) := by
    intro s
    calc ‖∏ p ∈ s, F p‖ ≤ ∏ p ∈ s, ‖F p‖ := Finset.norm_prod_le _ _
      _ ≤ ∏ p ∈ s, Real.exp (u p) := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => ?_
          calc ‖F p‖ = ‖(F p - 1) + 1‖ := by rw [sub_add_cancel]
            _ ≤ ‖F p - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
            _ ≤ u p + 1 := by rw [norm_one]; linarith [hb p]
            _ ≤ Real.exp (u p) := Real.add_one_le_exp _
      _ = Real.exp (∑ p ∈ s, u p) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑' p, u p) := Real.exp_le_exp.2 (hu.sum_le_tsum s fun p _ => hu0 p)
  exact le_of_tendsto' (continuous_norm.tendsto _ |>.comp hM.hasProd) hfin

theorem differentiableAt_Aloc_sea {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : ℕ} (hp : p.Prime) {g1 g2 g3 g4 : E → ℂ} {x : E}
    (h1 : DifferentiableAt ℂ g1 x) (h2 : DifferentiableAt ℂ g2 x)
    (h3 : DifferentiableAt ℂ g3 x) (h4 : DifferentiableAt ℂ g4 x)
    (hA : 1 - (p : ℂ) ^ (-(1 + g1 x + g3 x)) ≠ 0) (hB : 1 - (p : ℂ) ^ (-(1 + g2 x + g4 x)) ≠ 0) :
    DifferentiableAt ℂ (fun y => Aloc p (g1 y) (g2 y) (g3 y) (g4 y)) x := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hc : ∀ {ga gb : E → ℂ}, DifferentiableAt ℂ ga x → DifferentiableAt ℂ gb x →
      DifferentiableAt ℂ (fun y => 1 - (p : ℂ) ^ (-(1 + ga y + gb y))) x := fun ha hb =>
    (differentiableAt_const _).fun_sub
      ((((differentiableAt_const _).fun_add ha).fun_add hb).fun_neg.const_cpow (Or.inl hp0))
  have hc' : ∀ {ga gb : E → ℂ}, DifferentiableAt ℂ ga x → DifferentiableAt ℂ gb x →
      DifferentiableAt ℂ (fun y => (p : ℂ) ^ (-(1 + ga y + gb y))) x := fun ha hb =>
    (((differentiableAt_const _).fun_add ha).fun_add hb).fun_neg.const_cpow (Or.inl hp0)
  unfold Aloc
  refine DifferentiableAt.fun_mul ?_ (hc h3 h4)
  refine (differentiableAt_const _).fun_add ((hc' h3 h4).fun_mul ?_)
  have hD := (hc h1 h3).fun_mul (hc h2 h4)
  simp only [div_eq_mul_inv]
  exact (hc h1 h2).fun_mul (hD.fun_inv (mul_ne_zero hA hB))

theorem Aloc_zero_sea {p : ℕ} (hp : p.Prime) : Aloc p 0 0 0 0 = 1 := by
  have h := norm_one_sub_prime_cpow_ge hp (s := 1) (by norm_num)
  have h0 : 1 - (p : ℂ) ^ (-(1 : ℂ)) ≠ 0 := fun h' => by rw [h', norm_zero] at h; norm_num at h
  unfold Aloc
  simp only [add_zero]
  field_simp
  ring

theorem Afun_zero_sea : Afun 0 0 0 0 = 1 := by
  unfold Afun
  rw [tprod_congr fun p : Nat.Primes => Aloc_zero_sea p.2, tprod_one]

theorem one_sub_prime_cpow_ne_zero_sea {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    1 - (p : ℂ) ^ (-s) ≠ 0 := fun h => by
  have := norm_one_sub_prime_cpow_ge hp hs
  rw [h, norm_zero] at this
  norm_num at this

theorem AOpen_re_sea {ξ η z w : ℂ} (hA : AOpen ξ η z w) :
    1 / 2 ≤ (1 + ξ + z).re ∧ 1 / 2 ≤ (1 + η + w).re := by
  obtain ⟨h1, h2, _⟩ := hA
  simp only [add_re, one_re] at h1 h2 ⊢
  constructor <;> linarith

theorem AOpen_of_norm_le_sea {ξ η z w : ℂ} (hξ : ‖ξ‖ ≤ 1 / 8) (hη : ‖η‖ ≤ 1 / 8)
    (hz : ‖z‖ ≤ 1 / 8) (hw : ‖w‖ ≤ 1 / 8) : AOpen ξ η z w := by
  have h1 := (abs_le.1 ((abs_re_le_norm ξ).trans hξ)).1
  have h2 := (abs_le.1 ((abs_re_le_norm η).trans hη)).1
  have h3 := (abs_le.1 ((abs_re_le_norm z).trans hz)).1
  have h4 := (abs_le.1 ((abs_re_le_norm w).trans hw)).1
  refine ⟨?_, ?_, ?_⟩ <;> simp only [add_re] <;> linarith

theorem AOpen_of_AClosed_sea {ξ η z w : ℂ} (h : AClosed ξ η z w) : AOpen ξ η z w := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The constant bound exp(Σ_p 96 p^{−9/8}) for |A| on `AOpen`. -/
theorem norm_Afun_le_sea {ξ η z w : ℂ} (hξ : ‖ξ‖ ≤ 1 / 8) (hη : ‖η‖ ≤ 1 / 8)
    (hA : AOpen ξ η z w) :
    ‖Afun ξ η z w‖ ≤ Real.exp (∑' p : Nat.Primes, (96 : ℝ) * (p : ℝ) ^ (-(9 / 8 : ℝ))) :=
  norm_tprod_le_sea _ summable_prime_rpow_sea fun p => norm_Aloc_sub_one_le_sea p.2 hξ hη hA

theorem isOpen_AOpen_sea {E : Type*} [TopologicalSpace E] {g1 g2 g3 g4 : E → ℂ}
    (h1 : Continuous g1) (h2 : Continuous g2) (h3 : Continuous g3) (h4 : Continuous g4) :
    IsOpen {x | AOpen (g1 x) (g2 x) (g3 x) (g4 x)} := by
  unfold AOpen
  exact (isOpen_lt continuous_const (Complex.continuous_re.comp (h1.add h3))).inter
    ((isOpen_lt continuous_const (Complex.continuous_re.comp (h2.add h4))).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp (h3.add h4))))

/-- **The analytic properties of the Euler product A** (lines 1584-1588). -/
theorem aprops_Afun : AProps Afun where
  diff_z := by
    intro ξ η z w hξ hη hA
    have hK := isOpen_AOpen_sea (g1 := fun _ : ℂ => ξ) (g2 := fun _ => η) (g3 := fun z' => z')
      (g4 := fun _ => w) continuous_const continuous_const continuous_id continuous_const
    have hd : DifferentiableOn ℂ (fun z' => Afun ξ η z' w) {z' | AOpen ξ η z' w} :=
      differentiableOn_tprod_sea hK (fun p z' => Aloc p ξ η z' w) summable_prime_rpow_sea
        (fun p z' hz' => norm_Aloc_sub_one_le_sea p.2 hξ hη hz')
        (fun p z' hz' => (differentiableAt_Aloc_sea p.2 (differentiableAt_const ξ)
          (differentiableAt_const η) differentiableAt_id (differentiableAt_const w)
          (one_sub_prime_cpow_ne_zero_sea p.2 (AOpen_re_sea hz').1)
          (one_sub_prime_cpow_ne_zero_sea p.2 (AOpen_re_sea hz').2)).differentiableWithinAt)
    exact hd.differentiableAt (hK.mem_nhds hA)
  diff_w := by
    intro ξ η z w hξ hη hA
    have hK := isOpen_AOpen_sea (g1 := fun _ : ℂ => ξ) (g2 := fun _ => η) (g3 := fun _ => z)
      (g4 := fun w' => w') continuous_const continuous_const continuous_const continuous_id
    have hd : DifferentiableOn ℂ (fun w' => Afun ξ η z w') {w' | AOpen ξ η z w'} :=
      differentiableOn_tprod_sea hK (fun p w' => Aloc p ξ η z w') summable_prime_rpow_sea
        (fun p w' hw' => norm_Aloc_sub_one_le_sea p.2 hξ hη hw')
        (fun p w' hw' => (differentiableAt_Aloc_sea p.2 (differentiableAt_const ξ)
          (differentiableAt_const η) (differentiableAt_const z) differentiableAt_id
          (one_sub_prime_cpow_ne_zero_sea p.2 (AOpen_re_sea hw').1)
          (one_sub_prime_cpow_ne_zero_sea p.2 (AOpen_re_sea hw').2)).differentiableWithinAt)
    exact hd.differentiableAt (hK.mem_nhds hA)
  cont := by
    intro ξ η hξ hη
    have hK := isOpen_AOpen_sea (g1 := fun _ : ℂ × ℂ => ξ) (g2 := fun _ => η)
      (g3 := Prod.fst) (g4 := Prod.snd) continuous_const continuous_const continuous_fst
      continuous_snd
    exact continuousOn_tprod_sea hK (fun p q => Aloc p ξ η q.1 q.2) summable_prime_rpow_sea
      (fun p q hq => norm_Aloc_sub_one_le_sea p.2 hξ hη hq)
      (fun p q hq => (differentiableAt_Aloc_sea p.2 (differentiableAt_const ξ)
          (differentiableAt_const η) differentiableAt_fst differentiableAt_snd
          (one_sub_prime_cpow_ne_zero_sea p.2 (AOpen_re_sea hq).1)
          (one_sub_prime_cpow_ne_zero_sea p.2 (AOpen_re_sea hq).2)).continuousAt
          |>.continuousWithinAt)
  bound := ⟨_, fun ξ η z w hξ hη hC => norm_Afun_le_sea hξ hη (AOpen_of_AClosed_sea hC)⟩
  lip := by
    set B := Real.exp (∑' p : Nat.Primes, (96 : ℝ) * (p : ℝ) ^ (-(9 / 8 : ℝ))) with hB
    have hB0 : 0 ≤ B := (Real.exp_pos _).le
    refine ⟨8 * (B + 1), fun ξ η z w hξ hη hz hw => ?_⟩
    set m := max (max ‖ξ‖ ‖η‖) (max ‖z‖ ‖w‖) with hm
    have hmξ : ‖ξ‖ ≤ m := (le_max_left _ _).trans (le_max_left _ _)
    have hmη : ‖η‖ ≤ m := (le_max_right _ _).trans (le_max_left _ _)
    have hmz : ‖z‖ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
    have hmw : ‖w‖ ≤ m := (le_max_right _ _).trans (le_max_right _ _)
    have hm16 : m ≤ 1 / 16 := max_le (max_le hξ hη) (max_le hz hw)
    have hmsum : m ≤ ‖ξ‖ + ‖η‖ + ‖z‖ + ‖w‖ := by
      have := norm_nonneg ξ; have := norm_nonneg η; have := norm_nonneg z
      have := norm_nonneg w
      refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> linarith
    rcases (norm_nonneg ξ).trans hmξ |>.eq_or_lt with hm0 | hm0
    · have h0 : ∀ v : ℂ, ‖v‖ ≤ m → v = 0 := fun v hv =>
        norm_le_zero_iff.1 (hv.trans hm0.symm.le)
      rw [h0 ξ hmξ, h0 η hmη, h0 z hmz, h0 w hmw, Afun_zero_sea]
      simp
    set R : ℝ := 1 / (8 * m) with hR
    have hRm : R * m = 1 / 8 := by rw [hR]; field_simp
    set ψ : ℂ → ℂ := fun t => Afun (t * ξ) (t * η) (t * z) (t * w) with hψ
    have hsmall : ∀ t ∈ Metric.ball (0 : ℂ) R, ∀ v : ℂ, ‖v‖ ≤ m → ‖t * v‖ ≤ 1 / 8 := by
      intro t ht v hv
      rw [Metric.mem_ball, dist_zero_right] at ht
      rw [norm_mul, ← hRm]
      exact mul_le_mul ht.le hv (norm_nonneg _) (by positivity)
    have hopen : ∀ t ∈ Metric.ball (0 : ℂ) R, AOpen (t * ξ) (t * η) (t * z) (t * w) :=
      fun t ht => AOpen_of_norm_le_sea (hsmall t ht ξ hmξ) (hsmall t ht η hmη)
        (hsmall t ht z hmz) (hsmall t ht w hmw)
    have hψ0 : ψ 0 = 1 := by simp only [hψ, zero_mul]; exact Afun_zero_sea
    have hdiff : DifferentiableOn ℂ ψ (Metric.ball 0 R) :=
      differentiableOn_tprod_sea Metric.isOpen_ball
        (fun p t => Aloc p (t * ξ) (t * η) (t * z) (t * w)) summable_prime_rpow_sea
        (fun p t ht => norm_Aloc_sub_one_le_sea p.2 (hsmall t ht ξ hmξ) (hsmall t ht η hmη)
          (hopen t ht))
        (fun p t ht => (differentiableAt_Aloc_sea p.2 (differentiableAt_id.mul_const ξ)
          (differentiableAt_id.mul_const η) (differentiableAt_id.mul_const z)
          (differentiableAt_id.mul_const w)
          (one_sub_prime_cpow_ne_zero_sea p.2
            (AOpen_re_sea (hopen t ht)).1)
          (one_sub_prime_cpow_ne_zero_sea p.2
            (AOpen_re_sea (hopen t ht)).2)).differentiableWithinAt)
    have hmaps : Set.MapsTo ψ (Metric.ball 0 R) (Metric.closedBall (ψ 0) (B + 1)) := by
      intro t ht
      rw [Metric.mem_closedBall, hψ0, dist_eq_norm]
      have := norm_Afun_le_sea (hsmall t ht ξ hmξ) (hsmall t ht η hmη) (hopen t ht)
      calc ‖ψ t - 1‖ ≤ ‖ψ t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ B + 1 := by rw [norm_one]; simp only [hψ]; linarith
    have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, norm_one, hR, lt_div_iff₀ (by positivity)]
      linarith
    have := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps h1
    rw [hψ0, dist_eq_norm, dist_zero_right, norm_one, mul_one] at this
    simp only [hψ, one_mul] at this
    calc ‖Afun ξ η z w - 1‖ ≤ (B + 1) / R := this
      _ = 8 * (B + 1) * m := by rw [hR]; field_simp
      _ ≤ 8 * (B + 1) * (‖ξ‖ + ‖η‖ + ‖z‖ + ‖w‖) := by gcongr

/-! ## The terms of H and the Euler product of H -/

/-- The d-th term of the series `Hser`. -/
noncomputable def hterm_sea (ξ η z w : ℂ) (d : ℕ) : ℂ :=
  Jfun (1 + ξ + η) d *
    ((ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-(1 + ξ + z)) * (Efac d (1 + ξ + z))⁻¹) *
    ((ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-(1 + η + w)) * (Efac d (1 + η + w))⁻¹)

theorem Hser_eq_tsum_hterm_sea (ξ η z w : ℂ) : Hser ξ η z w = ∑' d, hterm_sea ξ η z w d := rfl

/-- n ↦ n^c as an arithmetic function (value 0 at 0). -/
noncomputable def cpowAF_sea (c : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else (n : ℂ) ^ c, by simp⟩

theorem isMultiplicative_cpowAF_sea (c : ℂ) : (cpowAF_sea c).IsMultiplicative := by
  refine ⟨by simp [cpowAF_sea], fun {m n} _ => ?_⟩
  by_cases hm : m = 0
  · simp [cpowAF_sea, hm]
  by_cases hn : n = 0
  · simp [cpowAF_sea, hn]
  simp [cpowAF_sea, hm, hn, natCast_mul_natCast_cpow]

theorem Jfun_eq_mul_sea (c : ℂ) (n : ℕ) :
    Jfun c n = ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) * cpowAF_sea c) n := by
  rw [ArithmeticFunction.mul_apply]
  unfold Jfun
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Nat.mem_divisorsAntidiagonal.1 hx
  have hx2 : x.2 ≠ 0 := fun h => by rw [h, mul_zero] at hx'; exact hx'.2 hx'.1.symm
  simp [cpowAF_sea, hx2]

theorem Jfun_mul_sea (c : ℂ) {m n : ℕ} (hmn : m.Coprime n) :
    Jfun c (m * n) = Jfun c m * Jfun c n := by
  rw [Jfun_eq_mul_sea, Jfun_eq_mul_sea, Jfun_eq_mul_sea]
  exact (ArithmeticFunction.isMultiplicative_moebius.intCast.mul
    (isMultiplicative_cpowAF_sea c)).map_mul_of_coprime hmn

theorem Efac_mul_sea (s : ℂ) {m n : ℕ} (hmn : m.Coprime n) :
    Efac (m * n) s = Efac m s * Efac n s := by
  unfold Efac
  rw [Nat.Coprime.primeFactors_mul hmn, Finset.prod_union hmn.disjoint_primeFactors]

theorem hterm_mul_sea (ξ η z w : ℂ) {m n : ℕ} (hmn : m.Coprime n) :
    hterm_sea ξ η z w (m * n) = hterm_sea ξ η z w m * hterm_sea ξ η z w n := by
  unfold hterm_sea
  rw [Jfun_mul_sea _ hmn, Efac_mul_sea _ hmn, Efac_mul_sea _ hmn,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn, Nat.cast_mul,
    natCast_mul_natCast_cpow, natCast_mul_natCast_cpow, mul_inv, mul_inv]
  push_cast
  ring

theorem hterm_one_sea (ξ η z w : ℂ) : hterm_sea ξ η z w 1 = 1 := by
  simp [hterm_sea, Jfun, Efac]

theorem hterm_zero_sea (ξ η z w : ℂ) : hterm_sea ξ η z w 0 = 0 := by
  simp [hterm_sea, Jfun]

theorem hterm_prime_sea (ξ η z w : ℂ) {p : ℕ} (hp : p.Prime) :
    hterm_sea ξ η z w p = (p : ℂ) ^ (-(1 + z + w)) *
      ((1 - (p : ℂ) ^ (-(1 + ξ + η))) /
        ((1 - (p : ℂ) ^ (-(1 + ξ + z))) * (1 - (p : ℂ) ^ (-(1 + η + w))))) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hJ : Jfun (1 + ξ + η) p = (p : ℂ) ^ (1 + ξ + η) - 1 := by
    have h := sum_divisors_Jfun (1 + ξ + η) hp.pos
    rw [hp.divisors, Finset.sum_pair hp.one_lt.ne] at h
    have h1 : Jfun (1 + ξ + η) 1 = 1 := by simp [Jfun]
    rw [h1] at h
    rw [← h]; ring
  have hE : ∀ s : ℂ, Efac p s = 1 - (p : ℂ) ^ (-s) := fun s => by
    simp [Efac, hp.primeFactors]
  have h1 : (p : ℂ) ^ (-(1 + ξ + z)) * (p : ℂ) ^ (-(1 + η + w)) =
      (p : ℂ) ^ (-(1 + z + w)) * (p : ℂ) ^ (-(1 + ξ + η)) := by
    rw [← cpow_add _ _ hp0, ← cpow_add _ _ hp0]
    congr 1; ring
  have h2 : (p : ℂ) ^ (1 + ξ + η) * (p : ℂ) ^ (-(1 + ξ + η)) = 1 := by
    rw [← cpow_add _ _ hp0, add_neg_cancel, cpow_zero]
  unfold hterm_sea
  rw [hJ, hE, hE, ArithmeticFunction.moebius_apply_prime hp]
  have key : ((p : ℂ) ^ (1 + ξ + η) - 1) *
      ((p : ℂ) ^ (-(1 + ξ + z)) * (p : ℂ) ^ (-(1 + η + w))) =
      (p : ℂ) ^ (-(1 + z + w)) * (1 - (p : ℂ) ^ (-(1 + ξ + η))) := by
    rw [h1]
    linear_combination (p : ℂ) ^ (-(1 + z + w)) * h2
  rw [div_eq_mul_inv, mul_inv, ← mul_assoc (_ ^ (-(1 + z + w))), ← key]
  push_cast
  ring

theorem hterm_prime_pow_sea (ξ η z w : ℂ) {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 2 ≤ e) :
    hterm_sea ξ η z w (p ^ e) = 0 := by
  have hmu : ArithmeticFunction.moebius (p ^ e) = 0 := by
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
  simp [hterm_sea, hmu]

theorem tsum_hterm_prime_pow_sea (ξ η z w : ℂ) {p : ℕ} (hp : p.Prime) :
    ∑' e : ℕ, hterm_sea ξ η z w (p ^ e) = 1 + hterm_sea ξ η z w p := by
  rw [tsum_eq_sum (s := Finset.range 2) fun e he => hterm_prime_pow_sea ξ η z w hp
    (by simp at he; omega)]
  simp [Finset.sum_range_succ, hterm_one_sea]

/-- |H-term(d)| ≤ C d^{−5/2} for ‖ξ‖, ‖η‖ ≤ 1/8, Re z, Re w ≥ 1. -/
theorem exists_norm_hterm_le_sea :
    ∃ C : ℝ, ∀ ξ η z w : ℂ, ‖ξ‖ ≤ 1 / 8 → ‖η‖ ≤ 1 / 8 → 1 ≤ z.re → 1 ≤ w.re →
      ∀ d : ℕ, ‖hterm_sea ξ η z w d‖ ≤ C * (d : ℝ) ^ (-(5 / 2 : ℝ)) := by
  obtain ⟨C, hC1, hC⟩ := exists_card_divisors_le (1 / 10) (by norm_num)
  refine ⟨C ^ 5, fun ξ η z w hξ hη hz hw d => ?_⟩
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; rw [hterm_zero_sea, norm_zero]
    rw [Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero]
  have hξr := abs_le.1 ((abs_re_le_norm ξ).trans hξ)
  have hηr := abs_le.1 ((abs_re_le_norm η).trans hη)
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hD1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set T : ℝ := (d.divisors.card : ℝ) with hT
  set Ω := d.primeFactors.card with hΩ
  have hcre : 0 ≤ (1 + ξ + η).re := by simp only [add_re, one_re]; linarith
  have hare : 1 / 2 ≤ (1 + ξ + z).re := by simp only [add_re, one_re]; linarith
  have hbre : 1 / 2 ≤ (1 + η + w).re := by simp only [add_re, one_re]; linarith
  have hmu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hpw : ∀ s : ℂ, ‖(d : ℂ) ^ (-s)‖ = (d : ℝ) ^ (-s.re) := fun s => by
    rw [norm_natCast_cpow_of_pos hd, neg_re]
  have hstep : ‖hterm_sea ξ η z w d‖ ≤
      (T * (d : ℝ) ^ (1 + ξ + η).re) * (1 * (d : ℝ) ^ (-(1 + ξ + z).re) * 4 ^ Ω) *
        (1 * (d : ℝ) ^ (-(1 + η + w).re) * 4 ^ Ω) := by
    unfold hterm_sea
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hpw, hpw]
    gcongr
    · exact norm_Jfun_le hcre d
    · exact norm_Efac_inv_le d hare
    · exact norm_Efac_inv_le d hbre
  have hexp : (d : ℝ) ^ (1 + ξ + η).re * (d : ℝ) ^ (-(1 + ξ + z).re) *
      (d : ℝ) ^ (-(1 + η + w).re) ≤ (d : ℝ) ^ (-3 : ℝ) := by
    rw [← Real.rpow_add hD, ← Real.rpow_add hD]
    refine Real.rpow_le_rpow_of_exponent_le hD1 ?_
    simp only [add_re, one_re]
    linarith
  have h4 : (4 : ℝ) ^ Ω * 4 ^ Ω ≤ T ^ 4 := by
    have h2 : ((2 ^ Ω : ℕ) : ℝ) ≤ T := by
      rw [hT, hΩ]
      exact_mod_cast two_pow_card_primeFactors_le_card_divisors hd.ne'
    have : (4 : ℝ) ^ Ω * 4 ^ Ω = ((2 ^ Ω : ℕ) : ℝ) ^ 4 := by
      push_cast
      rw [← mul_pow, ← pow_mul, mul_comm Ω 4, pow_mul]
      norm_num
    rw [this]
    exact pow_le_pow_left₀ (by positivity) h2 4
  have hT5 : T ^ 5 ≤ C ^ 5 * (d : ℝ) ^ (1 / 2 : ℝ) := by
    have := hC d hd
    calc T ^ 5 ≤ (C * (d : ℝ) ^ (1 / 10 : ℝ)) ^ 5 :=
          pow_le_pow_left₀ (by positivity) this 5
      _ = C ^ 5 * (d : ℝ) ^ (1 / 2 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (1 / 10 : ℝ)), ← Real.rpow_mul hD.le]
          norm_num
  have hT0 : 0 ≤ T := by positivity
  calc ‖hterm_sea ξ η z w d‖ ≤ _ := hstep
    _ = T * (4 ^ Ω * 4 ^ Ω) * ((d : ℝ) ^ (1 + ξ + η).re * (d : ℝ) ^ (-(1 + ξ + z).re) *
          (d : ℝ) ^ (-(1 + η + w).re)) := by ring
    _ ≤ T * T ^ 4 * (d : ℝ) ^ (-3 : ℝ) := by gcongr
    _ = T ^ 5 * (d : ℝ) ^ (-3 : ℝ) := by ring
    _ ≤ C ^ 5 * (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (-3 : ℝ) := by gcongr
    _ = C ^ 5 * (d : ℝ) ^ (-(5 / 2 : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add hD]; norm_num

theorem summable_norm_hterm_sea {ξ η z w : ℂ} (hξ : ‖ξ‖ ≤ 1 / 8) (hη : ‖η‖ ≤ 1 / 8)
    (hz : 1 ≤ z.re) (hw : 1 ≤ w.re) : Summable fun d => ‖hterm_sea ξ η z w d‖ := by
  obtain ⟨C, hC⟩ := exists_norm_hterm_le_sea
  exact ((Real.summable_nat_rpow.2 (by norm_num : -(5 / 2 : ℝ) < -1)).mul_left C).of_nonneg_of_le
    (fun _ => norm_nonneg _) (hC ξ η z w hξ hη hz hw)

/-- The Euler product of `Hser`: H = ∏_p (1 + p^{−s}λ_p). -/
theorem hasProd_Hser_sea {ξ η z w : ℂ} (hξ : ‖ξ‖ ≤ 1 / 8) (hη : ‖η‖ ≤ 1 / 8)
    (hz : 1 ≤ z.re) (hw : 1 ≤ w.re) :
    HasProd (fun p : Nat.Primes => 1 + hterm_sea ξ η z w p) (Hser ξ η z w) := by
  have := EulerProduct.eulerProduct_hasProd (f := hterm_sea ξ η z w) (hterm_one_sea ξ η z w)
    (fun hmn => hterm_mul_sea ξ η z w hmn) (summable_norm_hterm_sea hξ hη hz hw)
    (hterm_zero_sea ξ η z w)
  rw [Hser_eq_tsum_hterm_sea]
  convert this using 2 with p
  exact (tsum_hterm_prime_pow_sea ξ η z w p.2).symm

/-! ## H = ζ(1+z+w) · A -/

/-- **The Euler product A** (lines 1581-1588): for ‖ξ‖, ‖η‖ ≤ 1/8 and Re z, Re w ≥ 1,
    H(ξ,η,z,w) = ζ(1+z+w) A(ξ,η,z,w). -/
theorem Hser_eq_zeta_mul_Afun {ξ η z w : ℂ} (hξ : ‖ξ‖ ≤ 1 / 8) (hη : ‖η‖ ≤ 1 / 8)
    (hz : 1 ≤ z.re) (hw : 1 ≤ w.re) :
    Hser ξ η z w = riemannZeta (1 + z + w) * Afun ξ η z w := by
  have hs : 1 < (1 + z + w).re := by simp only [add_re, one_re]; linarith
  have hξr := abs_le.1 ((abs_re_le_norm ξ).trans hξ)
  have hηr := abs_le.1 ((abs_re_le_norm η).trans hη)
  have hAO : AOpen ξ η z w := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [add_re] <;> linarith
  have hM : Multipliable fun p : Nat.Primes => Aloc p ξ η z w := by
    have := multipliable_one_add_of_summable (f := fun p : Nat.Primes => Aloc p ξ η z w - 1)
      (summable_prime_rpow_sea.of_nonneg_of_le (fun _ => norm_nonneg _)
        fun p => norm_Aloc_sub_one_le_sea p.2 hξ hη hAO)
    simpa using this
  have hA : HasProd (fun p : Nat.Primes => Aloc p ξ η z w) (Afun ξ η z w) := hM.hasProd
  have h := (riemannZeta_eulerProduct_hasProd hs).mul hA
  refine (hasProd_Hser_sea hξ hη hz hw).unique ?_
  convert h using 1
  funext p
  have hW := one_sub_prime_cpow_ne_zero_sea p.2 (s := 1 + z + w) (by linarith)
  rw [hterm_prime_sea ξ η z w p.2, eq_inv_mul_iff_mul_eq₀ hW]
  unfold Aloc
  ring

end ZetaGap.Paper1
