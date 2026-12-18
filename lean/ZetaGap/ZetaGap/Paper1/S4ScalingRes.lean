/-
  ZetaGap/Paper1/S4ScalingRes.lean -- the last step of the proof of Lemma lem:scaling of
  paper 1 (Section 4.5, lines 1355-1370 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`):

    "substitute x = x̃/L ... the iterated integral over the rescaled circles is the iterated
     residue with |w'| < |w|",

  in the unscaled variables (q^x = e^{Lx}, y^w = e^{θLw}, L = log q, log y = θL): the
  iterated contour integrals, first in w (resp. w', then w) and then in x, of the Perron
  kernel Σ_j p_j j! (θL)^{−j} e^{θLw} w^{−j−1} against the models H₁, H₂ of (eq:H) equal
  L^{2−i} Q₁^{(i)}(θ,P) resp. L^{3−i} Q₂^{(i)}(θ,P), with Q₁, Q₂ the coefficient-extraction
  definitions of lines 1282-1287 (Residues.lean).

  `scalingRes1`, `scalingRes2`. Route: everything reduces to the basic residue
  (2πi)⁻¹∮_{|z|=r} z^k e^{cz} dz = [z^{−1−k}] e^{cz} (`scRes_mono`; Cauchy's integral formula
  for derivatives of the entire function e^{cz}), by linearity once the integrands are
  multiplied out into Laurent monomials times exponentials. For ν = 2 the factor 1/(w+w') on
  |w'| = r₃ < |w| is expanded as the finite geometric sum Σ_{n≤i'} (−1)^n w'^n w^{−n−1} plus
  the exact remainder (−w')^{i'+1}/(w^{i'+1}(w+w')); against w'^{−i'−1} the remainder is
  holomorphic in |w'| < |w|, so its residue is 0 (`hasRes_core`). This is the paper's
  "1/(w+w') expanded in powers of w'/w" with the truncation n ≤ i' of `Q2`. The powers of L
  come out by `scRes_resExp_mul`: [z^a] e^{tcz} = t^a [z^a] e^{cz}.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4ScalingModel
import ZetaGap.Paper1.S4Residue
import ZetaGap.Paper1.Residues

open Complex

namespace ZetaGap.Paper1

/-- resCirc only depends on the values on the circle. -/
private theorem scRes_congr {F G : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : Set.EqOn F G (Metric.sphere 0 r)) : resCirc F 0 r = resCirc G 0 r := by
  unfold resCirc
  rw [circleIntegral.integral_congr hr h]

private theorem scRes_ne_zero {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) r) :
    z ≠ 0 :=
  Metric.ne_of_mem_sphere hz hr.ne'

/-- The basic residue: (2πi)⁻¹ ∮_{|z|=r} z^k e^{cz} dz = [z^{−1−k}] e^{cz}. -/
theorem scRes_mono (c : ℝ) (k : ℤ) {r : ℝ} (hr : 0 < r) :
    resCirc (fun z => z ^ k * Complex.exp ((c : ℂ) * z)) 0 r = ((resExp c k : ℝ) : ℂ) := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · have h1 : resExp c (m : ℤ) = 0 := by
      unfold resExp; apply expCoeff_neg; omega
    rw [h1, Complex.ofReal_zero]
    refine resCirc_eq_zero hr (lt_add_one r) ?_
    intro z _
    apply DifferentiableAt.differentiableWithinAt
    simp only [zpow_natCast]
    fun_prop
  · rcases m with _ | n
    · simp only [Nat.cast_zero, neg_zero]
      have h1 : resExp c 0 = 0 := by
        unfold resExp; apply expCoeff_neg; omega
      rw [h1, Complex.ofReal_zero]
      refine resCirc_eq_zero hr (lt_add_one r) ?_
      intro z _
      apply DifferentiableAt.differentiableWithinAt
      simp only [zpow_zero]
      fun_prop
    · have h1 : resExp c (-((n + 1 : ℕ) : ℤ)) = c ^ n / (n.factorial : ℝ) := by
        unfold resExp
        rw [show (-1 - -((n + 1 : ℕ) : ℤ)) = ((n : ℕ) : ℤ) by push_cast; ring, expCoeff_natCast]
      rw [h1]
      unfold resCirc
      have hcong : Set.EqOn (fun z : ℂ => z ^ (-((n + 1 : ℕ) : ℤ)) * Complex.exp ((c : ℂ) * z))
          (fun z => (1 / (z - 0) ^ (n + 1)) • Complex.exp ((c : ℂ) * z))
          (Metric.sphere 0 r) := by
        intro z _
        simp only [zpow_neg, zpow_natCast, sub_zero, smul_eq_mul, one_div]
      rw [circleIntegral.integral_congr hr.le hcong,
        DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hr n
          (by fun_prop), iteratedDeriv_cexp_const_mul]
      simp only [mul_zero, Complex.exp_zero, mul_one, smul_eq_mul]
      have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      push_cast
      field_simp


/-! ## Residue bookkeeping -/

/-- F is continuous on the circle |z| = r and its residue there is v. -/
private def HasRes (F : ℂ → ℂ) (r : ℝ) (v : ℂ) : Prop :=
  ContinuousOn F (Metric.sphere 0 |r|) ∧ resCirc F 0 r = v

private theorem hasRes_mono (c : ℝ) (k : ℤ) {r : ℝ} (hr : 0 < r) :
    HasRes (fun z => z ^ k * Complex.exp ((c : ℂ) * z)) r ((resExp c k : ℝ) : ℂ) := by
  refine ⟨?_, scRes_mono c k hr⟩
  intro z hz
  rw [abs_of_pos hr] at hz
  apply ContinuousAt.continuousWithinAt
  exact (continuousAt_id.zpow₀ k (Or.inl (scRes_ne_zero hr hz))).mul (by fun_prop)

private theorem hasRes_const_mul {F : ℂ → ℂ} {r : ℝ} {v : ℂ} (h : HasRes F r v) (a : ℂ) :
    HasRes (fun z => a * F z) r (a * v) :=
  ⟨continuousOn_const.mul h.1, by rw [resCirc_const_mul, h.2]⟩

private theorem hasRes_add {F G : ℂ → ℂ} {r : ℝ} {v u : ℂ} (hF : HasRes F r v)
    (hG : HasRes G r u) : HasRes (fun z => F z + G z) r (v + u) :=
  ⟨hF.1.add hG.1, by rw [resCirc_add hF.1 hG.1, hF.2, hG.2]⟩

private theorem hasRes_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {r : ℝ} {v : ι → ℂ}
    (h : ∀ t ∈ s, HasRes (F t) r (v t)) :
    HasRes (fun z => ∑ t ∈ s, F t z) r (∑ t ∈ s, v t) := by
  refine ⟨?_, ?_⟩
  · exact continuousOn_finsetSum s fun t ht => (h t ht).1
  · rw [resCirc_sum s fun t ht => (h t ht).1]
    exact Finset.sum_congr rfl fun t ht => (h t ht).2

private theorem hasRes_congr {F G : ℂ → ℂ} {r : ℝ} {v u : ℂ} (hr : 0 < r) (h : HasRes F r v)
    (hFG : Set.EqOn G F (Metric.sphere 0 r)) (hv : v = u) : HasRes G r u := by
  have hFG' : Set.EqOn G F (Metric.sphere 0 |r|) := by rwa [abs_of_pos hr]
  refine ⟨h.1.congr hFG', ?_⟩
  rw [scRes_congr hr.le hFG, h.2, hv]

private theorem hasRes_zero {F : ℂ → ℂ} {r r₀ : ℝ} (hr : 0 < r) (hr0 : r < r₀)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 r₀)) : HasRes F r 0 := by
  refine ⟨?_, resCirc_eq_zero hr hr0 hF⟩
  rw [abs_of_pos hr]
  exact hF.continuousOn.mono (Metric.sphere_subset_ball hr0)

/-! ## Scaling of the coefficients -/

theorem scRes_expCoeff_mul (t c : ℝ) (a : ℤ) : expCoeff (t * c) a = t ^ a * expCoeff c a := by
  unfold expCoeff
  split_ifs with h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp only [Int.toNat_natCast, zpow_natCast, mul_pow]
    ring
  · simp

theorem scRes_resExp_mul (t c : ℝ) (k : ℤ) : resExp (t * c) k = t ^ (-1 - k) * resExp c k :=
  scRes_expCoeff_mul t c (-1 - k)


/-! ## The Perron kernel -/

/-- The Perron kernel of b in the variable w: Σ_j p_j j! (θL)^{−j} e^{θLw} w^{−j−1}. -/
noncomputable def perronKerS4 (θ L : ℝ) (P : Polynomial ℝ) (w : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j : ℂ) * (j.factorial : ℂ) /
    ((θ * L : ℝ) : ℂ) ^ j * Complex.exp (((θ * L : ℝ) : ℂ) * w) / w ^ (j + 1)

/-- The coefficient p_j j! (θL)^{−j} of the Perron kernel. -/
private noncomputable def pc (θ L : ℝ) (P : Polynomial ℝ) (j : ℕ) : ℝ :=
  P.coeff j * (j.factorial : ℝ) / (θ * L) ^ j

private theorem zpow_neg_sub (w : ℂ) (j m : ℕ) :
    w ^ (-(j : ℤ) - m) = (w ^ (j + m))⁻¹ := by
  rw [show (-(j : ℤ) - m) = -((j + m : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]

private theorem perronKerS4_eq (θ L : ℝ) (P : Polynomial ℝ) (w : ℂ) :
    perronKerS4 θ L P w = ∑ j ∈ Finset.range (P.natDegree + 1),
      (pc θ L P j : ℂ) * (w ^ (-(j : ℤ) - 1) * Complex.exp (((θ * L : ℝ) : ℂ) * w)) := by
  unfold perronKerS4 pc
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (-(j : ℤ) - 1) = -(j : ℤ) - ((1 : ℕ) : ℤ) by norm_num, zpow_neg_sub]
  push_cast
  ring

/-! ## ν = 1 -/

/-- The residue in w (ν = 1), for fixed x. -/
private theorem hasRes_inner1 {θ L r₂ : ℝ} (hr₂ : 0 < r₂) (P : Polynomial ℝ) (x : ℂ) :
    HasRes (fun w => perronKerS4 θ L P w * H1m x w) r₂
      (∑ j ∈ Finset.range (P.natDegree + 1), (pc θ L P j : ℂ) *
        (1 / x ^ 3 * (resExp (θ * L) (-(j : ℤ) - 1) : ℂ) -
          1 / x ^ 2 * (resExp (θ * L) (-(j : ℤ) - 2) : ℂ))) := by
  refine hasRes_congr hr₂ (hasRes_sum (Finset.range (P.natDegree + 1)) fun j _ =>
    hasRes_add (hasRes_const_mul (hasRes_mono (θ * L) (-(j : ℤ) - 1) hr₂)
      ((pc θ L P j : ℂ) * (1 / x ^ 3)))
      (hasRes_const_mul (hasRes_mono (θ * L) (-(j : ℤ) - 2) hr₂)
      (-((pc θ L P j : ℂ) * (1 / x ^ 2))))) ?_ ?_
  · intro w hw
    have hw0 := scRes_ne_zero hr₂ hw
    simp only
    rw [perronKerS4_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (-(j : ℤ) - 1) = -(j : ℤ) - ((1 : ℕ) : ℤ) by norm_num,
      show (-(j : ℤ) - 2) = -(j : ℤ) - ((2 : ℕ) : ℤ) by norm_num, zpow_neg_sub, zpow_neg_sub]
    unfold H1m
    field_simp
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- Real form of L^{2−i} Q₁^{(i)}(θ,P). -/
private theorem Q1_scaled {θ L : ℝ} (hθ : θ ≠ 0) (hL : L ≠ 0) (P : Polynomial ℝ) (i : ℕ) :
    L ^ ((2 : ℤ) - i) * Q1 θ P i = ∑ j ∈ Finset.range (P.natDegree + 1),
      (pc θ L P j * resExp (θ * L) (-(j : ℤ) - 1) * resExp L ((i : ℤ) - 3) -
        pc θ L P j * resExp (θ * L) (-(j : ℤ) - 2) * resExp L ((i : ℤ) - 2)) := by
  unfold Q1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hL1 : ∀ k, resExp L k = L ^ (-1 - k) * resExp 1 k := fun k => by
    simpa using scRes_resExp_mul L 1 k
  have hθL : ∀ k, resExp (θ * L) k = L ^ (-1 - k) * resExp θ k := fun k => by
    rw [mul_comm]; exact scRes_resExp_mul L θ k
  unfold res2 pc
  rw [hL1, hL1, hθL, hθL,
    show (-1 - (-(j : ℤ) - 1)) = ((j : ℕ) : ℤ) by ring,
    show (-1 - (-(j : ℤ) - 2)) = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
    show (-1 - ((i : ℤ) - 3)) = (-1 - ((i : ℤ) - 2)) + 1 by ring,
    show ((i : ℤ) + -3) = (i : ℤ) - 3 by ring, show ((i : ℤ) + -2) = (i : ℤ) - 2 by ring,
    show (-(j : ℤ) - 1 + 0) = -(j : ℤ) - 1 by ring,
    show (-(j : ℤ) - 1 + -1) = -(j : ℤ) - 2 by ring,
    show ((2 : ℤ) - i) = (-1 - ((i : ℤ) - 2)) + 1 by ring,
    zpow_add_one₀ hL, zpow_natCast, zpow_natCast]
  field_simp
  ring

theorem scalingRes1 {θ L r₁ r₂ : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (P : Polynomial ℝ) (i : ℕ) :
    resCirc (fun x => x ^ i * Complex.exp ((L : ℂ) * x) *
        resCirc (fun w => perronKerS4 θ L P w * H1m x w) 0 r₂) 0 r₁ =
      ((L ^ ((2 : ℤ) - i) * Q1 θ P i : ℝ) : ℂ) := by
  have h := hasRes_congr hr₁ (hasRes_sum (Finset.range (P.natDegree + 1)) fun j _ =>
    hasRes_add (hasRes_const_mul (hasRes_mono L ((i : ℤ) - 3) hr₁)
      ((pc θ L P j : ℂ) * (resExp (θ * L) (-(j : ℤ) - 1) : ℂ)))
      (hasRes_const_mul (hasRes_mono L ((i : ℤ) - 2) hr₁)
      (-((pc θ L P j : ℂ) * (resExp (θ * L) (-(j : ℤ) - 2) : ℂ)))))
    (G := fun x => x ^ i * Complex.exp ((L : ℂ) * x) *
        resCirc (fun w => perronKerS4 θ L P w * H1m x w) 0 r₂) ?_ rfl
  · rw [h.2, Q1_scaled hθ.ne' hL.ne']
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · intro x hx
    have hx0 := scRes_ne_zero hr₁ hx
    simp only
    rw [(hasRes_inner1 hr₂ P x).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [zpow_sub₀ hx0, zpow_sub₀ hx0, zpow_natCast]
    simp only [zpow_ofNat]
    field_simp
    ring

/-! ## ν = 2 -/

/-- The finite geometric expansion of 1/(w+w') in powers of w'/w. -/
private theorem scRes_geom {w w' : ℂ} (hw : w ≠ 0) (N : ℕ) :
    (w + w') * ∑ n ∈ Finset.range N, (-w') ^ n / w ^ (n + 1) = 1 - (-w') ^ N / w ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    field_simp
    ring

/-- The residue in w' of w'^{−i'−1} e^{cw'} · (−(x+w')/(w+w')) on |w'| = r₃ < |w|: the
    expansion of 1/(w+w') in powers of w'/w, truncated at n = i' (the remainder is holomorphic
    in |w'| < |w|). -/
private theorem hasRes_core {c r₃ : ℝ} (hr₃ : 0 < r₃) (i' : ℕ) (x w : ℂ) (hw : r₃ < ‖w‖) :
    HasRes (fun w' => w' ^ (-(i' : ℤ) - 1) * Complex.exp ((c : ℂ) * w') *
        (-(x + w') / (w + w'))) r₃
      (∑ n ∈ Finset.range (i' + 1),
        ((-1) ^ n * (w ^ (n + 1))⁻¹ * (-x) * (resExp c (-(i' : ℤ) - 1 + (0 + n)) : ℂ) +
          -((-1) ^ n * (w ^ (n + 1))⁻¹) * (resExp c (-(i' : ℤ) - 1 + (1 + n)) : ℂ))) := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
    linarith
  have hne : ∀ w' : ℂ, ‖w'‖ < ‖w‖ → w + w' ≠ 0 := by
    intro w' h1 h2
    rw [show w' = -w by linear_combination h2, norm_neg] at h1
    exact lt_irrefl _ h1
  refine hasRes_congr hr₃ (hasRes_add (hasRes_sum (Finset.range (i' + 1)) fun n _ =>
    hasRes_add (hasRes_const_mul (hasRes_mono c (-(i' : ℤ) - 1 + (0 + n)) hr₃)
      ((-1) ^ n * (w ^ (n + 1))⁻¹ * (-x)))
      (hasRes_const_mul (hasRes_mono c (-(i' : ℤ) - 1 + (1 + n)) hr₃)
      (-((-1) ^ n * (w ^ (n + 1))⁻¹))))
    (hasRes_zero (F := fun w' => (-1) ^ (i' + 1) * (-(x + w')) * Complex.exp ((c : ℂ) * w') /
      (w ^ (i' + 1) * (w + w'))) hr₃ hw ?_)) ?_ (by simp)
  · intro w' hw'
    apply DifferentiableAt.differentiableWithinAt
    have h1 : w ^ (i' + 1) * (w + w') ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hw0) (hne w' (by simpa using hw'))
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) h1
  · intro w' hw'
    have hw'0 := scRes_ne_zero hr₃ hw'
    have hn' : ‖w'‖ = r₃ := by simpa using hw'
    have hww := hne w' (by rw [hn']; exact hw)
    simp only
    set E := Complex.exp ((c : ℂ) * w')
    set N := i' + 1
    have hz : ∀ m : ℕ, w' ^ (-(i' : ℤ) - 1 + m) = w' ^ m * (w' ^ N)⁻¹ := by
      intro m
      rw [zpow_add₀ hw'0, show (-(i' : ℤ) - 1) = -(N : ℤ) by push_cast [N]; ring, zpow_neg,
        zpow_natCast, zpow_natCast, mul_comm]
    have h0 : ∀ n : ℕ, (0 + (n : ℤ)) = ((n : ℕ) : ℤ) := fun n => by ring
    have h1 : ∀ n : ℕ, (1 + (n : ℤ)) = ((n + 1 : ℕ) : ℤ) := fun n => by push_cast; ring
    have hsum : (∑ n ∈ Finset.range N, (-w') ^ n / w ^ (n + 1)) =
        (1 - (-w') ^ N / w ^ N) / (w + w') := by
      rw [← scRes_geom hw0 N]
      field_simp
    have hu : (w' ^ N)⁻¹ * (-w') ^ N = (-1) ^ N := by
      rw [neg_pow, mul_comm, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hw'0), mul_one]
    calc w' ^ (-(i' : ℤ) - 1) * E * (-(x + w') / (w + w'))
        = (w' ^ N)⁻¹ * E * (-(x + w')) * (1 / (w + w')) := by
          rw [show (-(i' : ℤ) - 1) = -(N : ℤ) by push_cast [N]; ring, zpow_neg, zpow_natCast]
          ring
      _ = (w' ^ N)⁻¹ * E * (-(x + w')) * ∑ n ∈ Finset.range N, (-w') ^ n / w ^ (n + 1) +
            ((w' ^ N)⁻¹ * (-w') ^ N) * (E * (-(x + w')) / (w ^ N * (w + w'))) := by
          rw [hsum]
          field_simp
          ring
      _ = _ := by
          rw [hu, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun n _ => ?_
            rw [h0, h1, hz, hz, neg_pow]
            ring
          · ring

private theorem scRes_zpow_eq (w : ℂ) {e : ℤ} (m : ℕ) (h : e = -(m : ℤ)) :
    w ^ e = (w ^ m)⁻¹ := by
  rw [h, zpow_neg, zpow_natCast]

/-- The coefficient of the n-th term after the w'-residue: p_{i'}i'!(θL)^{−i'} p_j j!(θL)^{−j}
    (−1)^n (−x r₁ − r₂)/x⁵, with r₁, r₂ the two w'-residues. -/
private noncomputable def midC (θ L : ℝ) (P : Polynomial ℝ) (x : ℂ) (i' j n : ℕ) : ℂ :=
  (pc θ L P i' : ℂ) * (pc θ L P j : ℂ) * (-1) ^ n *
    (-x * (resExp (θ * L) (-(i' : ℤ) - 1 + (0 + n)) : ℂ) -
      (resExp (θ * L) (-(i' : ℤ) - 1 + (1 + n)) : ℂ)) / x ^ 5

/-- The residue in w' and then in w (ν = 2), for fixed x ≠ 0. -/
private theorem hasRes_mid {θ L r₂ r₃ : ℝ} (hr₃ : 0 < r₃) (hr₃₂ : r₃ < r₂)
    (P : Polynomial ℝ) (x : ℂ) (hx : x ≠ 0) :
    HasRes (fun w => resCirc (fun w' =>
        perronKerS4 θ L P w * perronKerS4 θ L P w' * H2m x w w') 0 r₃) r₂
      (∑ i' ∈ Finset.range (P.natDegree + 1), ∑ j ∈ Finset.range (P.natDegree + 1),
        ∑ n ∈ Finset.range (i' + 1),
          (midC θ L P x i' j n * (resExp (θ * L) (-(j : ℤ) - 1 + (2 - n - 2)) : ℂ) +
            midC θ L P x i' j n * (-2 * x) * (resExp (θ * L) (-(j : ℤ) - 1 + (1 - n - 2)) : ℂ) +
            midC θ L P x i' j n * x ^ 2 * (resExp (θ * L) (-(j : ℤ) - 1 + (0 - n - 2)) : ℂ))) := by
  have hr₂ : 0 < r₂ := hr₃.trans hr₃₂
  refine hasRes_congr hr₂ (hasRes_sum _ fun (i' : ℕ) _ => hasRes_sum _ fun (j : ℕ) _ =>
    hasRes_sum _ fun (n : ℕ) _ => hasRes_add (hasRes_add
      (hasRes_const_mul (hasRes_mono (θ * L) (-(j : ℤ) - 1 + (2 - n - 2)) hr₂)
        (midC θ L P x i' j n))
      (hasRes_const_mul (hasRes_mono (θ * L) (-(j : ℤ) - 1 + (1 - n - 2)) hr₂)
        (midC θ L P x i' j n * (-2 * x))))
      (hasRes_const_mul (hasRes_mono (θ * L) (-(j : ℤ) - 1 + (0 - n - 2)) hr₂)
        (midC θ L P x i' j n * x ^ 2))) ?_ rfl
  intro w hw
  have hw0 := scRes_ne_zero hr₂ hw
  have hwn : r₃ < ‖w‖ := by
    rw [mem_sphere_zero_iff_norm] at hw
    rw [hw]
    exact hr₃₂
  set Kw := perronKerS4 θ L P w * ((w - x) ^ 2 / (x ^ 5 * w)) with hKw
  have hin := hasRes_congr hr₃ (hasRes_const_mul (hasRes_sum (Finset.range (P.natDegree + 1))
    fun i' _ => hasRes_const_mul (hasRes_core (c := θ * L) hr₃ i' x w hwn) (pc θ L P i' : ℂ)) Kw)
    (G := fun w' => perronKerS4 θ L P w * perronKerS4 θ L P w' * H2m x w w') ?_ rfl
  · simp only
    rw [hin.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [hKw, perronKerS4_eq θ L P w, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold midC
    rw [scRes_zpow_eq w (j + 1) (by push_cast; ring),
      scRes_zpow_eq w (j + n + 1) (by push_cast; ring),
      scRes_zpow_eq w (j + n + 2) (by push_cast; ring),
      scRes_zpow_eq w (j + n + 3) (by push_cast; ring)]
    field_simp
    ring
  · intro w' _
    simp only
    rw [perronKerS4_eq θ L P w', Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [hKw]
    unfold H2m
    simp only [div_eq_mul_inv, mul_inv]
    ring

/-- One monomial of the expansion of H₂, scaled: the residues at the scaled exponentials
    e^{θLw}, e^{θLw'}, e^{Lx} are those at e^{θw}, e^{θw'}, e^{x} times a power of L, and
    the total power is L^{3−i} because every monomial has total degree a + b + b' = −4. -/
private theorem scRes_term {θ L : ℝ} (hθ : θ ≠ 0) (hL : L ≠ 0) (P : Polynomial ℝ)
    (i i' j : ℕ) (a b b' : ℤ) (h : a + b + b' = -4) :
    pc θ L P i' * pc θ L P j * resExp (θ * L) (-(j : ℤ) - 1 + b) *
        resExp (θ * L) (-(i' : ℤ) - 1 + b') * resExp L (i + a) =
      L ^ ((3 : ℤ) - i) * (P.coeff i' * P.coeff j * (i'.factorial : ℝ) * (j.factorial : ℝ) *
        (θ ^ (i' + j))⁻¹ * res3 θ i i' j a b b') := by
  have hL1 : ∀ k, resExp L k = L ^ (-1 - k) * resExp 1 k := fun k => by
    simpa using scRes_resExp_mul L 1 k
  have hθL : ∀ k, resExp (θ * L) k = L ^ (-1 - k) * resExp θ k := fun k => by
    rw [mul_comm]; exact scRes_resExp_mul L θ k
  have hE : (L ^ i')⁻¹ * (L ^ j)⁻¹ * L ^ (-1 - (-(j : ℤ) - 1 + b)) *
      L ^ (-1 - (-(i' : ℤ) - 1 + b')) * L ^ (-1 - ((i : ℤ) + a)) = L ^ ((3 : ℤ) - i) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_neg, ← zpow_add₀ hL,
      ← zpow_add₀ hL, ← zpow_add₀ hL, ← zpow_add₀ hL]
    congr 1
    omega
  unfold pc res3
  rw [hθL, hθL, hL1, ← hE, mul_pow, mul_pow, pow_add]
  field_simp

/-- Real form of L^{3−i} Q₂^{(i)}(θ,P). -/
private theorem Q2_scaled {θ L : ℝ} (hθ : θ ≠ 0) (hL : L ≠ 0) (P : Polynomial ℝ) (i : ℕ) :
    L ^ ((3 : ℤ) - i) * Q2 θ P i =
      ∑ i' ∈ Finset.range (P.natDegree + 1), ∑ j ∈ Finset.range (P.natDegree + 1),
        ∑ n ∈ Finset.range (i' + 1), (-1 : ℝ) ^ n * (
          (-1) * (pc θ L P i' * pc θ L P j * resExp (θ * L) (-(j : ℤ) - 1 + (2 - n - 2)) *
            resExp (θ * L) (-(i' : ℤ) - 1 + (0 + n)) * resExp L (i + (1 - 5))) +
          2 * (pc θ L P i' * pc θ L P j * resExp (θ * L) (-(j : ℤ) - 1 + (1 - n - 2)) *
            resExp (θ * L) (-(i' : ℤ) - 1 + (0 + n)) * resExp L (i + (2 - 5))) +
          (-1) * (pc θ L P i' * pc θ L P j * resExp (θ * L) (-(j : ℤ) - 1 + (0 - n - 2)) *
            resExp (θ * L) (-(i' : ℤ) - 1 + (0 + n)) * resExp L (i + (3 - 5))) +
          (-1) * (pc θ L P i' * pc θ L P j * resExp (θ * L) (-(j : ℤ) - 1 + (2 - n - 2)) *
            resExp (θ * L) (-(i' : ℤ) - 1 + (1 + n)) * resExp L (i + (0 - 5))) +
          2 * (pc θ L P i' * pc θ L P j * resExp (θ * L) (-(j : ℤ) - 1 + (1 - n - 2)) *
            resExp (θ * L) (-(i' : ℤ) - 1 + (1 + n)) * resExp L (i + (1 - 5))) +
          (-1) * (pc θ L P i' * pc θ L P j * resExp (θ * L) (-(j : ℤ) - 1 + (0 - n - 2)) *
            resExp (θ * L) (-(i' : ℤ) - 1 + (1 + n)) * resExp L (i + (2 - 5)))) := by
  unfold Q2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [scRes_term hθ hL P i i' j (1 - 5) (2 - n - 2) (0 + n) (by ring),
    scRes_term hθ hL P i i' j (2 - 5) (1 - n - 2) (0 + n) (by ring),
    scRes_term hθ hL P i i' j (3 - 5) (0 - n - 2) (0 + n) (by ring),
    scRes_term hθ hL P i i' j (0 - 5) (2 - n - 2) (1 + n) (by ring),
    scRes_term hθ hL P i i' j (1 - 5) (1 - n - 2) (1 + n) (by ring),
    scRes_term hθ hL P i i' j (2 - 5) (0 - n - 2) (1 + n) (by ring)]
  unfold H2res
  ring

theorem scalingRes2 {θ L r₁ r₂ r₃ : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hr₁ : 0 < r₁)
    (hr₃ : 0 < r₃) (hr₃₂ : r₃ < r₂) (P : Polynomial ℝ) (i : ℕ) :
    resCirc (fun x => x ^ i * Complex.exp ((L : ℂ) * x) *
        resCirc (fun w => resCirc (fun w' =>
          perronKerS4 θ L P w * perronKerS4 θ L P w' * H2m x w w') 0 r₃) 0 r₂) 0 r₁ =
      ((L ^ ((3 : ℤ) - i) * Q2 θ P i : ℝ) : ℂ) := by
  -- the coefficients of the six monomials x^{i+a} e^{Lx}
  let G : ℕ → ℕ → ℕ → ℂ := fun i' j n => (pc θ L P i' : ℂ) * (pc θ L P j : ℂ) * (-1) ^ n
  let Rb : ℕ → ℕ → ℤ → ℂ := fun j n e => (resExp (θ * L) (-(j : ℤ) - 1 + (e - n - 2)) : ℂ)
  let Rp : ℕ → ℕ → ℤ → ℂ := fun i' n e => (resExp (θ * L) (-(i' : ℤ) - 1 + (e + n)) : ℂ)
  have h := hasRes_congr hr₁ (hasRes_sum (Finset.range (P.natDegree + 1)) fun (i' : ℕ) _ =>
    hasRes_sum (Finset.range (P.natDegree + 1)) fun (j : ℕ) _ =>
    hasRes_sum (Finset.range (i' + 1)) fun (n : ℕ) _ =>
      hasRes_add (hasRes_add (hasRes_add (hasRes_add (hasRes_add
        (hasRes_const_mul (hasRes_mono L ((i : ℤ) + (1 - 5)) hr₁)
          ((-1) * (G i' j n * Rb j n 2 * Rp i' n 0)))
        (hasRes_const_mul (hasRes_mono L ((i : ℤ) + (2 - 5)) hr₁)
          (2 * (G i' j n * Rb j n 1 * Rp i' n 0))))
        (hasRes_const_mul (hasRes_mono L ((i : ℤ) + (3 - 5)) hr₁)
          ((-1) * (G i' j n * Rb j n 0 * Rp i' n 0))))
        (hasRes_const_mul (hasRes_mono L ((i : ℤ) + (0 - 5)) hr₁)
          ((-1) * (G i' j n * Rb j n 2 * Rp i' n 1))))
        (hasRes_const_mul (hasRes_mono L ((i : ℤ) + (1 - 5)) hr₁)
          (2 * (G i' j n * Rb j n 1 * Rp i' n 1))))
        (hasRes_const_mul (hasRes_mono L ((i : ℤ) + (2 - 5)) hr₁)
          ((-1) * (G i' j n * Rb j n 0 * Rp i' n 1))))
    (G := fun x => x ^ i * Complex.exp ((L : ℂ) * x) *
        resCirc (fun w => resCirc (fun w' =>
          perronKerS4 θ L P w * perronKerS4 θ L P w' * H2m x w w') 0 r₃) 0 r₂) ?_ rfl
  · rw [h.2, Q2_scaled hθ.ne' hL.ne']
    push_cast
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun n _ => ?_
    simp only [G, Rb, Rp]
    ring
  · intro x hx
    have hx0 := scRes_ne_zero hr₁ hx
    have hz : ∀ (a : ℤ) (m : ℕ), a = -(m : ℤ) → x ^ ((i : ℤ) + a) = x ^ i * (x ^ m)⁻¹ := by
      intro a m ha
      rw [zpow_add₀ hx0, ha, zpow_neg, zpow_natCast, zpow_natCast]
    simp only
    rw [(hasRes_mid hr₃ hr₃₂ P x hx0).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold midC
    simp only [G, Rb, Rp]
    rw [hz (1 - 5) 4 (by norm_num), hz (2 - 5) 3 (by norm_num), hz (3 - 5) 2 (by norm_num),
      hz (0 - 5) 5 (by norm_num)]
    field_simp
    ring

end ZetaGap.Paper1
