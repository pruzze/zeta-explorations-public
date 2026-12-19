/-
  ZetaGap/Paper1/M8Core.lean -- the complex-analytic core of Titchmarsh §14.2 (milestone M8):
  Borel–Carathéodory and Hadamard's three circles for the holomorphic logarithm of a zero-free
  function on a disc, in the abstract form used for ζ (M8Zeta) and L(s,ψ) (M8Lindelof).

  Contents.
  * `exists_log_ball_M8`: a function holomorphic and zero-free on B(c,R) has a holomorphic
    logarithm F on B(c,R) (exp ∘ F = f there) with F(c) = Log f(c). Built from Mathlib's
    primitives on discs (`DifferentiableOn.isExactOn_ball`) applied to f'/f; the identity
    exp ∘ F = f is proved by showing f·e^{−F} has derivative 0 on the (preconnected) ball.
    This is the only logarithm used: `Complex.log` appears only at the single point c, where
    it fixes the additive constant; Re F = log ‖f‖ everywhere on the ball.
  * `borelCaratheodory_ball_M8`: Mathlib's `Complex.borelCaratheodory` translated to B(c,R)
    and made uniform on the closed ball of radius r < R.
  * `threeCircles_M8`: Hadamard's three-circles theorem, from Mathlib's three-lines theorem
    (`Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'`) applied to
    w ↦ F(c + e^w) on the strip log r₁ ≤ Re w ≤ log r₃.
  * `interp_mono_M8`, `young_M8`: elementary interpolation inequalities.
  * **`lindelof_core_M8`**: for 0 < ε ≤ 1, η > 0, B > 0 there is C(ε,η,B) such that every f
    holomorphic and zero-free on B(c, 3/2 − ε/4) with ‖f‖ ≤ e^A there (A > 0), ‖f‖ ≤ e^B on
    B(c, 3/4) and ‖f(c)‖ ≥ e^{−B} satisfies |log ‖f(z)‖| ≤ ηA + C on ‖z − c‖ ≤ 3/2 − ε.
    Proof: Borel–Carathéodory for F on B(c, 3/2−ε/4) at radius 3/2−ε/2 (‖F‖ ≤ (12/ε)(A+B+π))
    and on B(c, 3/4) at radius 1/2 (‖F‖ ≤ 4B + 5(B+π)); three circles with radii 1/2 and
    3/2−ε/2; the interpolation exponent is at most θ* < 1 on ‖z−c‖ ≤ 3/2−ε, and Young's
    inequality turns M₁^{1−θ*}M₃^{θ*} into ηA + C.
  No number theory in this file. Unconditional.
-/
import Mathlib
import ZetaGap.Prelude.RealIrreducible

open Complex Metric Set

namespace ZetaGap.Paper1

/-- A holomorphic logarithm on a ball: if f is holomorphic and zero-free on the ball B(c,R),
    there is F holomorphic on B(c,R) with exp ∘ F = f there and F(c) = Log f(c) (principal
    branch at the centre only). -/
theorem exists_log_ball_M8 {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball c R)) (hnz : ∀ z ∈ ball c R, f z ≠ 0) (hR : 0 < R) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball c R) ∧ F c = Complex.log (f c) ∧
      ∀ z ∈ ball c R, Complex.exp (F z) = f z := by
  have hd : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball c R) :=
    (hf.deriv isOpen_ball).div hf hnz
  obtain ⟨g, hg0, hg⟩ := (hd.isExactOn_ball).with_val_at c (Complex.log (f c))
  refine ⟨g, fun z hz => (hg z hz).differentiableAt.differentiableWithinAt, hg0, ?_⟩
  have hfd : ∀ z ∈ ball c R, HasDerivAt f (deriv f z) z := fun z hz =>
    ((hf z hz).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hh : ∀ z ∈ ball c R, HasDerivAt (fun w => f w * Complex.exp (-g w)) 0 z := by
    intro z hz
    have h1 : HasDerivAt (fun w => f w * Complex.exp (-g w)) (deriv f z * Complex.exp (-g z) +
        f z * (Complex.exp (-g z) * -(deriv f z / f z))) z :=
      (hfd z hz).mul ((hg z hz).neg.cexp)
    have e : f z * (deriv f z / f z) = deriv f z := mul_div_cancel₀ _ (hnz z hz)
    have e2 : deriv f z * Complex.exp (-g z) +
        f z * (Complex.exp (-g z) * -(deriv f z / f z)) = 0 := by
      linear_combination (-Complex.exp (-g z)) * e
    rw [e2] at h1
    exact h1
  have hc : c ∈ ball c R := mem_ball_self hR
  have hconst : ∀ z ∈ ball c R, f z * Complex.exp (-g z) = f c * Complex.exp (-g c) := by
    intro z hz
    exact IsOpen.is_const_of_deriv_eq_zero isOpen_ball (convex_ball c R).isPreconnected
      (fun w hw => (hh w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hh w hw).deriv) hz hc
  intro z hz
  have h1 := hconst z hz
  rw [hg0] at h1
  rw [Complex.exp_neg, Complex.exp_neg, Complex.exp_log (hnz c hc),
    mul_inv_cancel₀ (hnz c hc)] at h1
  have := Complex.exp_ne_zero (g z)
  field_simp at h1
  exact h1.symm

/-- Borel–Carathéodory on a ball B(c,R), in the form used below: if F is holomorphic on
    B(c,R) with Re F ≤ M there (M > 0), then on the closed ball of radius r < R,
    ‖F z‖ ≤ 2Mr/(R−r) + ‖F c‖(R+r)/(R−r). (Mathlib's `Complex.borelCaratheodory`,
    translated to the centre c.) -/
theorem borelCaratheodory_ball_M8 {F : ℂ → ℂ} {c : ℂ} {R M r : ℝ} (hM : 0 < M)
    (hF : DifferentiableOn ℂ F (ball c R)) (hre : ∀ z ∈ ball c R, (F z).re ≤ M)
    (hr0 : 0 ≤ r) (hrR : r < R) {z : ℂ} (hz : ‖z - c‖ ≤ r) :
    ‖F z‖ ≤ 2 * M * r / (R - r) + ‖F c‖ * (R + r) / (R - r) := by
  have hR : 0 < R := by linarith
  have hmem : ∀ w : ℂ, w ∈ ball (0 : ℂ) R → c + w ∈ ball c R := by
    intro w hw
    simpa [mem_ball, dist_eq_norm] using hw
  have hG : DifferentiableOn ℂ (fun w => F (c + w)) (ball 0 R) := by
    intro w hw
    exact ((hF _ (hmem w hw)).differentiableAt (isOpen_ball.mem_nhds (hmem w hw))).comp w
      (differentiableAt_id.const_add c) |>.differentiableWithinAt
  have hzc : z - c ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right]; linarith
  have hbc := Complex.borelCaratheodory hM hG (fun w hw => hre _ (hmem w hw)) hR hzc
  simp only [add_sub_cancel, add_zero] at hbc
  have hx0 : 0 ≤ ‖z - c‖ := norm_nonneg _
  have hRr : 0 < R - r := by linarith
  have hRx : 0 < R - ‖z - c‖ := by linarith
  refine hbc.trans (add_le_add ?_ ?_)
  · rw [div_le_div_iff₀ hRx hRr]
    have : 0 ≤ 2 * M := by positivity
    nlinarith [mul_nonneg (mul_nonneg this hR.le) (sub_nonneg.mpr hz)]
  · rw [div_le_div_iff₀ hRx hRr]
    have h0 : 0 ≤ ‖F c‖ := norm_nonneg _
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr hz), mul_nonneg h0 hR.le]

/-- Hadamard's three-circles theorem for a function holomorphic on a ball B(c,R), from
    Mathlib's three-lines theorem applied to w ↦ F(c + e^w) on the strip
    log r₁ ≤ Re w ≤ log r₃. -/
theorem threeCircles_M8 {F : ℂ → ℂ} {c : ℂ} {R r1 r3 M1 M3 : ℝ} (hr1 : 0 < r1)
    (h13 : r1 < r3) (h3R : r3 < R) (hF : DifferentiableOn ℂ F (ball c R))
    (hM1 : ∀ z : ℂ, ‖z - c‖ ≤ r1 → ‖F z‖ ≤ M1) (hM3 : ∀ z : ℂ, ‖z - c‖ ≤ r3 → ‖F z‖ ≤ M3)
    {z : ℂ} (hz1 : r1 ≤ ‖z - c‖) (hz3 : ‖z - c‖ ≤ r3) :
    ‖F z‖ ≤ M1 ^ (1 - (Real.log ‖z - c‖ - Real.log r1) / (Real.log r3 - Real.log r1)) *
      M3 ^ ((Real.log ‖z - c‖ - Real.log r1) / (Real.log r3 - Real.log r1)) := by
  set l := Real.log r1 with hl
  set u := Real.log r3 with hu
  have hlu : l < u := Real.log_lt_log hr1 h13
  have hr3 : 0 < r3 := hr1.trans h13
  have hzc : z - c ≠ 0 := by
    intro h; rw [h, norm_zero] at hz1; linarith
  have hnorm : ∀ w : ℂ, ‖(c + Complex.exp w) - c‖ = Real.exp w.re := by
    intro w; rw [add_sub_cancel_left, Complex.norm_exp]
  have hle : ∀ w : ℂ, w.re ≤ u → ‖(c + Complex.exp w) - c‖ ≤ r3 := by
    intro w hw
    rw [hnorm]
    calc Real.exp w.re ≤ Real.exp u := Real.exp_le_exp.mpr hw
      _ = r3 := Real.exp_log hr3
  have hdiff : ∀ w : ℂ, w.re ≤ u → DifferentiableAt ℂ (fun w => F (c + Complex.exp w)) w := by
    intro w hw
    have hm : c + Complex.exp w ∈ ball c R := by
      rw [mem_ball, dist_eq_norm]; exact (hle w hw).trans_lt h3R
    exact ((hF _ hm).differentiableAt (isOpen_ball.mem_nhds hm)).comp w
      ((Complex.differentiableAt_exp).const_add c)
  have hclosed : IsClosed {w : ℂ | w.re ≤ u} := isClosed_le Complex.continuous_re continuous_const
  have hd : DiffContOnCl ℂ (fun w => F (c + Complex.exp w))
      (Complex.HadamardThreeLines.verticalStrip l u) := by
    refine ⟨fun w hw => (hdiff w (le_of_lt hw.2)).differentiableWithinAt, ?_⟩
    have hsub : closure (Complex.HadamardThreeLines.verticalStrip l u) ⊆ {w : ℂ | w.re ≤ u} :=
      closure_minimal (fun w hw => le_of_lt hw.2) hclosed
    exact fun w hw => (hdiff w (hsub hw)).continuousAt.continuousWithinAt
  have hB : BddAbove ((norm ∘ fun w => F (c + Complex.exp w)) ''
      Complex.HadamardThreeLines.verticalClosedStrip l u) := by
    refine ⟨M3, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hM3 _ (hle w hw.2)
  have ha : ∀ w ∈ Complex.re ⁻¹' {l}, ‖F (c + Complex.exp w)‖ ≤ M1 := by
    intro w hw
    apply hM1
    rw [hnorm]
    have : w.re = l := hw
    rw [this, hl, Real.exp_log hr1]
  have hb : ∀ w ∈ Complex.re ⁻¹' {u}, ‖F (c + Complex.exp w)‖ ≤ M3 := by
    intro w hw
    exact hM3 _ (hle w (le_of_eq hw))
  set w0 := Complex.log (z - c) with hw0
  have hw0e : Complex.exp w0 = z - c := Complex.exp_log hzc
  have hw0re : w0.re = Real.log ‖z - c‖ := Complex.log_re _
  have hw0mem : w0 ∈ Complex.HadamardThreeLines.verticalClosedStrip l u := by
    have h : w0.re ∈ Icc l u := by
      rw [hw0re]
      exact ⟨Real.log_le_log hr1 hz1, Real.log_le_log (hr1.trans_le hz1) hz3⟩
    exact h
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' hlu hw0mem
    hd hB ha hb
  rw [hw0e, add_sub_cancel, hw0re] at key
  exact key

/-- Interpolation monotonicity: for 0 < a ≤ b and θ ≤ θ', a^{1−θ}b^θ ≤ a^{1−θ'}b^{θ'}. -/
theorem interp_mono_M8 {a b θ θ' : ℝ} (ha : 0 < a) (hab : a ≤ b) (hθ : θ ≤ θ') :
    a ^ (1 - θ) * b ^ θ ≤ a ^ (1 - θ') * b ^ θ' := by
  have hb : 0 < b := ha.trans_le hab
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, Real.rpow_def_of_pos ha,
    Real.rpow_def_of_pos hb, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have := Real.log_le_log ha hab
  nlinarith

/-- Young's inequality in the form a^{1−θ}b^θ ≤ κb + a κ^{−θ/(1−θ)} (0 ≤ θ < 1, κ > 0). -/
theorem young_M8 {a b θ κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hκ : 0 < κ) : a ^ (1 - θ) * b ^ θ ≤ κ * b + a * κ ^ (-(θ / (1 - θ))) := by
  have h1θ : 0 < 1 - θ := by linarith
  set p1 := a * κ ^ (-(θ / (1 - θ))) with hp1
  set p2 := κ * b with hp2
  have hp1pos : 0 < p1 := by positivity
  have hp2pos : 0 < p2 := by positivity
  have hY := Real.geom_mean_le_arith_mean2_weighted h1θ.le hθ0 hp1pos.le hp2pos.le
    (by ring : (1 - θ) + θ = 1)
  have hid : p1 ^ (1 - θ) * p2 ^ θ = a ^ (1 - θ) * b ^ θ := by
    rw [Real.rpow_def_of_pos hp1pos, Real.rpow_def_of_pos hp2pos, Real.rpow_def_of_pos ha,
      Real.rpow_def_of_pos hb, ← Real.exp_add, ← Real.exp_add, hp1, hp2,
      Real.log_mul ha.ne' (by positivity), Real.log_mul hκ.ne' hb.ne',
      Real.log_rpow hκ]
    congr 1
    field_simp
    ring
  rw [hid] at hY
  calc a ^ (1 - θ) * b ^ θ ≤ (1 - θ) * p1 + θ * p2 := hY
    _ ≤ p2 + p1 := by nlinarith
    _ = κ * b + a * κ ^ (-(θ / (1 - θ))) := by rw [hp1, hp2]

/-- ‖Log w‖ ≤ |log ‖w‖| + π. -/
theorem norm_log_le_M8 (w : ℂ) : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + Real.pi := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im]
  exact add_le_add le_rfl (Complex.abs_arg_le_pi w)

/-- **The core of Titchmarsh §14.2 (Borel–Carathéodory and three circles), abstract form.**
    Let 0 < ε ≤ 1, η > 0, B > 0. There is C = C(ε, η, B) such that for every f
    holomorphic and zero-free on B(c, 3/2 − ε/4) with ‖f‖ ≤ e^A there (A > 0), ‖f‖ ≤ e^B on
    B(c, 3/4) and ‖f(c)‖ ≥ e^{−B}, one has |log ‖f(z)‖| ≤ ηA + C for ‖z − c‖ ≤ 3/2 − ε. -/
theorem lindelof_core_M8 {ε η B : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hB : 0 < B) :
    ∃ C : ℝ, ∀ (f : ℂ → ℂ) (c : ℂ) (A : ℝ), 0 < A →
      DifferentiableOn ℂ f (ball c (3 / 2 - ε / 4)) →
      (∀ z ∈ ball c (3 / 2 - ε / 4), f z ≠ 0) →
      (∀ z ∈ ball c (3 / 2 - ε / 4), ‖f z‖ ≤ Real.exp A) →
      (∀ z ∈ ball c (3 / 4), ‖f z‖ ≤ Real.exp B) →
      Real.exp (-B) ≤ ‖f c‖ →
      ∀ z : ℂ, ‖z - c‖ ≤ 3 / 2 - ε → |Real.log ‖f z‖| ≤ η * A + C := by
  -- the radii
  set R3 : ℝ := 3 / 2 - ε / 4 with hR3
  set r3 : ℝ := 3 / 2 - ε / 2 with hr3
  set ρm : ℝ := 3 / 2 - ε with hρm
  set M1 : ℝ := 4 * B + 5 * (B + Real.pi) with hM1
  set α : ℝ := 12 / ε with hα
  set β : ℝ := 12 / ε * (B + Real.pi) + M1 with hβ
  set θs : ℝ := (Real.log ρm - Real.log (1 / 2)) / (Real.log r3 - Real.log (1 / 2)) with hθs
  set κ : ℝ := η / α with hκ
  have hM1pos : 0 < M1 := by have := Real.pi_pos; positivity
  have hαpos : 0 < α := by positivity
  have hκpos : 0 < κ := by positivity
  have hρm1 : 1 / 2 ≤ ρm := by linarith
  have hρm3 : ρm < r3 := by linarith
  have hlog13 : Real.log (1 / 2) < Real.log r3 :=
    Real.log_lt_log (by norm_num) (by linarith)
  have hθs0 : 0 ≤ θs := div_nonneg (sub_nonneg.mpr (Real.log_le_log (by norm_num) hρm1))
    (by linarith)
  have hθs1 : θs < 1 := by
    rw [div_lt_one (by linarith)]
    have := Real.log_lt_log (by linarith) hρm3
    linarith
  refine ⟨κ * β + M1 * κ ^ (-(θs / (1 - θs))) + M1, ?_⟩
  intro f c A hA hfd hnz hfA hfB hfc z hz
  have hR3pos : 0 < R3 := by linarith
  obtain ⟨F, hFd, hFc, hFexp⟩ := exists_log_ball_M8 hfd hnz hR3pos
  -- Re F = log ‖f‖
  have hre : ∀ w ∈ ball c R3, (F w).re = Real.log ‖f w‖ := by
    intro w hw
    rw [← hFexp w hw, Complex.norm_exp, Real.log_exp]
  have hc3 : c ∈ ball c R3 := mem_ball_self hR3pos
  have hfc0 : 0 < ‖f c‖ := (Real.exp_pos _).trans_le hfc
  have hfcB : ‖f c‖ ≤ Real.exp B := hfB c (mem_ball_self (by norm_num))
  have hlogc : |Real.log ‖f c‖| ≤ B := by
    rw [abs_le]
    constructor
    · have := Real.log_le_log (Real.exp_pos _) hfc
      rw [Real.log_exp] at this; linarith
    · have := Real.log_le_log hfc0 hfcB
      rwa [Real.log_exp] at this
  have hFc' : ‖F c‖ ≤ B + Real.pi := by
    rw [hFc]; have := norm_log_le_M8 (f c); linarith
  -- Borel–Carathéodory on B(c, R3), radius r3
  have hM3 : ∀ w : ℂ, ‖w - c‖ ≤ r3 → ‖F w‖ ≤ α * A + (β - M1) := by
    intro w hw
    have hbc := borelCaratheodory_ball_M8 hA hFd (fun v hv => by
        rw [hre v hv]
        have h0 : 0 < ‖f v‖ := norm_pos_iff.mpr (hnz v hv)
        have := Real.log_le_log h0 (hfA v hv)
        rwa [Real.log_exp] at this)
      (by linarith : (0 : ℝ) ≤ r3) (by linarith : r3 < R3) hw
    have hd : R3 - r3 = ε / 4 := by rw [hR3, hr3]; ring
    rw [hd] at hbc
    refine hbc.trans ?_
    have e1 : 2 * A * r3 / (ε / 4) ≤ α * A := by
      rw [hα, div_le_iff₀ (by positivity)]
      have : 12 / ε * A * (ε / 4) = 3 * A := by field_simp; ring
      rw [this]; nlinarith
    have e2 : ‖F c‖ * (R3 + r3) / (ε / 4) ≤ 12 / ε * (B + Real.pi) := by
      rw [div_le_iff₀ (by positivity)]
      have : 12 / ε * (B + Real.pi) * (ε / 4) = 3 * (B + Real.pi) := by field_simp; ring
      rw [this]
      have h0 : 0 ≤ ‖F c‖ := norm_nonneg _
      have : R3 + r3 ≤ 3 := by linarith
      nlinarith
    rw [hβ]; linarith
  -- Borel–Carathéodory on B(c, 3/4), radius 1/2
  have hM1b : ∀ w : ℂ, ‖w - c‖ ≤ 1 / 2 → ‖F w‖ ≤ M1 := by
    intro w hw
    have hsub : ball c (3 / 4) ⊆ ball c R3 := ball_subset_ball (by linarith)
    have hbc := borelCaratheodory_ball_M8 hB (hFd.mono hsub) (fun v hv => by
        rw [hre v (hsub hv)]
        have h0 : 0 < ‖f v‖ := norm_pos_iff.mpr (hnz v (hsub hv))
        have := Real.log_le_log h0 (hfB v hv)
        rwa [Real.log_exp] at this)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 3 / 4) hw
    refine hbc.trans ?_
    rw [hM1]
    have : ‖F c‖ * (3 / 4 + 1 / 2) / (3 / 4 - 1 / 2) = 5 * ‖F c‖ := by ring
    rw [this]
    have : 2 * B * (1 / 2) / (3 / 4 - 1 / 2) = 4 * B := by ring
    rw [this]
    linarith
  -- the bound for ‖F z‖
  have hFz : ‖F z‖ ≤ κ * (α * A + β) + M1 * κ ^ (-(θs / (1 - θs))) + M1 := by
    have hκb : 0 ≤ κ * (α * A + β) := by positivity
    have hpow : 0 ≤ M1 * κ ^ (-(θs / (1 - θs))) := by positivity
    rcases le_or_gt ‖z - c‖ (1 / 2) with hz1 | hz1
    · have := hM1b z hz1; linarith
    · -- three circles with M3' = αA + β ≥ M1
      set M3' : ℝ := α * A + β with hM3'
      have hM13 : M1 ≤ M3' := by rw [hM3', hβ]; have : 0 ≤ α * A := by positivity
                                 have : 0 ≤ 12 / ε * (B + Real.pi) := by
                                   have := Real.pi_pos; positivity
                                 linarith
      have h3c := threeCircles_M8 (F := F) (c := c) (R := R3) (r1 := 1 / 2) (r3 := r3)
        (M1 := M1) (M3 := M3') (by norm_num) (by linarith) (by linarith) hFd hM1b
        (fun w hw => (hM3 w hw).trans (by linarith)) hz1.le (hz.trans hρm3.le)
      set θ := (Real.log ‖z - c‖ - Real.log (1 / 2)) / (Real.log r3 - Real.log (1 / 2))
        with hθ
      have hθθ : θ ≤ θs := by
        rw [hθ, hθs]
        apply div_le_div_of_nonneg_right _ (by linarith)
        have := Real.log_le_log (by linarith) hz
        linarith
      have h1 := interp_mono_M8 hM1pos hM13 hθθ
      have h2 := young_M8 hM1pos (hM1pos.trans_le hM13) hθs0 hθs1 hκpos
      linarith
  -- conclusion
  have hz3 : z ∈ ball c R3 := by
    rw [mem_ball, dist_eq_norm]; linarith
  have hlog : |Real.log ‖f z‖| ≤ ‖F z‖ := by
    rw [← hre z hz3]; exact Complex.abs_re_le_norm _
  have : κ * (α * A + β) = η * A + κ * β := by
    rw [hκ]; field_simp
  linarith

end ZetaGap.Paper1
