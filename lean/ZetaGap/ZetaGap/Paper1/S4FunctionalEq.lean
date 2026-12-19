/-
  ZetaGap/Paper1/S4FunctionalEq.lean -- the Gauss-sum form (eq:X) of X(1−s, χ̄)
  (paper 1, lines 185-188; milestone M6a):

      X(1−s, χ̄) = τ(χ̄) q^{s−1} (2π)^{−s} Γ(s) (e^{−πis/2} + χ(−1) e^{πis/2}).

  M3a's `Xbar χ s` is the Gamma-quotient form ε(χ̄) q^{s−1/2} Γ_ℝ(s+κ)/Γ_ℝ(1−s+κ) with
  Mathlib's `rootNumber χ⁻¹ = τ(χ̄) / i^κ / q^{1/2}`. The two forms agree by Legendre's
  duplication formula and Euler's reflection formula:
      Γ_ℝ(s)/Γ_ℝ(1−s)   = 2 (2π)^{−s} Γ(s) cos(πs/2),
      Γ_ℝ(s+1)/Γ_ℝ(2−s) = 2 (2π)^{−s} Γ(s) sin(πs/2),
  and i^{−1}·2 sin(πs/2) = e^{−iπs/2} − e^{iπs/2}. The identities are stated for Re s > 0
  (where Γ(s) has no pole; Mathlib's `Gamma` is 0 at the poles, and for Re s > 0 the only
  junk value, 1/Γ_ℝ(1−s+κ) = 0 at s = 1+κ+2m, is matched by cos resp. sin vanishing there).
  Proposition prop:exact (lines 778-803) uses the identity on Re s = 3/2.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.ContourDefs

open DirichletCharacter Complex

namespace ZetaGap.Paper1

/-! ## The Gamma-function identities -/

/-- (2π)^{−s} in the repo's exp·log convention. -/
theorem twoPiPow_eq (s : ℂ) :
    Complex.exp (-s * (Real.log (2 * Real.pi) : ℂ)) =
      Complex.exp (-s * (Real.log 2 : ℂ)) * Complex.exp (-s * (Real.log Real.pi : ℂ)) := by
  rw [← Complex.exp_add, Real.log_mul (by norm_num) Real.pi_pos.ne']
  congr 1; push_cast; ring

/-- The π-power bookkeeping: π^{−s/2} / π^{−(1−s)/2} · 2^{1−s} · √π / π = 2 (2π)^{−s}. -/
theorem pi_power_identity (s : ℂ) :
    (Real.pi : ℂ) ^ (-s / 2) / (Real.pi : ℂ) ^ (-(1 - s) / 2) * (2 : ℂ) ^ (1 - s) *
        ((Real.sqrt Real.pi : ℝ) : ℂ) / (Real.pi : ℂ) =
      2 * Complex.exp (-s * (Real.log (2 * Real.pi) : ℂ)) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hlogπ : Complex.log (Real.pi : ℂ) = (Real.log Real.pi : ℂ) :=
    (Complex.ofReal_log Real.pi_pos.le).symm
  have hlog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)]
  have hsqrt : ((Real.sqrt Real.pi : ℝ) : ℂ) = Complex.exp ((Real.log Real.pi : ℂ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos, Complex.ofReal_exp]
    congr 1; push_cast; ring
  have hπexp : (Real.pi : ℂ) = Complex.exp (Real.log Real.pi : ℂ) := by
    rw [Complex.ofReal_log Real.pi_pos.le, Complex.exp_log hπ]
  rw [Complex.cpow_def_of_ne_zero hπ, Complex.cpow_def_of_ne_zero hπ,
    Complex.cpow_def_of_ne_zero (two_ne_zero), hlogπ, hlog2, hsqrt, twoPiPow_eq]
  conv_rhs => rw [show (2 : ℂ) = Complex.exp (Real.log 2 : ℂ) by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]]
  conv_lhs => rw [hπexp]
  rw [← Complex.exp_sub, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1; ring

/-- Γ_ℝ(s)/Γ_ℝ(1−s) = 2 (2π)^{−s} Γ(s) cos(πs/2) for Re s > 0 (the even case of (eq:X)). -/
theorem Gammaℝ_div_Gammaℝ_one_sub {s : ℂ} (hs : 0 < s.re) :
    Gammaℝ s / Gammaℝ (1 - s) =
      2 * Complex.exp (-s * (Real.log (2 * Real.pi) : ℂ)) * Complex.Gamma s *
        Complex.cos (Real.pi * s / 2) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  -- the three Gamma values
  set A := Complex.Gamma (s / 2) with hA
  set B := Complex.Gamma ((1 - s) / 2) with hB
  set C := Complex.Gamma (s / 2 + 1 / 2) with hC
  have hC0 : C ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hA0 : A ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  -- duplication: A C = Γ(s) 2^{1−s} √π
  have hdup : A * C = Complex.Gamma s * (2 : ℂ) ^ (1 - s) * ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    have := Complex.Gamma_mul_Gamma_add_half (s / 2)
    rw [show 2 * (s / 2) = s by ring] at this
    exact this
  -- reflection at (1+s)/2: C B = π / cos(πs/2)
  have hrefl : C * B = (Real.pi : ℂ) / Complex.cos (Real.pi * s / 2) := by
    have := Complex.Gamma_mul_Gamma_one_sub (s / 2 + 1 / 2)
    rw [show 1 - (s / 2 + 1 / 2) = (1 - s) / 2 by ring,
      show (Real.pi : ℂ) * (s / 2 + 1 / 2) = Real.pi * s / 2 + Real.pi / 2 by ring,
      Complex.sin_add_pi_div_two] at this
    exact this
  -- the quotient A / B
  have hAB : A / B = Complex.Gamma s * (2 : ℂ) ^ (1 - s) * ((Real.sqrt Real.pi : ℝ) : ℂ) *
      Complex.cos (Real.pi * s / 2) / Real.pi := by
    by_cases hB0 : B = 0
    · have hcos : Complex.cos (Real.pi * s / 2) = 0 := by
        rw [hB0, mul_zero, eq_comm, div_eq_zero_iff] at hrefl
        exact hrefl.resolve_left hπ
      rw [hB0, hcos]; simp
    · have hcos : Complex.cos (Real.pi * s / 2) ≠ 0 := by
        intro h
        rw [h, div_zero] at hrefl
        exact mul_ne_zero hC0 hB0 hrefl
      have : A / B = (A * C) / (C * B) := by field_simp
      rw [this, hdup, hrefl]
      field_simp
  -- assemble
  unfold Gammaℝ
  rw [show (-(1 - s) / 2 : ℂ) = -(1 - s) / 2 by ring]
  have key := pi_power_identity s
  calc (Real.pi : ℂ) ^ (-s / 2) * A / ((Real.pi : ℂ) ^ (-(1 - s) / 2) * B)
      = ((Real.pi : ℂ) ^ (-s / 2) / (Real.pi : ℂ) ^ (-(1 - s) / 2)) * (A / B) := by
        have h1 : (Real.pi : ℂ) ^ (-(1 - s) / 2) ≠ 0 := by
          rw [Complex.cpow_def_of_ne_zero hπ]; exact Complex.exp_ne_zero _
        by_cases hB0 : B = 0
        · rw [hB0]; simp
        · field_simp
    _ = ((Real.pi : ℂ) ^ (-s / 2) / (Real.pi : ℂ) ^ (-(1 - s) / 2) * (2 : ℂ) ^ (1 - s) *
          ((Real.sqrt Real.pi : ℝ) : ℂ) / (Real.pi : ℂ)) * Complex.Gamma s *
          Complex.cos (Real.pi * s / 2) := by
        rw [hAB]; field_simp
    _ = _ := by rw [key]

/-- Γ_ℝ(s+1)/Γ_ℝ(2−s) = 2 (2π)^{−s} Γ(s) sin(πs/2) for Re s > 0 (the odd case of (eq:X)). -/
theorem Gammaℝ_add_one_div_Gammaℝ_two_sub {s : ℂ} (hs : 0 < s.re) :
    Gammaℝ (s + 1) / Gammaℝ (2 - s) =
      2 * Complex.exp (-s * (Real.log (2 * Real.pi) : ℂ)) * Complex.Gamma s *
        Complex.sin (Real.pi * s / 2) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  set A := Complex.Gamma (s / 2) with hA
  set B := Complex.Gamma ((2 - s) / 2) with hB
  set C := Complex.Gamma ((s + 1) / 2) with hC
  have hA0 : A ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hC0 : C ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  -- duplication: A C = Γ(s) 2^{1−s} √π
  have hdup : A * C = Complex.Gamma s * (2 : ℂ) ^ (1 - s) * ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    have := Complex.Gamma_mul_Gamma_add_half (s / 2)
    rw [show 2 * (s / 2) = s by ring, show s / 2 + 1 / 2 = (s + 1) / 2 by ring] at this
    exact this
  -- reflection at s/2: A B = π / sin(πs/2)
  have hrefl : A * B = (Real.pi : ℂ) / Complex.sin (Real.pi * s / 2) := by
    have := Complex.Gamma_mul_Gamma_one_sub (s / 2)
    rw [show 1 - s / 2 = (2 - s) / 2 by ring,
      show (Real.pi : ℂ) * (s / 2) = Real.pi * s / 2 by ring] at this
    exact this
  have hCB : C / B = Complex.Gamma s * (2 : ℂ) ^ (1 - s) * ((Real.sqrt Real.pi : ℝ) : ℂ) *
      Complex.sin (Real.pi * s / 2) / Real.pi := by
    by_cases hB0 : B = 0
    · have hsin : Complex.sin (Real.pi * s / 2) = 0 := by
        rw [hB0, mul_zero, eq_comm, div_eq_zero_iff] at hrefl
        exact hrefl.resolve_left hπ
      rw [hB0, hsin]; simp
    · have hsin : Complex.sin (Real.pi * s / 2) ≠ 0 := by
        intro h
        rw [h, div_zero] at hrefl
        exact mul_ne_zero hA0 hB0 hrefl
      have : C / B = (A * C) / (A * B) := by field_simp
      rw [this, hdup, hrefl]
      field_simp
  unfold Gammaℝ
  have key := pi_power_identity s
  have hpow : (Real.pi : ℂ) ^ (-(s + 1) / 2) / (Real.pi : ℂ) ^ (-(2 - s) / 2) =
      (Real.pi : ℂ) ^ (-s / 2) / (Real.pi : ℂ) ^ (-(1 - s) / 2) := by
    rw [Complex.cpow_def_of_ne_zero hπ, Complex.cpow_def_of_ne_zero hπ,
      Complex.cpow_def_of_ne_zero hπ, Complex.cpow_def_of_ne_zero hπ,
      ← Complex.exp_sub, ← Complex.exp_sub]
    congr 1; ring
  calc (Real.pi : ℂ) ^ (-(s + 1) / 2) * C / ((Real.pi : ℂ) ^ (-(2 - s) / 2) * B)
      = ((Real.pi : ℂ) ^ (-(s + 1) / 2) / (Real.pi : ℂ) ^ (-(2 - s) / 2)) * (C / B) := by
        have h1 : (Real.pi : ℂ) ^ (-(2 - s) / 2) ≠ 0 := by
          rw [Complex.cpow_def_of_ne_zero hπ]; exact Complex.exp_ne_zero _
        by_cases hB0 : B = 0
        · rw [hB0]; simp
        · field_simp
    _ = ((Real.pi : ℂ) ^ (-s / 2) / (Real.pi : ℂ) ^ (-(1 - s) / 2) * (2 : ℂ) ^ (1 - s) *
          ((Real.sqrt Real.pi : ℝ) : ℂ) / (Real.pi : ℂ)) * Complex.Gamma s *
          Complex.sin (Real.pi * s / 2) := by
        rw [hpow, hCB]; field_simp
    _ = _ := by rw [key]

/-! ## (eq:X) in Gauss-sum form -/

variable {q : ℕ} [NeZero q]

/-- `rootNumber χ⁻¹ · q^{s−1/2} = τ(χ̄) q^{s−1} / i^κ` (Mathlib's definition of the root
    number unfolded; `kappa χ⁻¹ = kappa χ`). -/
theorem rootNumber_inv_mul_qpow (χ : DirichletCharacter ℂ q) (s : ℂ) :
    rootNumber χ⁻¹ * (q : ℂ) ^ (s - 1 / 2) =
      gaussSum χ⁻¹ ZMod.stdAddChar * (q : ℂ) ^ (s - 1) / I ^ (kappa χ) := by
  classical
  unfold rootNumber
  have hq0 : (q : ℂ) ≠ 0 := q_ne_zero_C
  have hκ : (if (χ⁻¹).Even then 0 else 1) = kappa χ := by
    unfold kappa DirichletCharacter.Even
    rw [inv_apply_neg_one]
  rw [hκ]
  have hpow : (q : ℂ) ^ (s - 1 / 2) = (q : ℂ) ^ (s - 1) * (q : ℂ) ^ (1 / 2 : ℂ) := by
    rw [← Complex.cpow_add _ _ hq0]; congr 1; ring
  have hI : (I : ℂ) ^ (kappa χ) ≠ 0 := pow_ne_zero _ I_ne_zero
  have hq12 : (q : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := qpow_ne_zero _
  rw [hpow]
  field_simp

/-- **(eq:X)** (lines 185-188): for Re s > 0,
    X(1−s, χ̄) = τ(χ̄) q^{s−1} (2π)^{−s} Γ(s) (e^{−πis/2} + χ(−1) e^{πis/2}),
    with τ(χ̄) = `gaussSum χ⁻¹ ZMod.stdAddChar`, (2π)^{−s} = exp(−s log 2π) and
    q^{s−1} = `(q : ℂ) ^ (s - 1)`. No primitivity is needed for the identity itself
    (both sides are defined for every χ; `Xbar` is the paper's X(1−s,χ̄) by
    `LFunction_one_sub_eq` for primitive χ). -/
theorem Xbar_eq_gauss (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    Xbar χ s = gaussSum χ⁻¹ ZMod.stdAddChar * (q : ℂ) ^ (s - 1) *
      Complex.exp (-s * (Real.log (2 * Real.pi) : ℂ)) * Complex.Gamma s *
        (Complex.exp (-(Real.pi * I * s) / 2) + χ (-1) * Complex.exp (Real.pi * I * s / 2)) := by
  unfold Xbar
  rw [mul_div_assoc, rootNumber_inv_mul_qpow]
  unfold kappa
  by_cases h : χ (-1) = 1
  · simp only [h, ite_true, pow_zero, div_one, Nat.cast_zero, add_zero]
    rw [Gammaℝ_div_Gammaℝ_one_sub hs]
    have hcos := Complex.two_cos (Real.pi * s / 2)
    rw [show -(Real.pi * s / 2) * I = -(Real.pi * I * s) / 2 by ring,
      show Real.pi * s / 2 * I = Real.pi * I * s / 2 by ring] at hcos
    have hcos' : Complex.exp (-(Real.pi * I * s) / 2) + Complex.exp (Real.pi * I * s / 2) =
        2 * Complex.cos (Real.pi * s / 2) := by rw [hcos]; ring
    rw [one_mul, hcos']; ring
  · simp only [h, ite_false, pow_one, Nat.cast_one]
    rw [show (1 : ℂ) - s + 1 = 2 - s by ring, Gammaℝ_add_one_div_Gammaℝ_two_sub hs]
    have hodd : χ (-1) = -1 := by
      rcases χ.even_or_odd with he | ho
      · exact absurd he h
      · exact ho
    have hsin := Complex.two_sin (Real.pi * s / 2)
    rw [show -(Real.pi * s / 2) * I = -(Real.pi * I * s) / 2 by ring,
      show Real.pi * s / 2 * I = Real.pi * I * s / 2 by ring] at hsin
    rw [hodd]
    have hI : (I : ℂ) ≠ 0 := I_ne_zero
    have : Complex.exp (-(Real.pi * I * s) / 2) + -1 * Complex.exp (Real.pi * I * s / 2) =
        2 * Complex.sin (Real.pi * s / 2) / I := by
      rw [hsin, mul_div_cancel_right₀ _ hI]; ring
    rw [this]; ring

end ZetaGap.Paper1
