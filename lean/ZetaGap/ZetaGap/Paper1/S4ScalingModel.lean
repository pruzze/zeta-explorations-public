/-
  ZetaGap/Paper1/S4ScalingModel.lean -- the models Z₀^{(ν)} of Z^{(ν)} and the identity
  (eq:H) of paper 1 (Section 4.5, lines 1270-1281 of
  `after-grh/paper1-arxiv/cgg-family-arxiv.tex`; milestone M6e).

    Z₀^{(1)} = x(w+α)(w+β) / ((x+α)(x+β)(w−x)w),
    Z₀^{(2)} = x(x+w')(w+α)(w+β)(w+γ) / ((x+α)(x+β)(x+γ)(w−x)w(w+w')),
    H₁ := ∂_α∂_β Z₀^{(1)}|₀ = 1/x³ − 1/(x²w),
    H₂ := ∂_α∂_β∂_γ Z₀^{(2)}|₀ = −(x+w')(w−x)²/(x⁵w(w+w')).

  Proof as in the paper: Z₀^{(ν)} = K·g(α)g(β)(g(γ)) with g(η) = (w+η)/(x+η) and
  g'(0) = (x−w)/x² (line 1275: "∂_η[(w+η)/(x+η)]_{η=0} = (x−w)/x²"). The factorisation holds
  for all α, β, γ in Lean (both sides are 0 where a denominator vanishes), so the derivatives
  are computed without neighbourhood arguments. Hypotheses: x ≠ 0, w ≠ 0, w ≠ x (and
  w + w' ≠ 0 for H₂), the points where the paper's rational functions are defined; at the
  excluded points Lean's division by zero makes the two sides differ (e.g. w = 0).

  These are the model functions of the proof of Lemma lem:scaling (not proved in M6e).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import Mathlib
import ZetaGap.Prelude.RealIrreducible

namespace ZetaGap.Paper1

/-- Z₀^{(1)} (line 1272). -/
noncomputable def Z0m1 (x w α β : ℂ) : ℂ :=
  x * (w + α) * (w + β) / ((x + α) * (x + β) * (w - x) * w)

/-- Z₀^{(2)} (lines 1273-1274). -/
noncomputable def Z0m2 (x w w' α β γ : ℂ) : ℂ :=
  x * (x + w') * (w + α) * (w + β) * (w + γ) /
    ((x + α) * (x + β) * (x + γ) * (w - x) * w * (w + w'))

/-- H₁ (eq:H), line 1277. -/
noncomputable def H1m (x w : ℂ) : ℂ := 1 / x ^ 3 - 1 / (x ^ 2 * w)

/-- H₂ (eq:H), lines 1278-1279. -/
noncomputable def H2m (x w w' : ℂ) : ℂ := -((x + w') * (w - x) ^ 2 / (x ^ 5 * w * (w + w')))

/-- g(η) = (w+η)/(x+η) has derivative (x−w)/x² at η = 0 (line 1275). -/
theorem hasDerivAt_scalingModel_g {x w : ℂ} (hx : x ≠ 0) :
    HasDerivAt (fun η : ℂ => (w + η) / (x + η)) ((x - w) / x ^ 2) 0 := by
  have h1 : HasDerivAt (fun η : ℂ => w + η) 1 0 := (hasDerivAt_id' (0 : ℂ)).const_add w
  have h2 : HasDerivAt (fun η : ℂ => x + η) 1 0 := (hasDerivAt_id' (0 : ℂ)).const_add x
  have h := h1.fun_div h2 (by simpa using hx)
  have e : (1 * (x + 0) - (w + 0) * 1) / (x + 0) ^ 2 = (x - w) / x ^ 2 := by ring
  rwa [e] at h

/-- **(eq:H), H₁** (line 1277): ∂_β∂_α Z₀^{(1)} at α = β = 0 equals 1/x³ − 1/(x²w). -/
theorem eqH1 {x w : ℂ} (hx : x ≠ 0) (hw : w ≠ 0) (hwx : w ≠ x) :
    deriv (fun β => deriv (fun α => Z0m1 x w α β) 0) 0 = H1m x w := by
  set g : ℂ → ℂ := fun η => (w + η) / (x + η) with hg
  have hfac : ∀ α β, Z0m1 x w α β = x / ((w - x) * w) * g α * g β := by
    intro α β; simp only [Z0m1, hg]; field_simp
  have hd := hasDerivAt_scalingModel_g (w := w) hx
  have h1 : ∀ β, deriv (fun α => Z0m1 x w α β) 0 = x / ((w - x) * w) * ((x - w) / x ^ 2) * g β := by
    intro β
    simp_rw [hfac]
    exact ((hd.const_mul (x / ((w - x) * w))).mul_const (g β)).deriv
  simp_rw [h1]
  rw [(hd.const_mul (x / ((w - x) * w) * ((x - w) / x ^ 2))).deriv]
  unfold H1m
  have : w - x ≠ 0 := sub_ne_zero.mpr hwx
  field_simp
  ring

/-- **(eq:H), H₂** (lines 1278-1279): ∂_γ∂_β∂_α Z₀^{(2)} at α = β = γ = 0 equals
    −(x+w')(w−x)²/(x⁵w(w+w')). -/
theorem eqH2 {x w w' : ℂ} (hx : x ≠ 0) (hw : w ≠ 0) (hwx : w ≠ x) (hww : w + w' ≠ 0) :
    deriv (fun γ => deriv (fun β => deriv (fun α => Z0m2 x w w' α β γ) 0) 0) 0 =
      H2m x w w' := by
  set g : ℂ → ℂ := fun η => (w + η) / (x + η) with hg
  set K : ℂ := x * (x + w') / ((w - x) * w * (w + w')) with hK
  have hfac : ∀ α β γ, Z0m2 x w w' α β γ = K * g α * g β * g γ := by
    intro α β γ; simp only [Z0m2, hg, hK]; field_simp
  have hd := hasDerivAt_scalingModel_g (w := w) hx
  set d : ℂ := (x - w) / x ^ 2 with hdd
  have h1 : ∀ β γ, deriv (fun α => Z0m2 x w w' α β γ) 0 = K * d * g β * g γ := by
    intro β γ
    simp_rw [hfac]
    exact (((hd.const_mul K).mul_const (g β)).mul_const (g γ)).deriv
  simp_rw [h1]
  have h2 : ∀ γ, deriv (fun β => K * d * g β * g γ) 0 = K * d * d * g γ := by
    intro γ
    exact ((hd.const_mul (K * d)).mul_const (g γ)).deriv
  simp_rw [h2]
  rw [(hd.const_mul (K * d * d)).deriv]
  unfold H2m
  rw [hK, hdd]
  have : w - x ≠ 0 := sub_ne_zero.mpr hwx
  field_simp
  ring

end ZetaGap.Paper1
