/-
  ZetaGap/FamilyInputs.lean

  **W2 — the family input bundle** (formalization-plan.md §5, week-one item
  W2; the mitigation of node A5, the `λ(q)`-uniformity spine of H3).

  `FamilyInputsBounded C` is the family analogue of upstream
  `Zeta23.ThmE.PaperInputsChi`: the record of uniform constants/bounds the
  analytic chain consumes, with EVERY constant carried explicitly so that
  it sits OUTSIDE `(q, χ, λ)` — the shape §5 Table 4 needs at `λ = λ(q)`.
  Upstream stops at `GammaFactsChiBounded` / `ChebyshevMertensCoprimeBounded`;
  there is no `PaperInputsChiBounded`.  From this file on, no node may
  introduce a bare `∃ C` that A5 would later have to re-quantify.

  **Vendoring status (report of first contact).**  The plan names five
  upstream inhabitants: `GammaChi.gammaFactsChi_uniform`,
  `localCountChi_uniform_proof`, `mainChi_uniform_aux`,
  `chebyshevMertensCoprimeBounded`, `mv_hilbert`.  None of their files
  (`Zeta23/ThmE/{GammaFactsChiProof,LocalCountChi,MainTermChi,ChebCoprime}.lean`,
  `Zeta23/MV/*`) are in the M0 vendoring — `ZetaGap/Upstream/` carries only
  `Defs`, `Poisson/PaperFT`, `LinAlg/*`, `ZeroSide/RankTraceMult`, `Taper/*`.
  Accordingly this file
  (1) transcribes the *definitions* the five statements elaborate against
      (`ell1q`, `muq`, the finsum count `NcountF`, `MVHilbert`,
      `GammaFactsChiBounded`, `ChebyshevMertensCoprimeBounded`) verbatim
      from upstream tag v1.0 (commit 3635e74, Apache-2.0, Anthropic PBC),
      re-based onto this repo's `ZetaGap.Family` zero set (which is
      definitionally upstream's: same `LFunction`-zero predicate, same
      `analyticOrderAt` multiplicity);
  (2) states the five theorems verbatim as named `Prop`s
      (`GammaUniform`, `LocalCountUniform`, `RvMUniform`, `ChebUniform`,
      `MVUniform`) — the M3 vendoring discharges each by `exact`;
  (3) PROVES the W2 assembly `familyInputsBounded_exists`: the five
      statements produce ONE constant inhabiting `FamilyInputsBounded`
      ("five existing theorems, one max"), via the monotonicity lemmas
      `GammaFactsChiBounded.mono`, `ChebyshevMertensCoprimeBounded.mono`,
      `MVHilbert.mono`, and `FamilyInputsBounded.mono`.

  **Two deliberate deviations from the plan's W2 sketch** (signatures "meant
  to be edited on first contact with the elaborator"):

  * `chebq` carries `C * (1 + log q)²`, not a flat `C`: upstream's
    `chebyshevMertensCoprimeBounded` provides exactly
    `ChebyshevMertensCoprimeBounded q (A·(1+log q)²)` — one absolute `A`,
    with the `(log q)²` prime-power loss explicit.  A flat `C` for all `q`
    is not what upstream proves (and is false for the coprime-restricted
    Mertens asymptotics as `q → ∞`).  The `q`-dependence is therefore
    visible in the TYPE, which is the A5 design rule.
  * the field `one_le : 1 ≤ C` is added (mirroring upstream's
    `1 ≤ A₀` in `localCountChi_uniform_proof`), so consumers never
    re-derive positivity of the bundled constant.

  **Known M3 bridge obligation.**  `NcountF` is upstream `NcountL`
  verbatim (`∑ᶠ` over the zero set); `FamilyTheorem.Ncount` is the same
  count as `∑'`.  They agree once the window-finiteness of the zero set is
  vendored (both junk to `0` otherwise); the bridge lemma belongs to M3,
  not here.
-/
import ZetaGap.FamilyTheorem
import ZetaGap.Upstream.Defs
import ZetaGap.Upstream.ThmE.GammaFactsChiProof
import ZetaGap.Upstream.ThmE.LocalCountChi
import ZetaGap.Upstream.ThmE.MainTermChi
import ZetaGap.Upstream.ThmE.ChebCoprime
import ZetaGap.Upstream.MV.Final

open ArithmeticFunction DirichletCharacter Finset Set
open scoped ComplexConjugate

noncomputable section

namespace ZetaGap.Family

/-! ## 1. The χ-dependent scalars and densities

Transcribed verbatim from `Zeta23/ThmE/Hypotheses.lean` and
`Zeta23/ThmE/Statement.lean` (upstream v1.0). -/

/-- `ℓ_{1,χ} := log(qT/2π) + 2 log 2 − 1`  (upstream `Zeta23.ThmE.ell1q`,
verbatim); for `q = 1` this is the vendored `Zeta23.ell1` (`ell1q_one`). -/
def ell1q (q : ℕ) (T : ℝ) : ℝ := Real.log (q * T / (2 * Real.pi)) + 2 * Real.log 2 - 1

/-- Sanity: at `q = 1` the family scalar is the vendored ζ-scalar. -/
theorem ell1q_one (T : ℝ) : ell1q 1 T = Zeta23.ell1 T := by
  simp [ell1q, Zeta23.ell1, Zeta23.l]

/-- `μ_χ(τ) := (1/2π)[log(q/π) + Re Γ′/Γ(1/4 + κ/2 + iτ/2)]` (upstream
`Zeta23.ThmE.muq`, verbatim), as a function of the parity `κ ∈ {0,1}`
(`κ = (1−χ(−1))/2`) and the modulus `q`.  For `κ = 0, q = 1` this is the
vendored `Zeta23.mu` (`muq_zero_one`).  Γ′/Γ = `Complex.digamma`. -/
def muq (κ : ℕ) (q : ℕ) (τ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    (Real.log (q / Real.pi) + (Complex.digamma (1 / 4 + (κ : ℂ) / 2 + Complex.I * τ / 2)).re)

/-- Sanity: at `κ = 0, q = 1` the family density is the vendored ζ-density
(`log(1/π) = −log π`). -/
theorem muq_zero_one (τ : ℝ) : muq 0 1 τ = Zeta23.mu τ := by
  simp only [muq, Zeta23.mu, Nat.cast_zero, Nat.cast_one, zero_div, add_zero]
  rw [show Real.log (1 / Real.pi) = -Real.log Real.pi by rw [one_div, Real.log_inv]]
  ring

/-- `N_χ(T₁,T₂)` with multiplicity, in upstream's shape (upstream
`Zeta23.ThmE.NcountL`, verbatim: `∑ᶠ` over the zero set — definitionally the
same zero set and multiplicity as `Family.zerosIn`/`Family.zeroMult`, which
are upstream's `zerosInL`/`zeroMultL`).  The `∑ᶠ = ∑'` bridge to
`Family.Ncount` is an M3 obligation (window-finiteness of the zero set). -/
def NcountF (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T₁ T₂ : ℝ) : ℕ :=
  ∑ᶠ ρ ∈ zerosIn q χ T₁ T₂, zeroMult q χ ρ

/-! ## 2. The uniform input predicates

Each carries its constant as an explicit parameter — no `∃` inside anything
quantified over `(q, χ)`. -/

/-- The Montgomery–Vaughan weighted Hilbert inequality with constant `C`
(upstream `Zeta23.MVHilbert`, verbatim): for distinct frequencies with
admissible spacing weights `0 < δ r ≤ |freq r − freq s|`,
`|Σ_{r≠s} x_r conj(z_s)/(λ_r − λ_s)| ≤ C (Σ|x|²/δ)^{1/2} (Σ|z|²/δ)^{1/2}`.
Character-blind, hence trivially `q`-uniform. -/
def MVHilbert (C : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (freq δ : ι → ℝ) (x z : ι → ℂ),
    Function.Injective freq → (∀ r, 0 < δ r) → (∀ r s, r ≠ s → δ r ≤ |freq r - freq s|) →
    ‖∑ r, ∑ s, if r = s then (0 : ℂ) else x r * conj (z s) / ((freq r - freq s : ℝ) : ℂ)‖
      ≤ C * Real.sqrt (∑ r, ‖x r‖ ^ 2 / δ r) * Real.sqrt (∑ r, ‖z r‖ ^ 2 / δ r)

/-- Raising the constant preserves `MVHilbert`. -/
theorem MVHilbert.mono {C C' : ℝ} (h : MVHilbert C) (hCC' : C ≤ C') : MVHilbert C' := by
  intro ι _ _ freq δ x z hinj hδ hsep
  refine (h ι freq δ x z hinj hδ hsep).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCC' (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

/-- H-Γ(χ) with all constants and thresholds bounded by `C` (upstream
`Zeta23.ThmE.GammaFactsChiBounded`, verbatim): evenness, smoothness and
monotonicity of `μ_χ`, the Stirling asymptotic and derivative bound on
`|τ| ≥ 1`, and the two `∫_T^{2T}` moment asymptotics against `ell1q`. -/
structure GammaFactsChiBounded (κ q : ℕ) (C : ℝ) : Prop where
  even : ∀ τ : ℝ, muq κ q (-τ) = muq κ q τ
  smooth : ContDiff ℝ ⊤ (muq κ q)
  monotoneOn : MonotoneOn (muq κ q) (Ici 0)
  mu_zero_le : ∀ τ : ℝ, muq κ q 0 ≤ muq κ q τ
  neg_one_lt_mu_zero : -1 < muq κ q 0
  stirling : ∀ τ : ℝ, 1 ≤ |τ| →
    |muq κ q τ - (1 / (2 * Real.pi)) * Real.log (q * |τ| / (2 * Real.pi))| ≤ C / τ ^ 2
  deriv_bound : ∀ τ : ℝ, 1 ≤ |τ| → |deriv (muq κ q) τ| ≤ C / |τ|
  int_mu : ∀ T : ℝ, C ≤ T →
    |(∫ τ in T..(2 * T), muq κ q τ) - T * ell1q q T / (2 * Real.pi)| ≤ C / T
  int_mu_sq : ∀ T : ℝ, C ≤ T →
    |(∫ τ in T..(2 * T), muq κ q τ ^ 2) - T * ell1q q T ^ 2 / (4 * Real.pi ^ 2)|
      ≤ C * (T * ell1q q T ^ 2 / (4 * Real.pi ^ 2)) / Zeta23.l T ^ 2

/-- Raising the constant (through `1 ≤ C'`) preserves `GammaFactsChiBounded`:
the C-free fields carry over, the four bounds relax monotonically (the
thresholds `C ≤ T` tighten, so the moment fields restrict to fewer `T`). -/
theorem GammaFactsChiBounded.mono {κ q : ℕ} {C C' : ℝ}
    (h : GammaFactsChiBounded κ q C) (hCC' : C ≤ C') (hC'1 : 1 ≤ C') :
    GammaFactsChiBounded κ q C' := by
  refine ⟨h.even, h.smooth, h.monotoneOn, h.mu_zero_le, h.neg_one_lt_mu_zero,
    ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    refine (h.stirling τ hτ).trans ?_
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hCC' (inv_nonneg.2 (sq_nonneg τ))
  · intro τ hτ
    refine (h.deriv_bound τ hτ).trans ?_
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hCC' (inv_nonneg.2 (abs_nonneg τ))
  · intro T hT
    refine (h.int_mu T (hCC'.trans hT)).trans ?_
    have hT0 : (0 : ℝ) ≤ T⁻¹ := inv_nonneg.2 (by linarith)
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hCC' hT0
  · intro T hT
    refine (h.int_mu_sq T (hCC'.trans hT)).trans ?_
    have hX : (0 : ℝ) ≤ T * ell1q q T ^ 2 / (4 * Real.pi ^ 2) / Zeta23.l T ^ 2 :=
      div_nonneg (div_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
        (by positivity)) (sq_nonneg _)
    calc C * (T * ell1q q T ^ 2 / (4 * Real.pi ^ 2)) / Zeta23.l T ^ 2
        = C * (T * ell1q q T ^ 2 / (4 * Real.pi ^ 2) / Zeta23.l T ^ 2) := by ring
      _ ≤ C' * (T * ell1q q T ^ 2 / (4 * Real.pi ^ 2) / Zeta23.l T ^ 2) :=
          mul_le_mul_of_nonneg_right hCC' hX
      _ = C' * (T * ell1q q T ^ 2 / (4 * Real.pi ^ 2)) / Zeta23.l T ^ 2 := by ring

/-- Coprime Chebyshev–Mertens with both constants bounded by `B` (upstream
`Zeta23.ThmE.ChebyshevMertensCoprimeBounded`, verbatim): the two weighted
second-moment Mertens asymptotics over `(n, q) = 1`. -/
structure ChebyshevMertensCoprimeBounded (q : ℕ) (B : ℝ) : Prop where
  cheb2a : ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), Λ n ^ 2 / n
      - Real.log x ^ 2 / 2| ≤ B * Real.log x
  cheb2b : ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => Nat.Coprime n q),
        Λ n ^ 2 / n * (Real.log x - Real.log n) - Real.log x ^ 3 / 6| ≤ B * Real.log x ^ 2

/-- Raising the constant preserves `ChebyshevMertensCoprimeBounded`. -/
theorem ChebyshevMertensCoprimeBounded.mono {q : ℕ} {B B' : ℝ}
    (h : ChebyshevMertensCoprimeBounded q B) (hBB' : B ≤ B') :
    ChebyshevMertensCoprimeBounded q B' := by
  constructor
  · intro x hx
    have hlx : (0 : ℝ) ≤ Real.log x := Real.log_nonneg (by linarith)
    exact (h.cheb2a x hx).trans (mul_le_mul_of_nonneg_right hBB' hlx)
  · intro x hx
    exact (h.cheb2b x hx).trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg _))

/-! ## 3. The bundle -/

/-- **The family input bundle** (plan §5 W2; A5-mitigation): every uniform
constant the family analytic chain consumes, bundled behind ONE explicit
`C` that sits outside `(q, χ, λ)`.  Field provenance (all pending M3
vendoring; see `familyInputsBounded_exists`):

* `gamma`   — `GammaChi.gammaFactsChi_uniform`
* `density` — `localCountChi_uniform_proof` (`lem:tail`'s input)
* `rvm`     — `mainChi_uniform_aux` @ `backlund_horizontalChi_uniform`
* `chebq`   — `chebyshevMertensCoprimeBounded` (note the explicit
              `(1 + log q)²`: the `q`-dependence is in the type, not
              swallowed by a constant)
* `mv`      — `mv_hilbert` (C = 26) -/
structure FamilyInputsBounded (C : ℝ) : Prop where
  one_le : 1 ≤ C
  gamma : ∀ κ q : ℕ, κ ≤ 1 → 1 ≤ q → GammaFactsChiBounded κ q C
  density : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q →
    χ.IsPrimitive → ∀ t : ℝ,
    (NcountF q χ t (t + 1) : ℝ) ≤ C * Real.log (q * (|t| + 3))
  rvm : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q →
    χ.IsPrimitive → ∀ T : ℝ, C ≤ T →
    |(NcountF q χ T (2 * T) : ℝ) - T / (2 * Real.pi) * ell1q q T|
      ≤ C * Real.log (q * (T + 2))
  chebq : ∀ q : ℕ, 1 ≤ q → ChebyshevMertensCoprimeBounded q (C * (1 + Real.log q) ^ 2)
  mv : MVHilbert C

/-- Raising the constant preserves the bundle — the convention every later
node relies on when merging its own constant into the spine. -/
theorem FamilyInputsBounded.mono {C C' : ℝ}
    (h : FamilyInputsBounded C) (hCC' : C ≤ C') : FamilyInputsBounded C' := by
  have h1 : 1 ≤ C' := h.one_le.trans hCC'
  refine ⟨h1, fun κ q hκ hq => (h.gamma κ q hκ hq).mono hCC' h1, ?_, ?_, ?_, h.mv.mono hCC'⟩
  · intro q _ χ hq1 hprim t
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    refine (h.density q χ hq1 hprim t).trans (mul_le_mul_of_nonneg_right hCC' ?_)
    exact Real.log_nonneg (by nlinarith [abs_nonneg t])
  · intro q _ χ hq1 hprim T hT
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hT1 : 1 ≤ T := h1.trans hT
    refine (h.rvm q χ hq1 hprim T (hCC'.trans hT)).trans
      (mul_le_mul_of_nonneg_right hCC' ?_)
    exact Real.log_nonneg (by nlinarith)
  · intro q hq
    exact (h.chebq q hq).mono (mul_le_mul_of_nonneg_right hCC' (sq_nonneg _))

/-! ## 4. The five upstream inhabitants, as statements

Verbatim transcriptions of the theorems the plan lists (upstream v1.0);
the M3 vendoring discharges each `def` below by `exact`.  Until then they
are the explicit field-hypotheses of `familyInputsBounded_exists`. -/

/-- Statement of upstream `Zeta23.ThmE.GammaChi.gammaFactsChi_uniform`
(`ThmE/GammaFactsChiProof.lean`): one constant for all parities `κ ≤ 1` and
all moduli `q ≥ 1` (the proved constant is explicit in the Stirling
constant `20/2π`). -/
def GammaUniform : Prop :=
  ∃ C : ℝ, ∀ κ q : ℕ, κ ≤ 1 → 1 ≤ q → GammaFactsChiBounded κ q C

/-- Statement of upstream `Zeta23.ThmE.localCountChi_uniform_proof`
(`ThmE/LocalCountChi.lean`): ONE absolute `A₀` with
`N_χ(t, t+1] ≤ A₀·log(q(|t|+3))` for every primitive `χ mod q > 1`
(the proved constant is `max 1 (10/log(0.95/0.84))`). -/
def LocalCountUniform : Prop :=
  ∃ A₀ : ℝ, 1 ≤ A₀ ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive →
    ∀ t : ℝ, (NcountF q χ t (t + 1) : ℝ) ≤ A₀ * Real.log (q * (|t| + 3))

/-- Statement (conclusion) of upstream `Zeta23.ThmE.mainChi_uniform_aux`
(`ThmE/MainTermChi.lean`) instantiated at `backlund_horizontalChi_uniform`
and `gammaFactsChi_uniform`: the `q`-uniform Riemann–von Mangoldt window
count `|N_χ(T,2T) − (T/2π)ℓ_{1,χ}| ≤ A·log(q(T+2))` above one absolute
threshold `T₀`. -/
def RvMUniform : Prop :=
  ∃ A T₀ : ℝ, 0 < A ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive →
    ∀ T : ℝ, T₀ ≤ T →
    |(NcountF q χ T (2 * T) : ℝ) - T / (2 * Real.pi) * ell1q q T|
      ≤ A * Real.log (q * (T + 2))

/-- Statement of upstream `Zeta23.ThmE.chebyshevMertensCoprimeBounded`
(`ThmE/ChebCoprime.lean`): one absolute `A` with
`ChebyshevMertensCoprimeBounded q (A·(1 + log q)²)` for every `q ≥ 1`
(ζ-constants + the `(log q)²` prime-power loss). -/
def ChebUniform : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ q : ℕ, 1 ≤ q →
    ChebyshevMertensCoprimeBounded q (A * (1 + Real.log q) ^ 2)

/-- Statement of upstream `Zeta23.MV.mv_hilbert` (`MV/Final.lean`):
`∃ C > 0, MVHilbert C` (the proved constant is `26`). -/
def MVUniform : Prop := ∃ C : ℝ, 0 < C ∧ MVHilbert C

/-! ## 5. The W2 assembly: five statements, one constant -/

/-- **W2.**  The five uniform inputs assemble into ONE constant inhabiting
`FamilyInputsBounded` — the "five existing theorems, one max" of the plan
(rendered as one sum of absolute values; same effect, lighter arithmetic).
At M3 the five hypotheses are discharged by the vendored
`gammaFactsChi_uniform`, `localCountChi_uniform_proof`,
`mainChi_uniform_aux backlund_horizontalChi_uniform gammaFactsChi_uniform`,
`chebyshevMertensCoprimeBounded` and `mv_hilbert`, and this theorem becomes
the unconditional `∃ C, FamilyInputsBounded C`. -/
theorem familyInputsBounded_exists (hgamma : GammaUniform)
    (hdensity : LocalCountUniform) (hrvm : RvMUniform)
    (hchebq : ChebUniform) (hmv : MVUniform) :
    ∃ C : ℝ, FamilyInputsBounded C := by
  obtain ⟨CΓ, hΓ⟩ := hgamma
  obtain ⟨A₀, hA₀1, hA₀⟩ := hdensity
  obtain ⟨A, T₀, hA0, hAT⟩ := hrvm
  obtain ⟨Ac, hAc0, hAc⟩ := hchebq
  obtain ⟨Cmv, hCmv0, hCmv⟩ := hmv
  set C : ℝ := 1 + |CΓ| + A₀ + |A| + |T₀| + Ac + Cmv with hCdef
  have habsΓ : (0 : ℝ) ≤ |CΓ| := abs_nonneg _
  have habsA : (0 : ℝ) ≤ |A| := abs_nonneg _
  have habsT : (0 : ℝ) ≤ |T₀| := abs_nonneg _
  have h1C : 1 ≤ C := by linarith
  have hCΓC : CΓ ≤ C := by linarith [le_abs_self CΓ]
  have hA₀C : A₀ ≤ C := by linarith
  have hAC : A ≤ C := by linarith [le_abs_self A]
  have hT₀C : T₀ ≤ C := by linarith [le_abs_self T₀]
  have hAcC : Ac ≤ C := by linarith
  have hCmvC : Cmv ≤ C := by linarith
  refine ⟨C, h1C, fun κ q hκ hq => (hΓ κ q hκ hq).mono hCΓC h1C, ?_, ?_, ?_,
    hCmv.mono hCmvC⟩
  · -- density: `localCountChi_uniform_proof`, constant relaxed `A₀ ≤ C`
    intro q _ χ hq1 hprim t
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    refine (hA₀ q χ hq1 hprim t).trans (mul_le_mul_of_nonneg_right hA₀C ?_)
    exact Real.log_nonneg (by nlinarith [abs_nonneg t])
  · -- rvm: `mainChi_uniform_aux`, threshold absorbed `T₀ ≤ C ≤ T`
    intro q _ χ hq1 hprim T hT
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hT1 : 1 ≤ T := h1C.trans hT
    refine (hAT q χ hq1 hprim T (hT₀C.trans hT)).trans
      (mul_le_mul_of_nonneg_right hAC ?_)
    exact Real.log_nonneg (by nlinarith)
  · -- chebq: `chebyshevMertensCoprimeBounded`, constant relaxed `Ac ≤ C`
    intro q hq
    exact (hAc q hq).mono (mul_le_mul_of_nonneg_right hAcC (sq_nonneg _))

/-! ## 6. The M3 discharge: the five statements are theorems

The vendoring of `ThmE/{GammaFactsChiProof,LocalCountChi,MainTermChi,
ChebCoprime}` and `MV/Final` (with their import closure) turns each of the
five statement-`Prop`s of §4 into a theorem.  The scalar definitions
(`ell1q`, `muq`, `NcountF`, `MVHilbert`) are definitionally upstream's, so
those bridges are `rfl`-transports; the two `Bounded` *structures* are
nominal types distinct from upstream's field-identical ones, so they cross
by constructor (`_of_upstream`). -/

/-- The local scalar is upstream's, definitionally. -/
theorem ell1q_eq_upstream : ell1q = Zeta23.ThmE.ell1q := rfl

/-- The local density is upstream's, definitionally. -/
theorem muq_eq_upstream : muq = Zeta23.ThmE.muq := rfl

/-- The local window count is upstream's, definitionally (same zero set,
same `analyticOrderAt` multiplicity, same `∑ᶠ`). -/
theorem NcountF_eq_upstream (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    NcountF q χ = Zeta23.ThmE.NcountL χ := rfl

/-- The local MV predicate is upstream's, definitionally. -/
theorem mvHilbert_iff_upstream (C : ℝ) : MVHilbert C ↔ Zeta23.MVHilbert C :=
  Iff.rfl

/-- Nominal-structure bridge: upstream `GammaFactsChiBounded` gives ours
(fields are syntactically identical over the `rfl`-equal `muq`/`ell1q`). -/
theorem gammaFactsChiBounded_of_upstream {κ q : ℕ} {C : ℝ}
    (h : Zeta23.ThmE.GammaFactsChiBounded κ q C) : GammaFactsChiBounded κ q C :=
  ⟨h.even, h.smooth, h.monotoneOn, h.mu_zero_le, h.neg_one_lt_mu_zero,
   h.stirling, h.deriv_bound, h.int_mu, h.int_mu_sq⟩

/-- Nominal-structure bridge: upstream `ChebyshevMertensCoprimeBounded`
gives ours. -/
theorem chebyshevMertensCoprimeBounded_of_upstream {q : ℕ} {B : ℝ}
    (h : Zeta23.ThmE.ChebyshevMertensCoprimeBounded q B) :
    ChebyshevMertensCoprimeBounded q B :=
  ⟨h.cheb2a, h.cheb2b⟩

/-- **M3.** `GammaUniform` holds: upstream
`Zeta23.ThmE.GammaChi.gammaFactsChi_uniform`. -/
theorem gammaUniform_proved : GammaUniform := by
  obtain ⟨C, h⟩ := Zeta23.ThmE.GammaChi.gammaFactsChi_uniform
  exact ⟨C, fun κ q hκ hq => gammaFactsChiBounded_of_upstream (h κ q hκ hq)⟩

/-- **M3.** `LocalCountUniform` holds: upstream
`Zeta23.ThmE.localCountChi_uniform_proof`. -/
theorem localCountUniform_proved : LocalCountUniform :=
  Zeta23.ThmE.localCountChi_uniform_proof

/-- **M3.** `RvMUniform` holds: upstream `Zeta23.ThmE.mainChi_uniform_aux`
at `backlund_horizontalChi_uniform` and `gammaFactsChi_uniform` — exactly
the instantiation the plan names. -/
theorem rvmUniform_proved : RvMUniform :=
  Zeta23.ThmE.mainChi_uniform_aux
    Zeta23.ThmE.backlund_horizontalChi_uniform
    Zeta23.ThmE.GammaChi.gammaFactsChi_uniform

/-- **M3.** `ChebUniform` holds: upstream
`Zeta23.ThmE.chebyshevMertensCoprimeBounded`. -/
theorem chebUniform_proved : ChebUniform := by
  obtain ⟨A, hA0, h⟩ := Zeta23.ThmE.chebyshevMertensCoprimeBounded
  exact ⟨A, hA0, fun q hq => chebyshevMertensCoprimeBounded_of_upstream (h q hq)⟩

/-- **M3.** `MVUniform` holds: upstream `Zeta23.MV.mv_hilbert` (C = 26). -/
theorem mvUniform_proved : MVUniform := Zeta23.MV.mv_hilbert

/-- **The `∑ᶠ = ∑'` bridge, discharged** (the M3 obligation recorded in this
file's header and the plan's risk R-2): on any ordinate window the zero set
of a primitive `χ mod q > 1` is finite (`LSeam_finite_window`, vendored with
`ThmE/SeamL`), so the tsum-shaped `Family.Ncount` and the finsum-shaped
`NcountF` (= upstream `NcountL`) agree.  Every later bridge lemma between
the family theorem's counts and upstream's now pays nothing. -/
theorem Ncount_eq_NcountF (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hprim : χ.IsPrimitive) (T₁ T₂ : ℝ) :
    Ncount q χ T₁ T₂ = NcountF q χ T₁ T₂ := by
  have hfin : (zerosIn q χ T₁ T₂).Finite :=
    (Zeta23.ThmE.LSeam_finite_window hq hprim T₁ T₂).subset
      (fun ρ h => ⟨h.1, h.2⟩)
  show ∑' ρ : zerosIn q χ T₁ T₂, zeroMult q χ ρ
      = ∑ᶠ ρ ∈ zerosIn q χ T₁ T₂, zeroMult q χ ρ
  rw [_root_.tsum_subtype _ _, tsum_eq_finsum ?_, finsum_mem_def]
  refine hfin.subset fun x hx => ?_
  by_contra hxS
  exact hx (Set.indicator_of_notMem hxS _)

/-- **The family input bundle exists, unconditionally** — W2's assembly with
all five hypotheses discharged by the M3 vendoring.  From here on the spine
constant is a theorem, not an assumption. -/
theorem familyInputsBounded_unconditional : ∃ C : ℝ, FamilyInputsBounded C :=
  familyInputsBounded_exists gammaUniform_proved localCountUniform_proved
    rvmUniform_proved chebUniform_proved mvUniform_proved

end ZetaGap.Family

end
