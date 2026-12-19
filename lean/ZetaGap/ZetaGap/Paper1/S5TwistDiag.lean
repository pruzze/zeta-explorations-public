/-
  ZetaGap/Paper1/S5TwistDiag.lean -- the diagonal of the first sum in the proof of Theorem
  thm:twisted (lines 1687-1705 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`; milestone M5d):

      mh = nk holds only if m = k'l, n = h'l (h = gh', k = gk', g = (h,k)) ... Inserting the
      integral for 𝒱_κ and summing over all l ≥ 1,
        D_κ := (2πi)^{−1} ∫_{(1)} g_κ(u;α,β,t) G(u) (q/π)^u ζ(1+α+β+2u) S(β+u,α+u) du/u
      is the diagonal of the first sum.

  Result (`diagFull_eq_lineInt`): `diagFull` (S5TwistDefs.lean; the diagonal mh = nk over all
  m, n, before the terms with q | mn are removed and restored) equals `lineInt (Dker ..) 1`.

  Proof. For h, k ≥ 1 write h = gh', k = gk' with (h',k') = 1 (`exists_factor_twd`). The pairs
  p = (m,n) with mh = nk are exactly (k'l, h'l), l ∈ ℕ, and l ↦ (k'l, h'l) is injective, so the
  sum over p is a sum over l (`Function.Injective.tsum_eq`). On Re u = 1 the l-th term is the
  integral of A_{h,k}(u) l^{−(1+α+β+2u)} (`twTerm_kernel_eq_twd`, a pointwise identity of
  complex powers of positive reals, checked on logarithms), with
      A_{h,k}(u) = g_κ(u) G(u) (q/π)^u b(h)b(k) g^{1+α+β+2u} h^{−1−β−u} k^{−1−α−u} / u
  (`Atw_twd`). The l = 0 term vanishes on both sides. Since |l^{−(1+α+β+2u)}| = l^{−(3+Re(α+β))}
  and A_{h,k} is integrable on the line (it is a constant times the integrand of 𝒱_κ at
  x = h'k'/q), Σ_l and the integral interchange (`integral_tsum_of_summable_integral_norm`),
  and Σ_l l^{−s} = ζ(s) for Re s ≥ 11/4 (`zeta_eq_tsum_one_div_nat_cpow`; the term l = 0 is 0
  on both sides). Finally the finite sum over h, k is moved inside the integral; each term
  A_{h,k}ζ is integrable (|ζ| ≤ Σ_l l^{−(3+Re(α+β))} on the line), and Σ_{h,k} A_{h,k} = the
  factor of ζ in `Dker` with S(β+u,α+u) expanded (`Dker_eq_sum_twd`).

  No junk values: every tsum is of a summable family, every integral of an integrable function,
  and ζ is evaluated only at Re s ≥ 11/4. The hypothesis κ ≤ 1 is not needed for the identity.
-/
import ZetaGap.Paper1.S5TwistDefs

open Complex MeasureTheory Filter Topology Set Finset

namespace ZetaGap.Paper1

/-- The (h,k)-term of the integrand of D_κ without the factor ζ(1+α+β+2u):
    A_{h,k}(u) = g_κ(u)G(u)(q/π)^u · b(h)b(k)(h,k)^{1+(β+u)+(α+u)} h^{−(1+(β+u))}
      · k^{−(1+(α+u))} / u. -/
noncomputable def Atw_twd (θ : ℝ) (P : Polynomial ℝ) (q κ : ℕ) (α β : ℂ) (t : ℝ) (h k : ℕ)
    (u : ℂ) : ℂ :=
  gK κ α β t u * Gfun u * ((q : ℂ) / Real.pi) ^ u *
    ((bcoef θ P q h : ℂ) * (bcoef θ P q k : ℂ) *
      ((Nat.gcd h k : ℕ) : ℂ) ^ (1 + (β + u) + (α + u)) *
      (h : ℂ) ^ (-(1 + (β + u))) * (k : ℂ) ^ (-(1 + (α + u)))) / u

/-- r^z = exp(z log r) for r > 0. -/
theorem ofReal_cpow_eq_exp_twd {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ((r : ℝ) : ℂ) ^ z = Complex.exp ((Real.log r : ℂ) * z) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'), ofReal_log hr.le]

/-- n^z = exp(z log n) for n ≥ 1. -/
theorem natCast_cpow_eq_exp_twd {n : ℕ} (hn : 0 < n) (z : ℂ) :
    (n : ℂ) ^ z = Complex.exp ((Real.log n : ℂ) * z) := by
  rw [← ofReal_natCast, ofReal_cpow_eq_exp_twd (by exact_mod_cast hn)]

/-- log(ab) = log a + log b for positive naturals, in ℂ. -/
theorem log_natCast_mul_twd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (Real.log ((a * b : ℕ) : ℝ) : ℂ) = Real.log a + Real.log b := by
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne'),
    ofReal_add]

/-- **The pointwise identity on the diagonal** (h = gh', k = gk', m = k'l, n = h'l):
    b(h)b(k)h^{−1/2−it}k^{−1/2+it} m^{−s₁}n^{−s₂} · g_κ(u)(πmn/q)^{−u}G(u)/u
      = A_{h,k}(u) l^{−(1+α+β+2u)}. -/
theorem twTerm_kernel_eq_twd (θ : ℝ) (P : Polynomial ℝ) {q : ℕ} (hq : 1 ≤ q) (κ : ℕ)
    (α β : ℂ) (t : ℝ) {g h' k' l : ℕ} (hg : 0 < g) (hh' : 0 < h') (hk' : 0 < k') (hl : 0 < l)
    (hcop : Nat.Coprime h' k') (u : ℂ) :
    (bcoef θ P q (g * h') : ℂ) * (bcoef θ P q (g * k') : ℂ) *
        ((g * h' : ℕ) : ℂ) ^ (-(1 / 2 + t * I)) * ((g * k' : ℕ) : ℂ) ^ (-(1 / 2 - t * I)) *
      (((k' * l : ℕ) : ℂ) ^ (-(s1 α t)) * ((h' * l : ℕ) : ℂ) ^ (-(s2 β t))) *
      VKer κ (((k' * l : ℕ) : ℝ) * ((h' * l : ℕ) : ℝ) / q) α β t u =
    Atw_twd θ P q κ α β t (g * h') (g * k') u * (l : ℂ) ^ (-(1 + α + β + 2 * u)) := by
  have hgcd : Nat.gcd (g * h') (g * k') = g := by
    rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  unfold Atw_twd VKer
  rw [hgcd]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hkl : (0 : ℝ) < ((k' * l : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hk' hl
  have hhl : (0 : ℝ) < ((h' * l : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hh' hl
  have hx : 0 < Real.pi * (((k' * l : ℕ) : ℝ) * ((h' * l : ℕ) : ℝ) / q) := by positivity
  have hqπ : ((q : ℂ) / Real.pi) = ((q / Real.pi : ℝ) : ℂ) := by push_cast; ring
  have hLx : (Real.log (Real.pi * (((k' * l : ℕ) : ℝ) * ((h' * l : ℕ) : ℝ) / q)) : ℂ) =
      Real.log Real.pi + (Real.log k' + Real.log l) + (Real.log h' + Real.log l) -
        Real.log q := by
    rw [Real.log_mul Real.pi_pos.ne' (by positivity), Real.log_div (by positivity) hq0.ne',
      Real.log_mul hkl.ne' hhl.ne', ofReal_add, ofReal_sub, ofReal_add,
      log_natCast_mul_twd hk' hl, log_natCast_mul_twd hh' hl]
    ring
  have hLq : (Real.log ((q : ℝ) / Real.pi) : ℂ) = Real.log q - Real.log Real.pi := by
    rw [Real.log_div hq0.ne' Real.pi_pos.ne', ofReal_sub]
  rw [hqπ]
  simp only [ofReal_cpow_eq_exp_twd hx,
    ofReal_cpow_eq_exp_twd (by positivity : 0 < (q : ℝ) / Real.pi),
    natCast_cpow_eq_exp_twd (Nat.mul_pos hg hh'), natCast_cpow_eq_exp_twd (Nat.mul_pos hg hk'),
    natCast_cpow_eq_exp_twd (Nat.mul_pos hk' hl), natCast_cpow_eq_exp_twd (Nat.mul_pos hh' hl),
    natCast_cpow_eq_exp_twd hg, natCast_cpow_eq_exp_twd hl, hLx, hLq,
    log_natCast_mul_twd hg hh', log_natCast_mul_twd hg hk', log_natCast_mul_twd hk' hl,
    log_natCast_mul_twd hh' hl]
  generalize (Real.log (g : ℝ) : ℂ) = Lg
  generalize (Real.log (h' : ℝ) : ℂ) = Lh
  generalize (Real.log (k' : ℝ) : ℂ) = Lk
  generalize (Real.log (l : ℝ) : ℂ) = Ll
  generalize (Real.log (q : ℝ) : ℂ) = Lq
  generalize (Real.log Real.pi : ℂ) = Lπ
  have key : cexp ((Lg + Lh) * -(1 / 2 + t * I)) * cexp ((Lg + Lk) * -(1 / 2 - t * I)) *
      (cexp ((Lk + Ll) * -s1 α t) * cexp ((Lh + Ll) * -s2 β t)) *
      cexp ((Lπ + (Lk + Ll) + (Lh + Ll) - Lq) * -u) =
      cexp ((Lq - Lπ) * u) * (cexp (Lg * (1 + (β + u) + (α + u))) *
        cexp ((Lg + Lh) * -(1 + (β + u))) * cexp ((Lg + Lk) * -(1 + (α + u)))) *
      cexp (Ll * -(1 + α + β + 2 * u)) := by
    simp only [← Complex.exp_add]
    congr 1
    unfold s1 s2
    ring
  linear_combination ((bcoef θ P q (g * h') : ℂ) * (bcoef θ P q (g * k') : ℂ) * gK κ α β t u *
    Gfun u / u) * key

/-- Re(1+α+β+2u) = 3 + Re α + Re β on Re u = 1. -/
theorem re_zarg_twd (α β : ℂ) (v : ℝ) :
    (1 + α + β + 2 * (((1 : ℝ) : ℂ) + (v : ℂ) * I)).re = 3 + α.re + β.re := by
  simp; ring

/-- |l^{−(1+α+β+2u)}| = l^{−(3+Re α+Re β)} on Re u = 1 (also for l = 0, both sides 0). -/
theorem norm_natCast_cpow_zarg_twd {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (l : ℕ)
    (v : ℝ) :
    ‖(l : ℂ) ^ (-(1 + α + β + 2 * (((1 : ℝ) : ℂ) + (v : ℂ) * I)))‖ =
      (l : ℝ) ^ (-(3 + α.re + β.re)) := by
  have hαr := abs_le.mp (abs_re_le_of_norm_le hα)
  have hβr := abs_le.mp (abs_re_le_of_norm_le hβ)
  rw [norm_natCast_cpow_of_re_ne_zero _ (by rw [neg_re, re_zarg_twd]; linarith), neg_re,
    re_zarg_twd]

/-- Σ_l l^{−(3+Re α+Re β)} converges (3 + Re α + Re β ≥ 11/4). -/
theorem summable_rpow_twd {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) :
    Summable (fun l : ℕ => (l : ℝ) ^ (-(3 + α.re + β.re))) := by
  have hαr := abs_le.mp (abs_re_le_of_norm_le hα)
  have hβr := abs_le.mp (abs_re_le_of_norm_le hβ)
  exact Real.summable_nat_rpow.mpr (by linarith)

/-- ζ(1+α+β+2u) = Σ_{l ∈ ℕ} l^{−(1+α+β+2u)} on Re u = 1 (the term l = 0 is 0). -/
theorem zeta_eq_tsum_twd {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (v : ℝ) :
    riemannZeta (1 + α + β + 2 * (((1 : ℝ) : ℂ) + (v : ℂ) * I)) =
      ∑' l : ℕ, (l : ℂ) ^ (-(1 + α + β + 2 * (((1 : ℝ) : ℂ) + (v : ℂ) * I))) := by
  have hαr := abs_le.mp (abs_re_le_of_norm_le hα)
  have hβr := abs_le.mp (abs_re_le_of_norm_le hβ)
  rw [zeta_eq_tsum_one_div_nat_cpow (by rw [re_zarg_twd]; linarith)]
  congr 1
  funext l
  rw [cpow_neg, one_div]

/-- |ζ(1+α+β+2u)| ≤ Σ_l l^{−(3+Re α+Re β)} on Re u = 1. -/
theorem norm_zeta_le_twd {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (v : ℝ) :
    ‖riemannZeta (1 + α + β + 2 * (((1 : ℝ) : ℂ) + (v : ℂ) * I))‖ ≤
      ∑' l : ℕ, (l : ℝ) ^ (-(3 + α.re + β.re)) := by
  rw [zeta_eq_tsum_twd hα hβ v]
  refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
  · exact (summable_rpow_twd hα hβ).congr fun l => (norm_natCast_cpow_zarg_twd hα hβ l v).symm
  · exact tsum_congr fun l => norm_natCast_cpow_zarg_twd hα hβ l v

/-- v ↦ ζ(1+α+β+2(1+iv)) is continuous (the argument has real part ≥ 11/4, never 1). -/
theorem continuous_zeta_twd {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) :
    Continuous (fun v : ℝ => riemannZeta (1 + α + β + 2 * (((1 : ℝ) : ℂ) + (v : ℂ) * I))) := by
  have hαr := abs_le.mp (abs_re_le_of_norm_le hα)
  have hβr := abs_le.mp (abs_re_le_of_norm_le hβ)
  refine continuous_iff_continuousAt.2 fun v => ?_
  have hne : (1 + α + β + 2 * (((1 : ℝ) : ℂ) + (v : ℂ) * I)) ≠ 1 := fun h => by
    have := congrArg re h
    rw [re_zarg_twd, one_re] at this
    linarith
  have hc : Continuous fun v : ℝ => 1 + α + β + 2 * (((1 : ℝ) : ℂ) + (v : ℂ) * I) := by fun_prop
  exact ContinuousAt.comp (g := riemannZeta) (differentiableAt_riemannZeta hne).continuousAt
    hc.continuousAt

/-- A_{h,k} is integrable on Re u = 1: it is a constant times the integrand of 𝒱_κ at
    x = k'h'/q (the identity `twTerm_kernel_eq_twd` at l = 1). -/
theorem integrable_Atw_twd (θ : ℝ) (P : Polynomial ℝ) {q : ℕ} (hq : 1 ≤ q) (κ : ℕ) {α β : ℂ}
    (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) {g h' k' : ℕ} (hg : 0 < g) (hh' : 0 < h')
    (hk' : 0 < k') (hcop : Nat.Coprime h' k') :
    Integrable (fun v : ℝ => Atw_twd θ P q κ α β t (g * h') (g * k')
      (((1 : ℝ) : ℂ) + (v : ℂ) * I)) := by
  have hx : 0 < ((k' * 1 : ℕ) : ℝ) * ((h' * 1 : ℕ) : ℝ) / q := by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    have : (0 : ℝ) < ((k' * 1 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hk' one_pos
    have : (0 : ℝ) < ((h' * 1 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hh' one_pos
    positivity
  refine ((integrable_VKer_line κ hx hα hβ t one_pos).const_mul
    ((bcoef θ P q (g * h') : ℂ) * (bcoef θ P q (g * k') : ℂ) *
        ((g * h' : ℕ) : ℂ) ^ (-(1 / 2 + t * I)) * ((g * k' : ℕ) : ℂ) ^ (-(1 / 2 - t * I)) *
      (((k' * 1 : ℕ) : ℂ) ^ (-(s1 α t)) * ((h' * 1 : ℕ) : ℂ) ^ (-(s2 β t))))).congr
    (Eventually.of_forall fun v => ?_)
  have e := twTerm_kernel_eq_twd θ P hq κ α β t hg hh' hk' one_pos hcop
    (((1 : ℝ) : ℂ) + (v : ℂ) * I)
  rw [show ((1 : ℕ) : ℂ) ^ (-(1 + α + β + 2 * (((1 : ℝ) : ℂ) + (v : ℂ) * I))) = 1 by simp] at e
  exact e.trans (mul_one _)

/-- A_{h,k}(u)ζ(1+α+β+2u) is integrable on Re u = 1. -/
theorem integrable_diag_twd (θ : ℝ) (P : Polynomial ℝ) {q : ℕ} (hq : 1 ≤ q) (κ : ℕ) {α β : ℂ}
    (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) {g h' k' : ℕ} (hg : 0 < g) (hh' : 0 < h')
    (hk' : 0 < k') (hcop : Nat.Coprime h' k') :
    Integrable (fun v : ℝ => Atw_twd θ P q κ α β t (g * h') (g * k')
      (((1 : ℝ) : ℂ) + (v : ℂ) * I) *
        riemannZeta (1 + α + β + 2 * (((1 : ℝ) : ℂ) + (v : ℂ) * I))) :=
  (integrable_Atw_twd θ P hq κ hα hβ t hg hh' hk' hcop).mul_bdd
    (continuous_zeta_twd hα hβ).aestronglyMeasurable
    (Eventually.of_forall (norm_zeta_le_twd hα hβ))

/-- The term (m,n) = (k'l, h'l) of the diagonal is (2πi)^{−1}∫_{(1)} A_{h,k}(u) l^{−(1+α+β+2u)} du
    (for l = 0 both sides vanish). -/
theorem twTerm_diag_eq_twd (θ : ℝ) (P : Polynomial ℝ) {q : ℕ} (hq : 1 ≤ q) (κ : ℕ) {α β : ℂ}
    (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) {g h' k' : ℕ} (hg : 0 < g) (hh' : 0 < h')
    (hk' : 0 < k') (hcop : Nat.Coprime h' k') (l : ℕ) :
    twTerm θ P q κ α β t (g * h') (g * k') (k' * l, h' * l) =
      lineInt (fun u => Atw_twd θ P q κ α β t (g * h') (g * k') u *
        (l : ℂ) ^ (-(1 + α + β + 2 * u))) 1 := by
  simp only [lineInt]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · -- l = 0: m = 0, and 0^{−(1+α+β+2u)} = 0
    rw [twTerm_zero_fst θ P q κ hα β t _ _ (by simp)]
    have hαr := abs_le.mp (abs_re_le_of_norm_le hα)
    have hβr := abs_le.mp (abs_re_le_of_norm_le hβ)
    have h0 : ∀ v : ℝ, ((0 : ℕ) : ℂ) ^ (-(1 + α + β + 2 * (((1 : ℝ) : ℂ) + (v : ℂ) * I))) = 0 :=
      fun v => by
        rw [Nat.cast_zero, zero_cpow]
        intro h
        have := congrArg re h
        rw [neg_re, re_zarg_twd, zero_re] at this
        linarith
    simp_rw [h0, mul_zero, integral_zero, mul_zero]
  · have hpt : ∀ v : ℝ, Atw_twd θ P q κ α β t (g * h') (g * k') (((1 : ℝ) : ℂ) + (v : ℂ) * I) *
        (l : ℂ) ^ (-(1 + α + β + 2 * (((1 : ℝ) : ℂ) + (v : ℂ) * I))) = _ :=
      fun v => (twTerm_kernel_eq_twd θ P hq κ α β t hg hh' hk' hl hcop
        (((1 : ℝ) : ℂ) + (v : ℂ) * I)).symm
    simp_rw [hpt]
    rw [integral_const_mul]
    unfold twTerm VK VKc lineInt
    ring

/-- **The diagonal for fixed h, k** (h = gh', k = gk', (h',k') = 1):
    Σ_{mh = nk} twTerm = (2πi)^{−1}∫_{(1)} A_{h,k}(u) ζ(1+α+β+2u) du. -/
theorem diag_tsum_twd (θ : ℝ) (P : Polynomial ℝ) {q : ℕ} (hq : 1 ≤ q) (κ : ℕ) {α β : ℂ}
    (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) {g h' k' : ℕ} (hg : 0 < g) (hh' : 0 < h')
    (hk' : 0 < k') (hcop : Nat.Coprime h' k') :
    ∑' p : ℕ × ℕ, (if p.1 * (g * h') = p.2 * (g * k') then
        twTerm θ P q κ α β t (g * h') (g * k') p else 0) =
      lineInt (fun u => Atw_twd θ P q κ α β t (g * h') (g * k') u *
        riemannZeta (1 + α + β + 2 * u)) 1 := by
  set F : ℕ → ℝ → ℂ := fun l v => Atw_twd θ P q κ α β t (g * h') (g * k')
    (((1 : ℝ) : ℂ) + (v : ℂ) * I) * (l : ℂ) ^ (-(1 + α + β + 2 * (((1 : ℝ) : ℂ) + (v : ℂ) * I)))
    with hF
  have hαr := abs_le.mp (abs_re_le_of_norm_le hα)
  have hβr := abs_le.mp (abs_re_le_of_norm_le hβ)
  -- the diagonal m(gh') = n(gk') is {(k'l, h'l) : l ∈ ℕ}
  have hinj : Function.Injective (fun l : ℕ => (k' * l, h' * l)) :=
    fun a b hab => Nat.eq_of_mul_eq_mul_left hk' (congrArg Prod.fst hab)
  have hsupp : Function.support (fun p : ℕ × ℕ => if p.1 * (g * h') = p.2 * (g * k') then
      twTerm θ P q κ α β t (g * h') (g * k') p else 0) ⊆
      Set.range (fun l : ℕ => (k' * l, h' * l)) := by
    intro p hp
    rw [Function.mem_support] at hp
    by_cases hc : p.1 * (g * h') = p.2 * (g * k')
    · have h1 : p.1 * h' = p.2 * k' :=
        Nat.eq_of_mul_eq_mul_left hg
          (by rw [show g * (p.1 * h') = p.1 * (g * h') by ring, hc]; ring)
      obtain ⟨l, hl⟩ : k' ∣ p.1 := hcop.symm.dvd_of_dvd_mul_right ⟨p.2, by rw [h1]; ring⟩
      refine ⟨l, Prod.ext hl.symm ?_⟩
      show h' * l = p.2
      apply Nat.eq_of_mul_eq_mul_left hk'
      calc k' * (h' * l) = p.1 * h' := by rw [hl]; ring
        _ = p.2 * k' := h1
        _ = k' * p.2 := by ring
    · rw [ite_eq_right hc] at hp
      exact absurd rfl hp
  have hterm : ∀ l : ℕ, (fun p : ℕ × ℕ => if p.1 * (g * h') = p.2 * (g * k') then
      twTerm θ P q κ α β t (g * h') (g * k') p else 0) (k' * l, h' * l) =
      lineInt (fun u => Atw_twd θ P q κ α β t (g * h') (g * k') u *
        (l : ℂ) ^ (-(1 + α + β + 2 * u))) 1 := by
    intro l
    simp only []
    rw [ite_eq_left (by ring)]
    exact twTerm_diag_eq_twd θ P hq κ hα hβ t hg hh' hk' hcop l
  -- the interchange of Σ_l and the integral
  have hFint : ∀ l : ℕ, Integrable (F l) := fun l =>
    (integrable_Atw_twd θ P hq κ hα hβ t hg hh' hk' hcop).mul_bdd
      (Continuous.const_cpow (by fun_prop) (Or.inr fun v h => by
        have := congrArg re h
        rw [neg_re, re_zarg_twd, zero_re] at this
        linarith)).aestronglyMeasurable
      (Eventually.of_forall fun v => le_of_eq (norm_natCast_cpow_zarg_twd hα hβ l v))
  have hFnorm : ∀ l : ℕ, ∫ v, ‖F l v‖ = (∫ v : ℝ, ‖Atw_twd θ P q κ α β t (g * h') (g * k')
      (((1 : ℝ) : ℂ) + (v : ℂ) * I)‖) * (l : ℝ) ^ (-(3 + α.re + β.re)) := fun l => by
    simp only [hF, norm_mul, norm_natCast_cpow_zarg_twd hα hβ]
    exact integral_mul_const ((l : ℝ) ^ (-(3 + α.re + β.re))) _
  have hFsum : Summable (fun l : ℕ => ∫ v, ‖F l v‖) :=
    ((summable_rpow_twd hα hβ).mul_left _).congr fun l => (hFnorm l).symm
  refine (hinj.tsum_eq hsupp).symm.trans ?_
  rw [tsum_congr hterm]
  simp only [lineInt]
  rw [tsum_mul_left]
  congr 1
  rw [integral_tsum_of_summable_integral_norm hFint hFsum]
  congr 1
  funext v
  rw [hF, tsum_mul_left, ← zeta_eq_tsum_twd hα hβ v]

/-- h = gh', k = gk' with g = (h,k) ≥ 1, h', k' ≥ 1 and (h',k') = 1. -/
theorem exists_factor_twd {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) :
    ∃ g h' k' : ℕ, 0 < g ∧ 0 < h' ∧ 0 < k' ∧ Nat.Coprime h' k' ∧ h = g * h' ∧ k = g * k' := by
  have hg : 0 < Nat.gcd h k := Nat.gcd_pos_of_pos_left k hh
  exact ⟨Nat.gcd h k, h / Nat.gcd h k, k / Nat.gcd h k, hg,
    Nat.div_pos (Nat.le_of_dvd hh (Nat.gcd_dvd_left h k)) hg,
    Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_right h k)) hg,
    Nat.coprime_div_gcd_div_gcd hg, (Nat.mul_div_cancel' (Nat.gcd_dvd_left h k)).symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right h k)).symm⟩

/-- The integrand of D_κ with S(β+u,α+u) expanded: Dker(u) = Σ_{h,k ≤ y} A_{h,k}(u) ζ(1+α+β+2u). -/
theorem Dker_eq_sum_twd (θ : ℝ) (P : Polynomial ℝ) (q κ : ℕ) (α β : ℂ) (t : ℝ) (u : ℂ) :
    Dker θ P q κ α β t u = ∑ h ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, ∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊,
      Atw_twd θ P q κ α β t h k u * riemannZeta (1 + α + β + 2 * u) := by
  unfold Dker Ssum Atw_twd
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cpow_neg, cpow_neg]
  ring

/-- **The diagonal of the first sum is D_κ** (lines 1687-1705): for ‖α‖, ‖β‖ ≤ 1/8,
    Σ_{h,k ≤ y} Σ_{mh = nk} b(h)b(k)h^{−1/2−it}k^{−1/2+it}m^{−s₁}n^{−s₂}𝒱_κ(mn/q;α,β,t)
      = (2πi)^{−1} ∫_{(1)} g_κ(u)G(u)(q/π)^u ζ(1+α+β+2u)S(β+u,α+u) du/u. -/
theorem diagFull_eq_lineInt (θ : ℝ) (P : Polynomial ℝ) {q : ℕ} (hq : 1 ≤ q) {κ : ℕ} (hκ : κ ≤ 1)
    {α β : ℂ} (hα : ‖α‖ ≤ 1 / 8) (hβ : ‖β‖ ≤ 1 / 8) (t : ℝ) :
    diagFull θ P q κ α β t = lineInt (Dker θ P q κ α β t) 1 := by
  -- the identity holds for every κ; κ ≤ 1 is kept for the uniform interface of Section 5
  have _ := hκ
  have hrow : ∀ h ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, ∀ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊,
      (∑' p : ℕ × ℕ, if p.1 * h = p.2 * k then twTerm θ P q κ α β t h k p else 0) =
        lineInt (fun u => Atw_twd θ P q κ α β t h k u * riemannZeta (1 + α + β + 2 * u)) 1 := by
    intro h hh k hk
    obtain ⟨g, h', k', hg, hh', hk', hcop, rfl, rfl⟩ :=
      exists_factor_twd (Finset.mem_Icc.mp hh).1 (Finset.mem_Icc.mp hk).1
    exact diag_tsum_twd θ P hq κ hα hβ t hg hh' hk' hcop
  have hint : ∀ h ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, ∀ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊,
      Integrable (fun v : ℝ => Atw_twd θ P q κ α β t h k (((1 : ℝ) : ℂ) + (v : ℂ) * I) *
        riemannZeta (1 + α + β + 2 * (((1 : ℝ) : ℂ) + (v : ℂ) * I))) := by
    intro h hh k hk
    obtain ⟨g, h', k', hg, hh', hk', hcop, rfl, rfl⟩ :=
      exists_factor_twd (Finset.mem_Icc.mp hh).1 (Finset.mem_Icc.mp hk).1
    exact integrable_diag_twd θ P hq κ hα hβ t hg hh' hk' hcop
  unfold diagFull
  rw [Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun k hk => hrow h hh k hk]
  simp only [lineInt, Dker_eq_sum_twd θ P q κ α β t]
  simp_rw [← Finset.mul_sum]
  congr 1
  rw [integral_finsetSum _ fun h hh => integrable_finsetSum _ fun k hk => hint h hh k hk]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [integral_finsetSum _ fun k hk => hint h hh k hk]

end ZetaGap.Paper1
