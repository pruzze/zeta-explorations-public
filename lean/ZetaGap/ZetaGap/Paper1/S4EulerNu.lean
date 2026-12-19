/-
  ZetaGap/Paper1/S4EulerNu.lean -- the arithmetic input of Proposition prop:euler of paper 1
  (Section 4.5, lines 1165-1203 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`;
  milestone M6e), for the objects of S4EulerDefs.lean.

  * `isMultiplicative_f1AFEu`, `isMultiplicative_f2AFEu`: f^{(1)} = c_α * e_β and
    f^{(2)} = c_α * e_β * e_γ * μe_{w'} are multiplicative (e_η is completely multiplicative,
    μ multiplicative, and Dirichlet convolution and pointwise products preserve this);
  * `f1AFEu_prime`, `f2AFEu_prime`: the values at a prime, (f * g)(p) = f(p) + g(p);
  * `hasSum_f1AFEu_local`, `hasSum_f2AFEu_local`: Σ_{a≥0} f^{(ν)}(p^a) u^a = f^{(ν)}_p with
    u = p^{−s} (lines 1179-1182), as the Cauchy product of the local series of the factors:
    e_η gives the geometric series Σ_a (p^{−(s+η)})^a = (1 − p^{−(s+η)})^{−1} (Re(s+η) > 0),
    μ gives 1 − u and μe_{w'} gives 1 − p^{−(s+w')} (no condition on w');
  * `summable_f1AFEu`, `summable_f2AFEu`: Σ τ(n)|f^{(ν)}(n)| n^{−Re s} < ∞ for Re s ≥ 6/5 and the
    real parts of the shifts in [−1/10, 1/10] (w': Re w' ≥ −1/10). Each factor is bounded by
    n^{1/10} at n ≥ 1, so |f^{(ν)}(n)| ≤ τ_k(n) n^{1/10} (k = 3, 5), and τ(n), τ_k(n) ≪ n^{1/40}
    (S5Divisor.lean) leave the exponent −21/20 < −1;
  * `hasProd_Zp1Eu`, `hasProd_Zp2Eu`: Z^{(ν)} = ∏_p Z^{(ν)}_p (lines 1198-1203) when every
    ζ-argument has real part > 1, from Mathlib's `riemannZeta_eulerProduct_hasProd` and, for the
    denominator, `HasProd.inv₀` with ζ(z) ≠ 0 for Re z > 1.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4EulerDefs

open Complex

namespace ZetaGap.Paper1

/-! ## e_α, μ, μ e_{w'}: values and multiplicativity -/

theorem nuEu_eAFEu_apply (η : ℂ) (n : ℕ) :
    eAFEu η n = if n = 0 then 0 else (n : ℂ) ^ (-η) := rfl

theorem nuEu_eAFEu_one (η : ℂ) : eAFEu η 1 = 1 := by
  simp [nuEu_eAFEu_apply]

/-- e_η is completely multiplicative. -/
theorem nuEu_eAFEu_mul (η : ℂ) (m n : ℕ) : eAFEu η (m * n) = eAFEu η m * eAFEu η n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [nuEu_eAFEu_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [nuEu_eAFEu_apply]
  simp only [nuEu_eAFEu_apply, Nat.mul_eq_zero, hm.ne', hn.ne', or_self, ite_false]
  push_cast
  exact natCast_mul_cpow m n (-η)

theorem nuEu_eAFEu_pow (η : ℂ) (p a : ℕ) : eAFEu η (p ^ a) = eAFEu η p ^ a := by
  induction a with
  | zero => simp [nuEu_eAFEu_one]
  | succ a ih => rw [pow_succ, nuEu_eAFEu_mul, ih, pow_succ]

theorem nuEu_isMultiplicative_eAFEu (η : ℂ) : (eAFEu η).IsMultiplicative :=
  ⟨nuEu_eAFEu_one η, fun _ => nuEu_eAFEu_mul η _ _⟩

theorem nuEu_isMultiplicative_moebius :
    (ArithmeticFunction.moebius : ArithmeticFunction ℂ).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_moebius.intCast

theorem nuEu_isMultiplicative_cAFEu (α : ℂ) : (cAFEu α).IsMultiplicative :=
  (nuEu_isMultiplicative_eAFEu α).mul nuEu_isMultiplicative_moebius

theorem nuEu_isMultiplicative_muEEu (w' : ℂ) : (muEEu w').IsMultiplicative :=
  nuEu_isMultiplicative_moebius.pmul (nuEu_isMultiplicative_eAFEu w')

theorem isMultiplicative_f1AFEu (α β : ℂ) : (f1AFEu α β).IsMultiplicative :=
  (nuEu_isMultiplicative_cAFEu α).mul (nuEu_isMultiplicative_eAFEu β)

theorem isMultiplicative_f2AFEu (w' α β γ : ℂ) : (f2AFEu w' α β γ).IsMultiplicative :=
  (((nuEu_isMultiplicative_cAFEu α).mul (nuEu_isMultiplicative_eAFEu β)).mul
    (nuEu_isMultiplicative_eAFEu γ)).mul (nuEu_isMultiplicative_muEEu w')

/-! ## Convolution at prime powers -/

/-- (f * g)(p^a) = Σ_{i+j=a} f(p^i) g(p^j). -/
theorem nuEu_mul_prime_pow (f g : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (f * g) (p ^ a) =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal a, f (p ^ kl.1) * g (p ^ kl.2) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => f x * g y),
    Nat.sum_divisors_prime_pow hp, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.pow_div hk hp.pos]

theorem nuEu_mul_prime (f g : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime) :
    (f * g) p = f 1 * g p + f p * g 1 := by
  have h := nuEu_mul_prime_pow f g hp 1
  rw [pow_one] at h
  rw [h, Finset.Nat.antidiagonal_succ]
  simp

theorem nuEu_eAFEu_prime (η : ℂ) {p : ℕ} (hp : p.Prime) : eAFEu η p = (p : ℂ) ^ (-η) := by
  simp [nuEu_eAFEu_apply, hp.ne_zero]

theorem nuEu_moebius_prime {p : ℕ} (hp : p.Prime) :
    (ArithmeticFunction.moebius : ArithmeticFunction ℂ) p = -1 := by
  rw [ArithmeticFunction.intCoe_apply, ArithmeticFunction.moebius_apply_prime hp]
  simp

theorem nuEu_cAFEu_prime (α : ℂ) {p : ℕ} (hp : p.Prime) :
    cAFEu α p = (p : ℂ) ^ (-α) - 1 := by
  rw [cAFEu, nuEu_mul_prime _ _ hp, nuEu_eAFEu_prime α hp, nuEu_moebius_prime hp,
    nuEu_eAFEu_one, nuEu_isMultiplicative_moebius.map_one]
  ring

theorem nuEu_muEEu_prime (w' : ℂ) {p : ℕ} (hp : p.Prime) :
    muEEu w' p = -(p : ℂ) ^ (-w') := by
  rw [muEEu, ArithmeticFunction.pmul_apply, nuEu_moebius_prime hp, nuEu_eAFEu_prime w' hp]
  ring

theorem f1AFEu_prime {p : ℕ} (hp : p.Prime) (α β : ℂ) : f1AFEu α β p = fval1Eu p α β := by
  rw [f1AFEu, nuEu_mul_prime _ _ hp, nuEu_cAFEu_prime α hp, nuEu_eAFEu_prime β hp,
    nuEu_eAFEu_one, (nuEu_isMultiplicative_cAFEu α).map_one, fval1Eu]
  ring

theorem f2AFEu_prime {p : ℕ} (hp : p.Prime) (w' α β γ : ℂ) :
    f2AFEu w' α β γ p = fval2Eu p w' α β γ := by
  have h1 := ((nuEu_isMultiplicative_cAFEu α).mul (nuEu_isMultiplicative_eAFEu β))
  have h2 := h1.mul (nuEu_isMultiplicative_eAFEu γ)
  rw [f2AFEu, nuEu_mul_prime _ _ hp, nuEu_mul_prime _ _ hp, nuEu_mul_prime _ _ hp,
    nuEu_cAFEu_prime α hp, nuEu_eAFEu_prime β hp, nuEu_eAFEu_prime γ hp, nuEu_muEEu_prime w' hp,
    h2.map_one, h1.map_one, (nuEu_isMultiplicative_cAFEu α).map_one,
    (nuEu_isMultiplicative_muEEu w').map_one, fval2Eu]
  simp only [nuEu_eAFEu_one]
  ring

/-! ## Local power series (the Cauchy product at a prime) -/

/-- The local series of a convolution is the Cauchy product of the local series. -/
theorem nuEu_local_mul {f g : ArithmeticFunction ℂ} {p : ℕ} (hp : p.Prime) {X u v : ℂ}
    (hf1 : Summable fun a : ℕ => ‖f (p ^ a) * X ^ a‖)
    (hf2 : HasSum (fun a : ℕ => f (p ^ a) * X ^ a) u)
    (hg1 : Summable fun a : ℕ => ‖g (p ^ a) * X ^ a‖)
    (hg2 : HasSum (fun a : ℕ => g (p ^ a) * X ^ a) v) :
    (Summable fun a : ℕ => ‖(f * g) (p ^ a) * X ^ a‖) ∧
      HasSum (fun a : ℕ => (f * g) (p ^ a) * X ^ a) (u * v) := by
  have key : ∀ a : ℕ, (f * g) (p ^ a) * X ^ a =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal a,
        (f (p ^ kl.1) * X ^ kl.1) * (g (p ^ kl.2) * X ^ kl.2) := by
    intro a
    rw [nuEu_mul_prime_pow f g hp a, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    rw [← hkl, pow_add]
    ring
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hf1 hg1
  simp_rw [key]
  refine ⟨hs, ?_⟩
  have ht := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf1 hg1
  rw [hf2.tsum_eq, hg2.tsum_eq] at ht
  rw [ht]
  exact (hs.of_norm).hasSum

/-- The local series of e_η: Σ_a (p^{−(s+η)})^a = (1 − p^{−(s+η)})^{−1}. -/
theorem nuEu_local_eAFEu {p : ℕ} (hp : p.Prime) {s η : ℂ} (hη : 0 < (s + η).re) :
    (Summable fun a : ℕ => ‖eAFEu η (p ^ a) * ((p : ℂ) ^ (-s)) ^ a‖) ∧
      HasSum (fun a : ℕ => eAFEu η (p ^ a) * ((p : ℂ) ^ (-s)) ^ a) (zlocEu p (s + η)) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hterm : ∀ a : ℕ, eAFEu η (p ^ a) * ((p : ℂ) ^ (-s)) ^ a =
      ((p : ℂ) ^ (-(s + η))) ^ a := by
    intro a
    rw [nuEu_eAFEu_pow, nuEu_eAFEu_prime η hp, ← mul_pow, ← cpow_add _ _ hp0]
    congr 2
    ring
  have hnorm : ‖(p : ℂ) ^ (-(s + η))‖ < 1 := by
    rw [norm_natCast_cpow_of_pos hp.pos]
    apply Real.rpow_lt_one_of_one_lt_of_neg
    · exact_mod_cast hp.one_lt
    · simp only [neg_re]; linarith
  simp_rw [hterm, norm_pow]
  exact ⟨summable_geometric_of_lt_one (norm_nonneg _) hnorm, hasSum_geometric_of_norm_lt_one hnorm⟩

/-- A local series supported on a ∈ {0, 1}. -/
theorem nuEu_local_finite {g : ArithmeticFunction ℂ} {p : ℕ} (hg1 : g 1 = 1)
    (hg2 : ∀ a : ℕ, 2 ≤ a → g (p ^ a) = 0) (X : ℂ) :
    (Summable fun a : ℕ => ‖g (p ^ a) * X ^ a‖) ∧
      HasSum (fun a : ℕ => g (p ^ a) * X ^ a) (1 + g p * X) := by
  have hz : ∀ a ∉ Finset.range 2, g (p ^ a) * X ^ a = 0 := fun a ha => by
    rw [hg2 a (by simp at ha; omega), zero_mul]
  refine ⟨summable_of_ne_finset_zero (s := Finset.range 2) fun a ha => by simp [hz a ha], ?_⟩
  have hsum : ∑ a ∈ Finset.range 2, g (p ^ a) * X ^ a = 1 + g p * X := by
    simp [Finset.sum_range_succ, hg1]
  exact hsum ▸ hasSum_sum_of_ne_finset_zero hz

theorem nuEu_moebius_prime_pow {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : 2 ≤ a) :
    (ArithmeticFunction.moebius : ArithmeticFunction ℂ) (p ^ a) = 0 := by
  rw [ArithmeticFunction.intCoe_apply, ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
  simp [show a ≠ 1 by omega]

theorem nuEu_local_moebius {p : ℕ} (hp : p.Prime) (X : ℂ) :
    (Summable fun a : ℕ => ‖(ArithmeticFunction.moebius : ArithmeticFunction ℂ) (p ^ a) * X ^ a‖) ∧
      HasSum (fun a : ℕ => (ArithmeticFunction.moebius : ArithmeticFunction ℂ) (p ^ a) * X ^ a)
        (1 - X) := by
  have h := nuEu_local_finite nuEu_isMultiplicative_moebius.map_one
    (fun a ha => nuEu_moebius_prime_pow hp ha) X
  rw [nuEu_moebius_prime hp] at h
  convert h using 2
  ring

theorem nuEu_local_muEEu {p : ℕ} (hp : p.Prime) (s w' : ℂ) :
    (Summable fun a : ℕ => ‖muEEu w' (p ^ a) * ((p : ℂ) ^ (-s)) ^ a‖) ∧
      HasSum (fun a : ℕ => muEEu w' (p ^ a) * ((p : ℂ) ^ (-s)) ^ a)
        (1 - (p : ℂ) ^ (-(s + w'))) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h := nuEu_local_finite (nuEu_isMultiplicative_muEEu w').map_one
    (fun a ha => by rw [muEEu, ArithmeticFunction.pmul_apply, nuEu_moebius_prime_pow hp ha,
      zero_mul]) ((p : ℂ) ^ (-s))
  rw [nuEu_muEEu_prime w' hp] at h
  convert h using 2
  rw [show -(s + w') = -w' + -s by ring, cpow_add _ _ hp0]
  ring

theorem hasSum_f1AFEu_local {p : ℕ} (hp : p.Prime) {s α β : ℂ} (hα : 0 < (s + α).re)
    (hβ : 0 < (s + β).re) :
    HasSum (fun a : ℕ => f1AFEu α β (p ^ a) * ((p : ℂ) ^ (-s)) ^ a) (fp1Eu p s α β) := by
  have hα' := nuEu_local_eAFEu hp hα
  have hβ' := nuEu_local_eAFEu hp hβ
  have hμ := nuEu_local_moebius hp ((p : ℂ) ^ (-s))
  have hc := nuEu_local_mul hp hα'.1 hα'.2 hμ.1 hμ.2
  have hf := nuEu_local_mul hp hc.1 hc.2 hβ'.1 hβ'.2
  rw [f1AFEu, cAFEu, show fp1Eu p s α β =
    zlocEu p (s + α) * (1 - (p : ℂ) ^ (-s)) * zlocEu p (s + β) by rw [fp1Eu]; ring]
  exact hf.2

theorem hasSum_f2AFEu_local {p : ℕ} (hp : p.Prime) {s w' α β γ : ℂ} (hα : 0 < (s + α).re)
    (hβ : 0 < (s + β).re) (hγ : 0 < (s + γ).re) :
    HasSum (fun a : ℕ => f2AFEu w' α β γ (p ^ a) * ((p : ℂ) ^ (-s)) ^ a) (fp2Eu p s w' α β γ) := by
  have hα' := nuEu_local_eAFEu hp hα
  have hβ' := nuEu_local_eAFEu hp hβ
  have hγ' := nuEu_local_eAFEu hp hγ
  have hμ := nuEu_local_moebius hp ((p : ℂ) ^ (-s))
  have hm := nuEu_local_muEEu hp s w'
  have hc := nuEu_local_mul hp hα'.1 hα'.2 hμ.1 hμ.2
  have h1 := nuEu_local_mul hp hc.1 hc.2 hβ'.1 hβ'.2
  have h2 := nuEu_local_mul hp h1.1 h1.2 hγ'.1 hγ'.2
  have hf := nuEu_local_mul hp h2.1 h2.2 hm.1 hm.2
  rw [f2AFEu, cAFEu, show fp2Eu p s w' α β γ =
    zlocEu p (s + α) * (1 - (p : ℂ) ^ (-s)) * zlocEu p (s + β) * zlocEu p (s + γ) *
      (1 - (p : ℂ) ^ (-(s + w'))) by rw [fp2Eu]; ring]
  exact hf.2

/-! ## The Euler products of Z^{(1)}, Z^{(2)} -/

theorem nuEu_hasProd_zloc {z : ℂ} (hz : 1 < z.re) :
    HasProd (fun p : Nat.Primes => zlocEu p z) (riemannZeta z) :=
  riemannZeta_eulerProduct_hasProd hz

theorem nuEu_hasProd_zloc_inv {z : ℂ} (hz : 1 < z.re) :
    HasProd (fun p : Nat.Primes => 1 - ((p : ℕ) : ℂ) ^ (-z)) (riemannZeta z)⁻¹ := by
  have h := (nuEu_hasProd_zloc hz).inv₀ (riemannZeta_ne_zero_of_one_lt_re hz)
  simpa only [zlocEu, inv_inv] using h

theorem hasProd_Zp1Eu {s w α β : ℂ} (h1 : 1 < (s + α).re) (h2 : 1 < (s + β).re)
    (h3 : 1 < (1 + w - (s - 1)).re) (h4 : 1 < (1 + w).re) (h5 : 1 < s.re)
    (h6 : 1 < (1 + w + α).re) (h7 : 1 < (1 + w + β).re) :
    HasProd (fun p : Nat.Primes => Zp1Eu p s w α β) (Z1Eu s w α β) := by
  have h := ((((nuEu_hasProd_zloc h1).mul (nuEu_hasProd_zloc h2)).mul
    (nuEu_hasProd_zloc h3)).mul (nuEu_hasProd_zloc h4)).mul
    (((nuEu_hasProd_zloc_inv h5).mul (nuEu_hasProd_zloc_inv h6)).mul (nuEu_hasProd_zloc_inv h7))
  convert h using 1
  all_goals first | rfl | simp only [Z1Eu, div_eq_mul_inv, mul_inv]

theorem hasProd_Zp2Eu {s w w' α β γ : ℂ} (h1 : 1 < (s + α).re) (h2 : 1 < (s + β).re)
    (h3 : 1 < (s + γ).re) (h4 : 1 < (1 + w - (s - 1)).re) (h5 : 1 < (1 + w).re)
    (h6 : 1 < (1 + w + w').re) (h7 : 1 < s.re) (h8 : 1 < (s + w').re)
    (h9 : 1 < (1 + w + α).re) (h10 : 1 < (1 + w + β).re) (h11 : 1 < (1 + w + γ).re) :
    HasProd (fun p : Nat.Primes => Zp2Eu p s w w' α β γ) (Z2Eu s w w' α β γ) := by
  have h := ((((((nuEu_hasProd_zloc h1).mul (nuEu_hasProd_zloc h2)).mul
    (nuEu_hasProd_zloc h3)).mul (nuEu_hasProd_zloc h4)).mul (nuEu_hasProd_zloc h5)).mul
    (nuEu_hasProd_zloc h6)).mul
    (((((nuEu_hasProd_zloc_inv h7).mul (nuEu_hasProd_zloc_inv h8)).mul
      (nuEu_hasProd_zloc_inv h9)).mul (nuEu_hasProd_zloc_inv h10)).mul
        (nuEu_hasProd_zloc_inv h11))
  convert h using 1
  all_goals first | rfl | simp only [Z2Eu, div_eq_mul_inv, mul_inv]

/-! ## Absolute convergence (for Re s ≥ 6/5) -/

/-- If |F(n)| ≤ A(n) n^c and |G(n)| ≤ B(n) n^c then |(F * G)(n)| ≤ (A * B)(n) n^c. -/
theorem nuEu_norm_mul_le {F G : ArithmeticFunction ℂ} {A B : ArithmeticFunction ℕ} {c : ℝ}
    (hF : ∀ n : ℕ, ‖F n‖ ≤ (A n : ℝ) * (n : ℝ) ^ c)
    (hG : ∀ n : ℕ, ‖G n‖ ≤ (B n : ℝ) * (n : ℝ) ^ c) (n : ℕ) :
    ‖(F * G) n‖ ≤ ((A * B) n : ℝ) * (n : ℝ) ^ c := by
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Nat.cast_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  rw [Nat.mem_divisorsAntidiagonal] at hx
  rw [norm_mul, Nat.cast_mul, ← hx.1, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  calc ‖F x.1‖ * ‖G x.2‖ ≤ ((A x.1 : ℝ) * (x.1 : ℝ) ^ c) * ((B x.2 : ℝ) * (x.2 : ℝ) ^ c) :=
        mul_le_mul (hF _) (hG _) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem nuEu_norm_eAFEu_le {η : ℂ} (hη : -(1 / 10) ≤ η.re) (n : ℕ) :
    ‖eAFEu η n‖ ≤
      ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 10) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [nuEu_eAFEu_apply, ite_eq_right hn, ArithmeticFunction.zeta_apply, ite_eq_right hn, Nat.cast_one,
    one_mul, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), neg_re]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
    (by linarith)

theorem nuEu_norm_moebius_le_one (n : ℕ) :
    ‖(ArithmeticFunction.moebius : ArithmeticFunction ℂ) n‖ ≤ 1 := by
  rw [ArithmeticFunction.intCoe_apply, Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

theorem nuEu_norm_moebius_le (n : ℕ) :
    ‖(ArithmeticFunction.moebius : ArithmeticFunction ℂ) n‖ ≤
      ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 10) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [ArithmeticFunction.zeta_apply, ite_eq_right hn, Nat.cast_one, one_mul]
  exact (nuEu_norm_moebius_le_one n).trans (Real.one_le_rpow
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) (by norm_num))

theorem nuEu_norm_muEEu_le {w' : ℂ} (hw' : -(1 / 10) ≤ w'.re) (n : ℕ) :
    ‖muEEu w' n‖ ≤
      ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 10) := by
  rw [muEEu, ArithmeticFunction.pmul_apply, norm_mul]
  calc ‖(ArithmeticFunction.moebius : ArithmeticFunction ℂ) n‖ * ‖eAFEu w' n‖ ≤ 1 * ‖eAFEu w' n‖ :=
        mul_le_mul_of_nonneg_right (nuEu_norm_moebius_le_one n) (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact nuEu_norm_eAFEu_le hw' n

/-- The summability criterion: |F(n)| ≤ τ_j(n) n^{1/10} and Re s ≥ 6/5 give
    Σ τ(n)|F(n)| n^{−Re s} < ∞ (τ(n), τ_j(n) ≪ n^{1/40}, exponent −21/20 < −1). -/
theorem nuEu_summable_of_le {F : ArithmeticFunction ℂ} {j : ℕ} (hj : 1 ≤ j)
    (hF : ∀ n : ℕ, ‖F n‖ ≤ (tauJ j n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 10)) {σ : ℝ} (hσ : 6 / 5 ≤ σ) :
    Summable (fun n : ℕ => (n.divisors.card : ℝ) * ‖F n‖ * (n : ℝ) ^ (-σ)) := by
  obtain ⟨C1, hC1, h1⟩ := exists_card_divisors_le (1 / 40) (by norm_num)
  obtain ⟨C2, hC2, h2⟩ := exists_tauJ_le j hj (1 / 40) (by norm_num)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((Real.summable_nat_rpow.mpr (show (-21 / 20 : ℝ) < -1 by norm_num)).mul_left (C1 * C2))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  calc (n.divisors.card : ℝ) * ‖F n‖ * (n : ℝ) ^ (-σ)
      ≤ (C1 * (n : ℝ) ^ ((1 : ℝ) / 40)) *
          (C2 * (n : ℝ) ^ ((1 : ℝ) / 40) * (n : ℝ) ^ ((1 : ℝ) / 10)) *
            (n : ℝ) ^ (-(6 / 5 : ℝ)) := by
        gcongr
        · exact h1 n hn
        · exact (hF n).trans (mul_le_mul_of_nonneg_right (h2 n hn) (by positivity))
    _ = C1 * C2 * (n : ℝ) ^ (-21 / 20 : ℝ) := by
        rw [show (-21 / 20 : ℝ) = 1 / 40 + 1 / 40 + 1 / 10 + -(6 / 5) by norm_num,
          Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_add hn0]
        ring

theorem summable_f1AFEu {s α β : ℂ} (hs : 6 / 5 ≤ s.re) (hα : |α.re| ≤ 1 / 10)
    (hβ : |β.re| ≤ 1 / 10) :
    Summable (fun n : ℕ => (n.divisors.card : ℝ) * ‖f1AFEu α β n‖ * (n : ℝ) ^ (-s.re)) := by
  refine nuEu_summable_of_le (j := 3) (by norm_num) (fun n => ?_) hs
  have h := nuEu_norm_mul_le (nuEu_norm_mul_le (nuEu_norm_eAFEu_le (abs_le.mp hα).1)
    nuEu_norm_moebius_le) (nuEu_norm_eAFEu_le (abs_le.mp hβ).1) n
  rwa [tauJ, pow_three']

theorem summable_f2AFEu {s w' α β γ : ℂ} (hs : 6 / 5 ≤ s.re) (hw' : -(1 / 10) ≤ w'.re)
    (hα : |α.re| ≤ 1 / 10) (hβ : |β.re| ≤ 1 / 10) (hγ : |γ.re| ≤ 1 / 10) :
    Summable (fun n : ℕ => (n.divisors.card : ℝ) * ‖f2AFEu w' α β γ n‖ * (n : ℝ) ^ (-s.re)) := by
  refine nuEu_summable_of_le (j := 5) (by norm_num) (fun n => ?_) hs
  have h := nuEu_norm_mul_le (nuEu_norm_mul_le (nuEu_norm_mul_le (nuEu_norm_mul_le
    (nuEu_norm_eAFEu_le (abs_le.mp hα).1) nuEu_norm_moebius_le)
    (nuEu_norm_eAFEu_le (abs_le.mp hβ).1)) (nuEu_norm_eAFEu_le (abs_le.mp hγ).1))
    (nuEu_norm_muEEu_le hw') n
  rwa [tauJ, show (5 : ℕ) = 0 + 1 + 1 + 1 + 1 + 1 from rfl, pow_succ, pow_succ, pow_succ,
    pow_succ, pow_succ, pow_zero, one_mul]

end ZetaGap.Paper1
