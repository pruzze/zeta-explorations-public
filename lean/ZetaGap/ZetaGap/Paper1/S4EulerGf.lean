/-
  ZetaGap/Paper1/S4EulerGf.lean -- the Euler product of 𝒢_f, the first claim of Proposition
  prop:euler of paper 1 (Section 4.5, lines 1183-1196 and the proof lines 1211-1220 of
  `after-grh/paper1-arxiv/cgg-family-arxiv.tex`; milestone M6e):

    "Where 𝒢_f converges absolutely, 𝒢_f = ∏_p E_p with
     E_p = f_p(s)(1 − p^{x−w}) + p^{x−w} p/(p−1) (p ≠ q), E_q = 1 + q^{x−w}/(q−1) − q^{−1−w}f(q)."

  `GfEu_hasProd`: for f multiplicative on coprime arguments with f(1) = 1, q prime,
  Re(s − 1 − w) < 0 and Σ_n τ(n)|f(n)| n^{−Re s} < ∞, the product ∏_p `EfacEu f q p s w`
  converges (`HasProd`) to `GfEu f q s w` = 𝒢_f(s,w).

  Proof. The summand of 𝒢_f is written as a function `gfEu_term` of the triple (k,l,m) (the
  inner m-sum `Dser` unfolded). It is dominated by k^{Re(s−1−w)}/φ(k) · |f(lm)| (lm)^{−Re s}
  (since l^{−1−Re w} ≤ l^{−Re s}); the k-sum converges by S4KLSum's `exists_totient_inv_le`, the
  (l,m)-sum by the hypothesis on f (at most τ(n) pairs with lm = n). Hence the triple family is
  absolutely summable, its iterated sum is 𝒢_f (`gfEu_tsum_term`), and its sum fiberwise along
  klm = n is Σ_n F(n), F(n) := Σ_{klm=n} (summand) (`gfEu_F`, two nested divisor antidiagonals).
  F is multiplicative (the conditions on (k,l,m) are local at each prime; `gfEu_term_mul`,
  `gfEu_tri_mul`), so Mathlib's `EulerProduct.eulerProduct_hasProd` gives
  Σ_n F(n) = ∏_p Σ_e F(p^e). Finally Σ_e F(p^e) is computed from the local triples
  (1,1,p^a), (1,p,p^a), (p,1,1) (`gfEu_local`): for p ≠ q it is
  f_p − p^{−1−w}(f_p − 1)p^s + p^{x−w}/(p−1) = E_p, and for p = q (no q in m) it is
  1 − q^{−1−w}f(q) + q^{x−w}/(q−1) = E_q, x = s − 1.

  Junk values: `Nat.totient 0 = 0` and 0^z never occur (k, l, m ≥ 1 in `gfEu_term`); the tsums
  in `GfEu`, `Dser` and `EfacEu` are all of absolutely summable families here.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4EulerDefs
import ZetaGap.Paper1.S4KLSum

open Complex

namespace ZetaGap.Paper1

/-! ## Generic divisor-antidiagonal facts -/

open Finset in
/-- Reindexing the antidiagonal of a coprime product (as in Mathlib's proof of
    `ArithmeticFunction.IsMultiplicative.mul`). -/
private lemma gfEu_sum_ad_mul {M : Type*} [AddCommMonoid M] {m n : ℕ} (cop : Nat.Coprime m n)
    (g : ℕ × ℕ → M) :
    ∑ x ∈ (m * n).divisorsAntidiagonal, g x =
      ∑ x ∈ m.divisorsAntidiagonal, ∑ y ∈ n.divisorsAntidiagonal, g (x.1 * y.1, x.2 * y.2) := by
  rw [← sum_product']
  symm
  apply sum_nbij fun ((i, j), k, l) ↦ (i * k, j * l)
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ h
    simp only [Nat.mem_divisorsAntidiagonal, Ne, mem_product] at h
    rcases h with ⟨⟨rfl, ha⟩, ⟨rfl, hb⟩⟩
    simp only [Nat.mem_divisorsAntidiagonal, mul_eq_zero, Ne]
    constructor
    · ring
    rw [mul_eq_zero] at *
    exact not_or_intro ha hb
  · simp only [Set.InjOn, mem_coe, Nat.mem_divisorsAntidiagonal, mem_product, Prod.mk_inj]
    rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ ⟨⟨rfl, ha⟩, ⟨rfl, hb⟩⟩ ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩ hcd h
    ext
    · trans Nat.gcd (a1 * a2) (a1 * b1)
      · rw [Nat.gcd_mul_left, cop.coprime_mul_left.coprime_mul_right_right.gcd_eq_one, mul_one]
      · rw [← hcd.1.1, ← hcd.2.1] at cop
        rw [← hcd.1.1, h.1, Nat.gcd_mul_left,
          cop.coprime_mul_left.coprime_mul_right_right.gcd_eq_one, mul_one]
    · trans Nat.gcd (a1 * a2) (a2 * b2)
      · rw [mul_comm, Nat.gcd_mul_left, cop.coprime_mul_right.coprime_mul_left_right.gcd_eq_one,
          mul_one]
      · rw [← hcd.1.1, ← hcd.2.1] at cop
        rw [← hcd.1.1, h.2, mul_comm, Nat.gcd_mul_left,
          cop.coprime_mul_right.coprime_mul_left_right.gcd_eq_one, mul_one]
    · trans Nat.gcd (b1 * b2) (a1 * b1)
      · rw [mul_comm, Nat.gcd_mul_right,
          cop.coprime_mul_right.coprime_mul_left_right.symm.gcd_eq_one, one_mul]
      · rw [← hcd.1.1, ← hcd.2.1] at cop
        rw [← hcd.2.1, h.1, mul_comm c1 d1, Nat.gcd_mul_left,
          cop.coprime_mul_right.coprime_mul_left_right.symm.gcd_eq_one, mul_one]
    · trans Nat.gcd (b1 * b2) (a2 * b2)
      · rw [Nat.gcd_mul_right, cop.coprime_mul_left.coprime_mul_right_right.symm.gcd_eq_one,
          one_mul]
      · rw [← hcd.1.1, ← hcd.2.1] at cop
        rw [← hcd.2.1, h.2, Nat.gcd_mul_right,
          cop.coprime_mul_left.coprime_mul_right_right.symm.gcd_eq_one, one_mul]
  · simp only [Set.SurjOn, Set.subset_def, mem_coe, Nat.mem_divisorsAntidiagonal, mem_product,
      Set.mem_image]
    rintro ⟨b1, b2⟩ h
    use ((b1.gcd m, b2.gcd m), (b1.gcd n, b2.gcd n))
    rw [← cop.gcd_mul _, ← cop.gcd_mul _, ← h.1, Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul cop h.1,
      Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul cop.symm _]
    · rw [Ne, mul_eq_zero, not_or] at h
      simp [h.2.1, h.2.2]
    rw [mul_comm n m, h.1]
  · intros; rfl

/-- The sum of g(k,l,m) over the triples with k·l·m = n, as two nested divisor antidiagonals. -/
noncomputable def gfEu_tri {E : Type*} [AddCommMonoid E] (g : ℕ → ℕ → ℕ → E) (n : ℕ) : E :=
  ∑ x ∈ n.divisorsAntidiagonal, ∑ y ∈ x.2.divisorsAntidiagonal, g x.1 y.1 y.2

/-- The finset of triples (k,l,m) with k·l·m = n (n ≠ 0). -/
private noncomputable def gfEu_triSet (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((n.divisorsAntidiagonal).sigma fun x => x.2.divisorsAntidiagonal).image
    fun z => (z.1.1, z.2.1, z.2.2)

private lemma gfEu_fiber_eq {n : ℕ} (hn : n ≠ 0) :
    (fun b : ℕ × ℕ × ℕ => b.1 * b.2.1 * b.2.2) ⁻¹' {n} = ↑(gfEu_triSet n) := by
  ext ⟨k, l, m⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, gfEu_triSet, Finset.coe_image,
    Finset.coe_sigma, Set.mem_image, Set.mem_sigma_iff, Finset.mem_coe,
    Nat.mem_divisorsAntidiagonal, Prod.mk.injEq, Sigma.exists]
  constructor
  · rintro rfl
    refine ⟨(k, l * m), (l, m), ⟨⟨by ring, hn⟩, rfl, ?_⟩, rfl, rfl, rfl⟩
    intro h
    apply hn
    simp only at h
    rw [mul_assoc, h, mul_zero]
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨⟨h1, -⟩, h2, -⟩, rfl, rfl, rfl⟩
    simp only at h1 h2 ⊢
    rw [mul_assoc, h2, h1]

private lemma gfEu_tsum_fiber {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (g : ℕ → ℕ → ℕ → E) (hz : ∀ k l m, k * l * m = 0 → g k l m = 0) (n : ℕ) :
    ∑' b : (fun b : ℕ × ℕ × ℕ => b.1 * b.2.1 * b.2.2) ⁻¹' {n}, g b.1.1 b.1.2.1 b.1.2.2 =
      gfEu_tri g n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [gfEu_tri, Nat.divisorsAntidiagonal_zero, Finset.sum_empty]
    have : ∀ b : (fun b : ℕ × ℕ × ℕ => b.1 * b.2.1 * b.2.2) ⁻¹' {0},
        g b.1.1 b.1.2.1 b.1.2.2 = 0 := fun b => hz _ _ _ b.2
    simp [this]
  · rw [gfEu_fiber_eq hn, Finset.tsum_subtype' (gfEu_triSet n) fun b => g b.1 b.2.1 b.2.2,
      gfEu_triSet, Finset.sum_image, Finset.sum_sigma, gfEu_tri]
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ h' he
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe,
      Nat.mem_divisorsAntidiagonal] at h h'
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rw [← h.2.1, ← h'.2.1]

/-- Summing a summable family over the triples fiberwise along k·l·m. -/
private lemma gfEu_hasSum_tri {E : Type*} [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]
    [CompleteSpace E] [T2Space E] (g : ℕ → ℕ → ℕ → E)
    (hz : ∀ k l m, k * l * m = 0 → g k l m = 0) {a : E}
    (h : HasSum (fun b : ℕ × ℕ × ℕ => g b.1 b.2.1 b.2.2) a) : HasSum (gfEu_tri g) a := by
  have := h.tsum_fiberwise (fun b : ℕ × ℕ × ℕ => b.1 * b.2.1 * b.2.2)
  simpa only [gfEu_tsum_fiber g hz] using this

/-- Conversely, for nonnegative families, summability of the fiber sums. -/
private lemma gfEu_summable_of_tri (g : ℕ → ℕ → ℕ → ℝ) (hg : ∀ k l m, 0 ≤ g k l m)
    (hz : ∀ k l m, k * l * m = 0 → g k l m = 0) (h : Summable (gfEu_tri g)) :
    Summable (fun b : ℕ × ℕ × ℕ => g b.1 b.2.1 b.2.2) := by
  rw [summable_partition (fun b => hg _ _ _)
    (s := fun n => (fun b : ℕ × ℕ × ℕ => b.1 * b.2.1 * b.2.2) ⁻¹' {n})
    (fun b => ⟨_, rfl, fun _ h => h.symm⟩)]
  refine ⟨fun n => ?_, by simpa only [gfEu_tsum_fiber g hz] using h⟩
  rcases eq_or_ne n 0 with rfl | hn
  · have : (fun b : (fun b : ℕ × ℕ × ℕ => b.1 * b.2.1 * b.2.2) ⁻¹' {0} =>
        g b.1.1 b.1.2.1 b.1.2.2) = 0 := funext fun b => hz _ _ _ b.2
    rw [this]
    exact summable_zero
  · rw [gfEu_fiber_eq hn]
    exact (gfEu_triSet n).summable (fun b => g b.1 b.2.1 b.2.2)

/-- Multiplicativity of the fiber sums of a jointly multiplicative family. -/
private lemma gfEu_tri_mul {R : Type*} [CommSemiring R] (g : ℕ → ℕ → ℕ → R)
    (hg : ∀ k₁ l₁ m₁ k₂ l₂ m₂ : ℕ, Nat.Coprime (k₁ * l₁ * m₁) (k₂ * l₂ * m₂) →
      g (k₁ * k₂) (l₁ * l₂) (m₁ * m₂) = g k₁ l₁ m₁ * g k₂ l₂ m₂)
    {a b : ℕ} (hab : Nat.Coprime a b) : gfEu_tri g (a * b) = gfEu_tri g a * gfEu_tri g b := by
  unfold gfEu_tri
  rw [gfEu_sum_ad_mul hab, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun x' hx' => ?_
  rw [Nat.mem_divisorsAntidiagonal] at hx hx'
  have hc : Nat.Coprime x.2 x'.2 :=
    (hab.coprime_dvd_left (Dvd.intro_left _ hx.1)).coprime_dvd_right (Dvd.intro_left _ hx'.1)
  dsimp only
  rw [gfEu_sum_ad_mul hc, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun y' hy' => ?_
  rw [Nat.mem_divisorsAntidiagonal] at hy hy'
  apply hg
  rw [mul_assoc, hy.1, hx.1, mul_assoc, hy'.1, hx'.1]
  exact hab

/-! ## The summand of 𝒢_f as a function of (k, l, m) -/

/-- The summand of 𝒢_f indexed by the triple (k, l, m): μ(l) k^{s−1−w}/φ(k) l^{−1−w} f(lm) m^{−s}
    on coprime squarefree k, l ≥ 1 and m ≥ 1 prime to kq, and 0 otherwise. -/
noncomputable def gfEu_term (f : ℕ → ℂ) (q : ℕ) (s w : ℂ) (k l m : ℕ) : ℂ :=
  if 1 ≤ k ∧ 1 ≤ l ∧ Squarefree k ∧ Squarefree l ∧ Nat.Coprime k l then
    ((ArithmeticFunction.moebius l : ℤ) : ℂ) * (k : ℂ) ^ (s - 1 - w) / ((Nat.totient k : ℕ) : ℂ) *
      (l : ℂ) ^ (-1 - w) *
      (if m ≠ 0 ∧ Nat.Coprime m (k * q) then f (l * m) * (m : ℂ) ^ (-s) else 0)
  else 0

private lemma gfEu_term_eq (f : ℕ → ℂ) (q : ℕ) (s w : ℂ) (k l m : ℕ) :
    gfEu_term f q s w k l m =
      if (1 ≤ k ∧ 1 ≤ l ∧ Squarefree k ∧ Squarefree l ∧ Nat.Coprime k l) ∧
          (m ≠ 0 ∧ Nat.Coprime m (k * q)) then
        ((ArithmeticFunction.moebius l : ℤ) : ℂ) * (k : ℂ) ^ (s - 1 - w) /
          ((Nat.totient k : ℕ) : ℂ) * (l : ℂ) ^ (-1 - w) * (f (l * m) * (m : ℂ) ^ (-s))
      else 0 := by
  unfold gfEu_term
  by_cases h₁ : 1 ≤ k ∧ 1 ≤ l ∧ Squarefree k ∧ Squarefree l ∧ Nat.Coprime k l
  · rw [ite_eq_left h₁]
    by_cases h₂ : m ≠ 0 ∧ Nat.Coprime m (k * q)
    · rw [ite_eq_left h₂, ite_eq_left ⟨h₁, h₂⟩]
    · rw [ite_eq_right h₂, ite_eq_right (fun h => h₂ h.2), mul_zero]
  · rw [ite_eq_right h₁, ite_eq_right (fun h => h₁ h.1)]

private lemma gfEu_term_mul {f : ℕ → ℂ} (hmul : ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n)
    (q : ℕ) (s w : ℂ) (k₁ l₁ m₁ k₂ l₂ m₂ : ℕ) (h : Nat.Coprime (k₁ * l₁ * m₁) (k₂ * l₂ * m₂)) :
    gfEu_term f q s w (k₁ * k₂) (l₁ * l₂) (m₁ * m₂) =
      gfEu_term f q s w k₁ l₁ m₁ * gfEu_term f q s w k₂ l₂ m₂ := by
  have H : ∀ d₁ d₂, d₁ ∣ k₁ * l₁ * m₁ → d₂ ∣ k₂ * l₂ * m₂ → Nat.Coprime d₁ d₂ :=
    fun d₁ d₂ h₁ h₂ => (h.coprime_dvd_left h₁).coprime_dvd_right h₂
  have hkk := H k₁ k₂ ⟨l₁ * m₁, by ring⟩ ⟨l₂ * m₂, by ring⟩
  have hll := H l₁ l₂ ⟨k₁ * m₁, by ring⟩ ⟨k₂ * m₂, by ring⟩
  have hmm := H m₁ m₂ ⟨k₁ * l₁, by ring⟩ ⟨k₂ * l₂, by ring⟩
  have hkl := H k₁ l₂ ⟨l₁ * m₁, by ring⟩ ⟨k₂ * m₂, by ring⟩
  have hlk := (H l₁ k₂ ⟨k₁ * m₁, by ring⟩ ⟨l₂ * m₂, by ring⟩).symm
  have hkm := (H k₁ m₂ ⟨l₁ * m₁, by ring⟩ ⟨k₂ * l₂, by ring⟩).symm
  have hmk := H m₁ k₂ ⟨k₁ * l₁, by ring⟩ ⟨l₂ * m₂, by ring⟩
  have hlm := H (l₁ * m₁) (l₂ * m₂) ⟨k₁, by ring⟩ ⟨k₂, by ring⟩
  have hP : ((1 ≤ k₁ * k₂ ∧ 1 ≤ l₁ * l₂ ∧ Squarefree (k₁ * k₂) ∧ Squarefree (l₁ * l₂) ∧
        Nat.Coprime (k₁ * k₂) (l₁ * l₂)) ∧
        (m₁ * m₂ ≠ 0 ∧ Nat.Coprime (m₁ * m₂) (k₁ * k₂ * q))) ↔
      ((1 ≤ k₁ ∧ 1 ≤ l₁ ∧ Squarefree k₁ ∧ Squarefree l₁ ∧ Nat.Coprime k₁ l₁) ∧
        (m₁ ≠ 0 ∧ Nat.Coprime m₁ (k₁ * q))) ∧
      ((1 ≤ k₂ ∧ 1 ≤ l₂ ∧ Squarefree k₂ ∧ Squarefree l₂ ∧ Nat.Coprime k₂ l₂) ∧
        (m₂ ≠ 0 ∧ Nat.Coprime m₂ (k₂ * q))) := by
    simp only [Nat.one_le_iff_ne_zero, ne_eq, mul_eq_zero, not_or, Nat.squarefree_mul_iff,
      Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
    tauto
  have hval : ((ArithmeticFunction.moebius (l₁ * l₂) : ℤ) : ℂ) * ((k₁ * k₂ : ℕ) : ℂ) ^ (s - 1 - w) /
        ((Nat.totient (k₁ * k₂) : ℕ) : ℂ) * ((l₁ * l₂ : ℕ) : ℂ) ^ (-1 - w) *
        (f (l₁ * l₂ * (m₁ * m₂)) * ((m₁ * m₂ : ℕ) : ℂ) ^ (-s)) =
      (((ArithmeticFunction.moebius l₁ : ℤ) : ℂ) * (k₁ : ℂ) ^ (s - 1 - w) /
          ((Nat.totient k₁ : ℕ) : ℂ) * (l₁ : ℂ) ^ (-1 - w) * (f (l₁ * m₁) * (m₁ : ℂ) ^ (-s))) *
        (((ArithmeticFunction.moebius l₂ : ℤ) : ℂ) * (k₂ : ℂ) ^ (s - 1 - w) /
          ((Nat.totient k₂ : ℕ) : ℂ) * (l₂ : ℂ) ^ (-1 - w) * (f (l₂ * m₂) * (m₂ : ℂ) ^ (-s))) := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hll, Nat.totient_mul hkk,
      show l₁ * l₂ * (m₁ * m₂) = (l₁ * m₁) * (l₂ * m₂) by ring, hmul _ _ hlm]
    push_cast
    rw [natCast_mul_cpow, natCast_mul_cpow, natCast_mul_cpow]
    ring
  rw [gfEu_term_eq, gfEu_term_eq, gfEu_term_eq]
  by_cases h₁ : (1 ≤ k₁ ∧ 1 ≤ l₁ ∧ Squarefree k₁ ∧ Squarefree l₁ ∧ Nat.Coprime k₁ l₁) ∧
      (m₁ ≠ 0 ∧ Nat.Coprime m₁ (k₁ * q))
  · by_cases h₂ : (1 ≤ k₂ ∧ 1 ≤ l₂ ∧ Squarefree k₂ ∧ Squarefree l₂ ∧ Nat.Coprime k₂ l₂) ∧
        (m₂ ≠ 0 ∧ Nat.Coprime m₂ (k₂ * q))
    · rw [ite_eq_left (hP.2 ⟨h₁, h₂⟩), ite_eq_left h₁, ite_eq_left h₂, hval]
    · rw [ite_eq_right (fun h' => h₂ (hP.1 h').2), ite_eq_right h₂, mul_zero]
  · rw [ite_eq_right (fun h' => h₁ (hP.1 h').1), ite_eq_right h₁, zero_mul]

private lemma gfEu_term_zero (f : ℕ → ℂ) (q : ℕ) (s w : ℂ) (k l m : ℕ) (h : k * l * m = 0) :
    gfEu_term f q s w k l m = 0 := by
  rw [gfEu_term_eq, ite_eq_right]
  rintro ⟨⟨hk, hl, -⟩, hm, -⟩
  rcases Nat.mul_eq_zero.1 h with h | h
  · rcases Nat.mul_eq_zero.1 h with h | h <;> omega
  · exact hm h

/-- The k-weight k^{Re(s−1−w)}/φ(k) of the majorant. -/
private noncomputable def gfEu_B (c : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else (k : ℝ) ^ c / ((Nat.totient k : ℕ) : ℝ)

/-- The (l,m)-weight |f(lm)| (lm)^{−σ} of the majorant. -/
private noncomputable def gfEu_V (f : ℕ → ℂ) (σ : ℝ) (l m : ℕ) : ℝ :=
  if l ≠ 0 ∧ m ≠ 0 then ‖f (l * m)‖ * ((l * m : ℕ) : ℝ) ^ (-σ) else 0

private lemma gfEu_B_nonneg (c : ℝ) (k : ℕ) : 0 ≤ gfEu_B c k := by
  unfold gfEu_B; split_ifs <;> positivity

private lemma gfEu_V_nonneg (f : ℕ → ℂ) (σ : ℝ) (l m : ℕ) : 0 ≤ gfEu_V f σ l m := by
  unfold gfEu_V; split_ifs <;> positivity

private lemma gfEu_summable_B {c : ℝ} (hc : c < 0) : Summable (gfEu_B c) := by
  obtain ⟨B, hB1, hB⟩ := exists_totient_inv_le (δ := -c / 2) (by linarith)
  have hs : Summable (fun k : ℕ => B * (k : ℝ) ^ (c / 2 - 1)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left B
  refine hs.of_nonneg_of_le (gfEu_B_nonneg c) fun k => ?_
  unfold gfEu_B
  split_ifs with hk
  · exact mul_nonneg (by linarith) (by positivity)
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    calc (k : ℝ) ^ c / ((Nat.totient k : ℕ) : ℝ)
        = (k : ℝ) ^ c * ((Nat.totient k : ℕ) : ℝ)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (k : ℝ) ^ c * (B * (k : ℝ) ^ (-c / 2 - 1)) :=
          mul_le_mul_of_nonneg_left (hB k hk1) (by positivity)
      _ = B * (k : ℝ) ^ (c / 2 - 1) := by
          rw [mul_left_comm, ← Real.rpow_add hk0]; ring_nf

private lemma gfEu_summable_V {f : ℕ → ℂ} {σ : ℝ}
    (hsum : Summable (fun n : ℕ => (n.divisors.card : ℝ) * ‖f n‖ * (n : ℝ) ^ (-σ))) :
    Summable (fun p : ℕ × ℕ => gfEu_V f σ p.1 p.2) := by
  set U : ℕ → ℕ → ℕ → ℝ := fun k l m => if k = 1 then gfEu_V f σ l m else 0 with hU
  have hUz : ∀ k l m, k * l * m = 0 → U k l m = 0 := by
    intro k l m h
    simp only [hU, gfEu_V]
    split_ifs with h1 h2 <;> try rfl
    subst h1
    rcases Nat.mul_eq_zero.1 h with h | h
    · rcases Nat.mul_eq_zero.1 h with h | h <;> omega
    · exact absurd h h2.2
  have htri : gfEu_tri U = fun n : ℕ => (n.divisors.card : ℝ) * ‖f n‖ * (n : ℝ) ^ (-σ) := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [gfEu_tri]
    unfold gfEu_tri
    rw [Finset.sum_eq_single_of_mem (1, n) (by simp [hn])]
    · simp only [hU, ite_true]
      rw [Finset.sum_congr rfl (g := fun _ => ‖f n‖ * (n : ℝ) ^ (-σ))]
      · rw [Finset.sum_const, ← Nat.map_div_right_divisors, Finset.card_map, nsmul_eq_mul,
          mul_assoc]
      · intro y hy
        rw [Nat.mem_divisorsAntidiagonal] at hy
        have h1 : y.1 ≠ 0 := fun h => hn (by rw [← hy.1, h, zero_mul])
        have h2 : y.2 ≠ 0 := fun h => hn (by rw [← hy.1, h, mul_zero])
        simp only [gfEu_V, ite_eq_left (And.intro h1 h2), hy.1]
    · intro x hx hne
      refine Finset.sum_eq_zero fun y _ => ?_
      have : x.1 ≠ 1 := by
        intro h1
        apply hne
        rw [Nat.mem_divisorsAntidiagonal] at hx
        ext
        · exact h1
        · simpa [h1] using hx.1
      simp [hU, this]
  have hUs : Summable (fun b : ℕ × ℕ × ℕ => U b.1 b.2.1 b.2.2) :=
    gfEu_summable_of_tri U (fun k l m => by
      simp only [hU]; split_ifs
      · exact gfEu_V_nonneg f σ l m
      · rfl) hUz (htri ▸ hsum)
  have hinj : Function.Injective (fun p : ℕ × ℕ => ((1 : ℕ), p.1, p.2)) := by
    intro p p' h
    simp only [Prod.mk.injEq, true_and] at h
    exact Prod.ext h.1 h.2
  refine (hUs.comp_injective hinj).congr fun p => ?_
  simp [hU]

private lemma gfEu_norm_term_le (f : ℕ → ℂ) (q : ℕ) {s w : ℂ} (hw : (s - 1 - w).re < 0)
    (k l m : ℕ) :
    ‖gfEu_term f q s w k l m‖ ≤ gfEu_B (s - 1 - w).re k * gfEu_V f s.re l m := by
  rw [gfEu_term_eq]
  split_ifs with h
  · obtain ⟨⟨hk, hl, -, -, -⟩, hm, -⟩ := h
    have hk0 : k ≠ 0 := by omega
    have hl0 : l ≠ 0 := by omega
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    rw [gfEu_B, ite_eq_right hk0, gfEu_V, ite_eq_left ⟨hl0, hm⟩]
    simp only [norm_mul, norm_div, Complex.norm_natCast, norm_intCast,
      norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hk0),
      norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hl0),
      norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm), Nat.cast_mul]
    rw [Real.mul_rpow (Nat.cast_nonneg l) (Nat.cast_nonneg m)]
    have hmu : |((ArithmeticFunction.moebius l : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hexp : (l : ℝ) ^ (-1 - w).re ≤ (l : ℝ) ^ (-s).re := by
      apply Real.rpow_le_rpow_of_exponent_le hl1
      simp only [sub_re, neg_re, one_re] at hw ⊢
      linarith
    calc |((ArithmeticFunction.moebius l : ℤ) : ℝ)| * (k : ℝ) ^ (s - 1 - w).re /
          ((Nat.totient k : ℕ) : ℝ) * (l : ℝ) ^ (-1 - w).re * (‖f (l * m)‖ * (m : ℝ) ^ (-s).re)
        ≤ 1 * (k : ℝ) ^ (s - 1 - w).re / ((Nat.totient k : ℕ) : ℝ) * (l : ℝ) ^ (-s).re *
          (‖f (l * m)‖ * (m : ℝ) ^ (-s).re) := by gcongr
      _ = (k : ℝ) ^ (s - 1 - w).re / ((Nat.totient k : ℕ) : ℝ) *
          (‖f (l * m)‖ * ((l : ℝ) ^ (-s.re) * (m : ℝ) ^ (-s.re))) := by
          rw [neg_re]; ring
  · rw [norm_zero]
    exact mul_nonneg (gfEu_B_nonneg _ _) (gfEu_V_nonneg _ _ _ _)

/-! ## Absolute convergence and the rearrangement -/

private lemma gfEu_summable_norm_term (f : ℕ → ℂ) (q : ℕ) {s w : ℂ} (hw : (s - 1 - w).re < 0)
    (hsum : Summable (fun n : ℕ => (n.divisors.card : ℝ) * ‖f n‖ * (n : ℝ) ^ (-s.re))) :
    Summable (fun b : ℕ × ℕ × ℕ => ‖gfEu_term f q s w b.1 b.2.1 b.2.2‖) :=
  ((gfEu_summable_B hw).mul_of_nonneg (gfEu_summable_V hsum) (gfEu_B_nonneg _)
    (fun _ => gfEu_V_nonneg _ _ _ _)).of_nonneg_of_le (fun _ => norm_nonneg _)
    fun b => gfEu_norm_term_le f q hw b.1 b.2.1 b.2.2

private lemma gfEu_tsum_term (f : ℕ → ℂ) (q : ℕ) {s w : ℂ} (hw : (s - 1 - w).re < 0)
    (hsum : Summable (fun n : ℕ => (n.divisors.card : ℝ) * ‖f n‖ * (n : ℝ) ^ (-s.re))) :
    ∑' b : ℕ × ℕ × ℕ, gfEu_term f q s w b.1 b.2.1 b.2.2 = GfEu f q s w := by
  have hS := (gfEu_summable_norm_term f q hw hsum).of_norm
  rw [hS.tsum_prod' (fun k => hS.prod_factor k)]
  unfold GfEu
  refine tsum_congr fun k => ?_
  have hk := hS.prod_factor k
  rw [hk.tsum_prod' (fun l => hk.prod_factor l)]
  refine tsum_congr fun l => ?_
  simp only [gfEu_term]
  split_ifs
  · rw [Dser, ← tsum_mul_left]
  · simp

/-- The Dirichlet coefficients F(n) = Σ_{klm=n} (summand of 𝒢_f). -/
noncomputable def gfEu_F (f : ℕ → ℂ) (q : ℕ) (s w : ℂ) : ℕ → ℂ := gfEu_tri (gfEu_term f q s w)

private lemma gfEu_F_hasSum (f : ℕ → ℂ) (q : ℕ) {s w : ℂ} (hw : (s - 1 - w).re < 0)
    (hsum : Summable (fun n : ℕ => (n.divisors.card : ℝ) * ‖f n‖ * (n : ℝ) ^ (-s.re))) :
    HasSum (gfEu_F f q s w) (GfEu f q s w) := by
  rw [← gfEu_tsum_term f q hw hsum]
  exact gfEu_hasSum_tri _ (gfEu_term_zero f q s w)
    (gfEu_summable_norm_term f q hw hsum).of_norm.hasSum

private lemma gfEu_F_summable_norm (f : ℕ → ℂ) (q : ℕ) {s w : ℂ} (hw : (s - 1 - w).re < 0)
    (hsum : Summable (fun n : ℕ => (n.divisors.card : ℝ) * ‖f n‖ * (n : ℝ) ^ (-s.re))) :
    Summable (fun n => ‖gfEu_F f q s w n‖) := by
  have h := (gfEu_hasSum_tri (fun k l m => ‖gfEu_term f q s w k l m‖)
    (fun k l m h => by rw [gfEu_term_zero f q s w k l m h, norm_zero])
    (gfEu_summable_norm_term f q hw hsum).hasSum).summable
  refine h.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  unfold gfEu_F gfEu_tri
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => norm_sum_le _ _)

private lemma gfEu_F_zero (f : ℕ → ℂ) (q : ℕ) (s w : ℂ) : gfEu_F f q s w 0 = 0 := by
  simp [gfEu_F, gfEu_tri]

private lemma gfEu_F_one {f : ℕ → ℂ} (hf1 : f 1 = 1) (q : ℕ) (s w : ℂ) :
    gfEu_F f q s w 1 = 1 := by
  simp [gfEu_F, gfEu_tri, gfEu_term, hf1]

private lemma gfEu_F_mul {f : ℕ → ℂ} (hmul : ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n)
    (q : ℕ) (s w : ℂ) {a b : ℕ} (hab : Nat.Coprime a b) :
    gfEu_F f q s w (a * b) = gfEu_F f q s w a * gfEu_F f q s w b :=
  gfEu_tri_mul _ (gfEu_term_mul hmul q s w) hab

/-! ## The local factors -/

private lemma gfEu_sum_ad_prime_pow {M : Type*} [AddCommMonoid M] {p : ℕ} (hp : p.Prime) (e : ℕ)
    (h : ℕ → ℕ → M) :
    ∑ y ∈ (p ^ e).divisorsAntidiagonal, h y.1 y.2 =
      ∑ i ∈ Finset.range (e + 1), h (p ^ i) (p ^ (e - i)) := by
  rw [Nat.sum_divisorsAntidiagonal h, Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hp.pos]

private lemma gfEu_sum_range_two {M : Type*} [AddCommMonoid M] (G : ℕ → M)
    (hG : ∀ i, G (i + 2) = 0) (n : ℕ) : ∑ i ∈ Finset.range (n + 1 + 1), G i = G 0 + G 1 := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => hG i,
    zero_add, add_comm]

private lemma gfEu_sum_range_one {M : Type*} [AddCommMonoid M] (G : ℕ → M)
    (hG : ∀ i, G (i + 1) = 0) (n : ℕ) : ∑ i ∈ Finset.range (n + 1), G i = G 0 := by
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => hG i, zero_add]

private lemma gfEu_term_of_not (f : ℕ → ℂ) (q : ℕ) (s w : ℂ) {k l m : ℕ}
    (h : ¬ ((1 ≤ k ∧ 1 ≤ l ∧ Squarefree k ∧ Squarefree l ∧ Nat.Coprime k l) ∧
      (m ≠ 0 ∧ Nat.Coprime m (k * q)))) : gfEu_term f q s w k l m = 0 := by
  rw [gfEu_term_eq, ite_eq_right h]

private lemma gfEu_not_sqf_pow {p : ℕ} (hp : p.Prime) (i : ℕ) : ¬ Squarefree (p ^ (i + 2)) := by
  rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
  omega

private lemma gfEu_F_prime_pow_succ (f : ℕ → ℂ) (q : ℕ) (s w : ℂ) {p : ℕ} (hp : p.Prime)
    (e : ℕ) : gfEu_F f q s w (p ^ (e + 1)) = gfEu_term f q s w 1 1 (p ^ (e + 1)) +
      gfEu_term f q s w 1 p (p ^ e) + gfEu_term f q s w p 1 (p ^ e) := by
  unfold gfEu_F gfEu_tri
  rw [gfEu_sum_ad_prime_pow hp (e + 1)
    (fun a b => ∑ y ∈ b.divisorsAntidiagonal, gfEu_term f q s w a y.1 y.2)]
  simp only [gfEu_sum_ad_prime_pow hp _ (gfEu_term f q s w _)]
  rw [gfEu_sum_range_two _ (fun i => Finset.sum_eq_zero fun j _ =>
    gfEu_term_of_not f q s w fun h => gfEu_not_sqf_pow hp i h.1.2.2.1)]
  simp only [Nat.sub_zero, Nat.add_sub_cancel, pow_zero, pow_one]
  rw [gfEu_sum_range_two (fun j => gfEu_term f q s w 1 (p ^ j) (p ^ (e + 1 - j)))
    (fun j => gfEu_term_of_not f q s w fun h => gfEu_not_sqf_pow hp j h.1.2.2.2.1)]
  rw [gfEu_sum_range_one (fun j => gfEu_term f q s w p (p ^ j) (p ^ (e - j)))
    (fun j => gfEu_term_of_not f q s w fun h => by
    have := h.1.2.2.2.2
    rw [pow_succ', Nat.coprime_mul_iff_right, Nat.coprime_self] at this
    exact hp.ne_one this.1)]
  simp only [Nat.sub_zero, Nat.add_sub_cancel, pow_zero, pow_one]

private lemma gfEu_cpow_pow {p : ℕ} (s : ℂ) (e : ℕ) :
    ((p ^ e : ℕ) : ℂ) ^ (-s) = ((p : ℂ) ^ (-s)) ^ e := by
  rw [Nat.cast_pow, ← natCast_cpow_natCast_mul, cpow_nat_mul]

private lemma gfEu_term_one_one {f : ℕ → ℂ} (q : ℕ) (s w : ℂ) {m : ℕ} (hm : m ≠ 0)
    (hmq : Nat.Coprime m q) : gfEu_term f q s w 1 1 m = f m * (m : ℂ) ^ (-s) := by
  rw [gfEu_term_eq, ite_eq_left ⟨⟨le_rfl, le_rfl, squarefree_one, squarefree_one,
    Nat.coprime_one_left 1⟩, hm, by rwa [one_mul]⟩]
  simp

private lemma gfEu_term_one_p {f : ℕ → ℂ} (q : ℕ) (s w : ℂ) {p m : ℕ} (hp : p.Prime)
    (hm : m ≠ 0) (hmq : Nat.Coprime m q) :
    gfEu_term f q s w 1 p m = -(p : ℂ) ^ (-1 - w) * (f (p * m) * (m : ℂ) ^ (-s)) := by
  rw [gfEu_term_eq, ite_eq_left ⟨⟨le_rfl, hp.one_le, squarefree_one, hp.prime.squarefree,
    Nat.coprime_one_left p⟩, hm, by rwa [one_mul]⟩]
  simp [ArithmeticFunction.moebius_apply_prime hp]

private lemma gfEu_term_p_one_one {f : ℕ → ℂ} (hf1 : f 1 = 1) (q : ℕ) (s w : ℂ) {p : ℕ}
    (hp : p.Prime) :
    gfEu_term f q s w p 1 1 = (p : ℂ) ^ (s - 1 - w) / ((p : ℂ) - 1) := by
  rw [gfEu_term_eq, ite_eq_left ⟨⟨hp.one_le, le_rfl, hp.prime.squarefree, squarefree_one,
    Nat.coprime_one_right p⟩, one_ne_zero, Nat.coprime_one_left _⟩]
  simp [hf1, Nat.totient_prime hp, Nat.cast_sub hp.one_le]

private lemma gfEu_local {f : ℕ → ℂ} (hf1 : f 1 = 1) {q : ℕ} (hq : q.Prime) {s w : ℂ}
    (hw : (s - 1 - w).re < 0)
    (hsum : Summable (fun n : ℕ => (n.divisors.card : ℝ) * ‖f n‖ * (n : ℝ) ^ (-s.re)))
    {p : ℕ} (hp : p.Prime) :
    ∑' e : ℕ, gfEu_F f q s w (p ^ e) = EfacEu f q p s w := by
  set T := gfEu_term f q s w with hT
  have hS := (gfEu_summable_norm_term f q hw hsum).of_norm
  have hinj := Nat.pow_right_injective hp.two_le
  have hsl : ∀ k l : ℕ, Summable (fun e : ℕ => T k l (p ^ e)) := fun k l =>
    hS.comp_injective (i := fun e : ℕ => (k, l, p ^ e)) fun a b h => hinj (by
      simp only [Prod.mk.injEq] at h; exact h.2.2)
  have hFs : Summable (fun e : ℕ => gfEu_F f q s w (p ^ e)) := by
    have h1 : Summable (fun e : ℕ => ‖gfEu_F f q s w (p ^ e)‖) :=
      (gfEu_F_summable_norm f q hw hsum).comp_injective hinj
    exact h1.of_norm
  have h11 : Summable (fun e : ℕ => T 1 1 (p ^ (e + 1))) :=
    (summable_nat_add_iff (f := fun e : ℕ => T 1 1 (p ^ e)) 1).2 (hsl 1 1)
  have hp0 : ∀ e, p ^ e ≠ 0 := fun e => pow_ne_zero e hp.ne_zero
  have hpl : ∑' e : ℕ, T p 1 (p ^ e) = T p 1 1 := by
    rw [tsum_eq_single 0, pow_zero]
    intro e he
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
    refine gfEu_term_of_not f q s w fun h => ?_
    have := h.2.2
    rw [Nat.coprime_mul_iff_right, Nat.coprime_pow_left_iff (Nat.succ_pos e),
      Nat.coprime_self] at this
    exact hp.ne_one this.1
  have hT111 : T 1 1 1 = 1 := by
    rw [hT, gfEu_term_one_one q s w one_ne_zero (Nat.coprime_one_left q), hf1]; simp
  have key : ∑' e : ℕ, gfEu_F f q s w (p ^ e) =
      ∑' e : ℕ, T 1 1 (p ^ e) + ∑' e : ℕ, T 1 p (p ^ e) + T p 1 1 := by
    rw [hFs.tsum_eq_zero_add, (hsl 1 1).tsum_eq_zero_add]
    simp only [gfEu_F_prime_pow_succ f q s w hp, pow_zero, gfEu_F_one hf1]
    rw [(h11.add (hsl 1 p)).tsum_add (hsl p 1), h11.tsum_add (hsl 1 p), hpl, hT111]
    ring
  rw [key, EfacEu]
  split_ifs with hpq
  · subst hpq
    have hA : ∑' e : ℕ, T 1 1 (p ^ e) = 1 := by
      rw [tsum_eq_single 0, pow_zero, hT111]
      intro e he
      obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
      refine gfEu_term_of_not f p s w fun h => ?_
      have := h.2.2
      rw [one_mul, Nat.coprime_pow_left_iff (Nat.succ_pos e), Nat.coprime_self] at this
      exact hp.ne_one this
    have hB : ∑' e : ℕ, T 1 p (p ^ e) = -(p : ℂ) ^ (-1 - w) * f p := by
      rw [tsum_eq_single 0, pow_zero, hT, gfEu_term_one_p p s w hp one_ne_zero
        (Nat.coprime_one_left p)]
      · simp
      intro e he
      obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
      refine gfEu_term_of_not f p s w fun h => ?_
      have := h.2.2
      rw [one_mul, Nat.coprime_pow_left_iff (Nat.succ_pos e), Nat.coprime_self] at this
      exact hp.ne_one this
    rw [hA, hB, hT, gfEu_term_p_one_one hf1 p s w hp, EqEu]
    ring
  · have hcop : ∀ e, Nat.Coprime (p ^ e) q := fun e =>
      Nat.Coprime.pow_left e ((Nat.coprime_primes hp hq).2 hpq)
    set u : ℂ := (p : ℂ) ^ (-s) with hu
    have hA : ∀ e, T 1 1 (p ^ e) = f (p ^ e) * u ^ e := fun e => by
      rw [hT, gfEu_term_one_one q s w (hp0 e) (hcop e), gfEu_cpow_pow]
    have hB : ∀ e, T 1 p (p ^ e) = -(p : ℂ) ^ (-1 - w) * (f (p ^ (e + 1)) * u ^ e) := fun e => by
      rw [hT, gfEu_term_one_p q s w hp (hp0 e) (hcop e), gfEu_cpow_pow, pow_succ']
    simp only [hA, hB]
    set S : ℂ := ∑' e : ℕ, f (p ^ (e + 1)) * u ^ e with hSdef
    have hAs : Summable (fun e : ℕ => f (p ^ e) * u ^ e) := (hsl 1 1).congr hA
    have hfp : ∑' e : ℕ, f (p ^ e) * u ^ e = 1 + u * S := by
      rw [hAs.tsum_eq_zero_add, hSdef, ← tsum_mul_left]
      simp only [pow_zero, hf1, mul_one, pow_succ]
      congr 1
      exact tsum_congr fun e => by ring
    rw [tsum_mul_left, hfp, hT, gfEu_term_p_one_one hf1 q s w hp, EpEu]
    have hpc : u * (p : ℂ) ^ (s - 1 - w) = (p : ℂ) ^ (-1 - w) := by
      rw [hu, ← cpow_add _ _ (Nat.cast_ne_zero.2 hp.ne_zero)]
      ring_nf
    have hp1 : (p : ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast hp.ne_one
    rw [← hpc]
    field_simp
    ring

/-! ## The Euler product -/

/-- **prop:euler, first claim** (lines 1192-1196, proof lines 1211-1220): for multiplicative f
    with Σ τ(n)|f(n)| n^{−σ} < ∞ and Re(s − 1 − w) < 0, 𝒢_f(s,w) = ∏_p E_p, the Euler factor
    at p being E_q for p = q and E_p with f_p(s) = Σ_a f(p^a) p^{−as} for p ≠ q. -/
theorem GfEu_hasProd {f : ℕ → ℂ} (hf1 : f 1 = 1)
    (hmul : ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n)
    {q : ℕ} (hq : q.Prime) {s w : ℂ} (hw : (s - 1 - w).re < 0)
    (hsum : Summable (fun n : ℕ => (n.divisors.card : ℝ) * ‖f n‖ * (n : ℝ) ^ (-s.re))) :
    HasProd (fun p : Nat.Primes => EfacEu f q p s w) (GfEu f q s w) := by
  have hE := EulerProduct.eulerProduct_hasProd (f := gfEu_F f q s w) (gfEu_F_one hf1 q s w)
    (fun hab => gfEu_F_mul hmul q s w hab) (gfEu_F_summable_norm f q hw hsum)
    (gfEu_F_zero f q s w)
  rw [(gfEu_F_hasSum f q hw hsum).tsum_eq] at hE
  convert hE using 1
  funext p
  exact (gfEu_local hf1 hq hw hsum p.2).symm

end ZetaGap.Paper1
