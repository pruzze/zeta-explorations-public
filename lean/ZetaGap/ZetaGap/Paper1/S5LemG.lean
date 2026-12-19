/-
  ZetaGap/Paper1/S5LemG.lean -- Lemma lem:G (lines 1536-1543 of
  `after-grh/paper1-arxiv/cgg-family-arxiv.tex`; milestone M5b): sums of divisor
  functions over the pairs (a, b) with a ≡ b (mod q), a ≠ b, or a ≡ −b (mod q).

    Let Z, W ≥ 1, B ≥ 2, j ≥ 1 and 0 ≤ c ≤ log 2W. The sum of τ_j(a)τ_j(b)(ab)^{−1/2}
    over the pairs a, b ≥ 1 with ab ≤ Z and either a ≡ b (mod q), a ≠ b, or
    a ≡ −b (mod q), is ≪_{j,ε} Z^{1/2+ε}q^{−1}; and the sum of
    τ(a)τ(b)(ab)^{−1/2+c/log 2W}(1+ab/W)^{−B} over the same pairs with no condition
    on ab is ≪_{c,ε} W^{1/2+ε}q^{−1}.

  Proof (a variant of the paper's, lines 1545-1555): both sums are reduced, by
  Rankin's trick, to the single bound
      Σ_{(a,b) of the two classes} (ab)^{−1−δ} ≤ K(δ)/q     (δ > 0),
  proved by the paper's reindexing (a = b + rq, resp. a + b = rq, r ≥ 1). For the
  first sum, 1_{ab ≤ Z} ≤ (Z/ab)^{1/2+ε}; for the second,
  (ab)^{c/log 2W}(1+ab/W)^{−B} ≤ e^c(1+ab/W)^{−1} ≤ e^c(W/ab)^{1/2+ε}. This replaces
  the paper's harmonic sums (first sum) and dyadic decomposition (second sum); the
  statements are the paper's. τ_j(a)τ_j(b) ≪ (ab)^{δ} is `exists_tauJ_le`
  (S5Divisor.lean).

  q ≥ 1 is arbitrary (the paper's q is the standing prime; the lemma does not use
  primality). "a ≡ −b (mod q)" is written q ∣ a + b, as in `orth_nat`.
-/
import ZetaGap.Paper1.S5Divisor

open Finset

namespace ZetaGap.Paper1

/-- The pairs of Lemma lem:G: a ≡ b (mod q) with a ≠ b, or a ≡ −b (mod q). -/
def GCond (q a b : ℕ) : Prop := (a ≡ b [MOD q] ∧ a ≠ b) ∨ q ∣ a + b

instance (q a b : ℕ) : Decidable (GCond q a b) := by unfold GCond; infer_instance

theorem GCond_comm {q a b : ℕ} : GCond q a b ↔ GCond q b a := by
  unfold GCond
  rw [add_comm]
  constructor <;> rintro (⟨h1, h2⟩ | h) <;>
    first | exact Or.inl ⟨h1.symm, Ne.symm h2⟩ | exact Or.inr h

/-! ## The core bound Σ (ab)^{−1−δ} ≤ K(δ)/q over the two classes -/

/-- (ab)^{−(1+δ)} on a pair. -/
noncomputable def pairW (δ : ℝ) (x : ℕ × ℕ) : ℝ := ((x.1 : ℝ) * x.2) ^ (-(1 + δ))

theorem pairW_nonneg (δ : ℝ) (x : ℕ × ℕ) : 0 ≤ pairW δ x := by
  unfold pairW; positivity

theorem pairW_swap (δ : ℝ) (x : ℕ × ℕ) : pairW δ x.swap = pairW δ x := by
  unfold pairW; rw [Prod.fst_swap, Prod.snd_swap, mul_comm]

/-- Σ_{n ≥ 1} n^{−(1+δ)} (the n = 0 term is 0^{−(1+δ)} = 0). -/
noncomputable def zsum (δ : ℝ) : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-(1 + δ))

theorem summable_rpow_neg {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + δ))) :=
  Real.summable_nat_rpow.2 (by linarith)

/-- The product majorant h(b,r) = b^{−(1+δ)} r^{−(1+δ)} on ℕ × ℕ. -/
noncomputable def prodW (δ : ℝ) (x : ℕ × ℕ) : ℝ :=
  (x.1 : ℝ) ^ (-(1 + δ)) * (x.2 : ℝ) ^ (-(1 + δ))

theorem prodW_nonneg (δ : ℝ) (x : ℕ × ℕ) : 0 ≤ prodW δ x := by
  unfold prodW; positivity

theorem summable_prodW {δ : ℝ} (hδ : 0 < δ) : Summable (prodW δ) :=
  (summable_rpow_neg hδ).mul_of_nonneg (summable_rpow_neg hδ)
    (fun _ => by positivity) (fun _ => by positivity)

theorem tsum_prodW {δ : ℝ} (hδ : 0 < δ) : ∑' x, prodW δ x = zsum δ ^ 2 := by
  unfold prodW zsum
  rw [← (summable_rpow_neg hδ).tsum_mul_tsum (summable_rpow_neg hδ) (summable_prodW hδ), sq]

/-- Reindexing: if f ≤ M · h∘φ on s with φ injective on s and h ≥ 0 summable, then
    Σ_s f ≤ M Σ' h. -/
theorem sum_le_of_injOn {s : Finset (ℕ × ℕ)} {f h : ℕ × ℕ → ℝ} (φ : ℕ × ℕ → ℕ × ℕ)
    (hφ : Set.InjOn φ s) {M : ℝ} (hM : 0 ≤ M) (hh : ∀ y, 0 ≤ h y) (hs : Summable h)
    (hf : ∀ x ∈ s, f x ≤ M * h (φ x)) : ∑ x ∈ s, f x ≤ M * ∑' y, h y := by
  calc ∑ x ∈ s, f x ≤ ∑ x ∈ s, M * h (φ x) := sum_le_sum hf
    _ = M * ∑ y ∈ s.image φ, h y := by
        rw [← mul_sum, sum_image (fun x hx y hy hxy => hφ hx hy hxy)]
    _ ≤ M * ∑' y, h y :=
        mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun y _ => hh y)) hM

/-- y^{−(1+δ)} ≤ x^{−(1+δ)} for 0 < x ≤ y. -/
theorem rpow_neg_le_of_le {x y δ : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hδ : 0 ≤ δ) :
    y ^ (-(1 + δ)) ≤ x ^ (-(1 + δ)) :=
  Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)

/-- q^{−(1+δ)} ≤ q^{−1} for q ≥ 1. -/
theorem rpow_neg_le_inv {q δ : ℝ} (hq : 1 ≤ q) (hδ : 0 ≤ δ) : q ^ (-(1 + δ)) ≤ q⁻¹ := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)

/-- Class (i): b < a, a ≡ b (mod q). With a = b + rq, r ≥ 1:
    Σ (ab)^{−(1+δ)} ≤ q^{−1} ζ(1+δ)². -/
theorem sum_classA {δ : ℝ} (hδ : 0 < δ) {q : ℕ} (hq : 1 ≤ q) (s : Finset (ℕ × ℕ))
    (hs : ∀ x ∈ s, 1 ≤ x.2 ∧ x.2 < x.1 ∧ x.1 ≡ x.2 [MOD q]) :
    ∑ x ∈ s, pairW δ x ≤ (q : ℝ)⁻¹ * zsum δ ^ 2 := by
  rw [← tsum_prodW hδ]
  have hdvd : ∀ x ∈ s, q ∣ x.1 - x.2 := fun x hx =>
    (Nat.modEq_iff_dvd' (hs x hx).2.1.le).1 (hs x hx).2.2.symm
  refine sum_le_of_injOn (fun x => (x.2, (x.1 - x.2) / q)) ?_ (by positivity)
    (prodW_nonneg δ) (summable_prodW hδ) ?_
  · intro x hx y hy hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h2, h1⟩ := hxy
    have ex := Nat.div_mul_cancel (hdvd x hx)
    have ey := Nat.div_mul_cancel (hdvd y hy)
    have hx' := hs x hx
    have hy' := hs y hy
    rw [h1] at ex
    ext <;> omega
  · intro x hx
    obtain ⟨hb, hba, -⟩ := hs x hx
    set r := (x.1 - x.2) / q with hr
    have hrq : r * q = x.1 - x.2 := Nat.div_mul_cancel (hdvd x hx)
    have hr1 : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · rw [h, zero_mul] at hrq; omega
      · exact h
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have hb' : (1 : ℝ) ≤ x.2 := by exact_mod_cast hb
    have hxa : (r : ℝ) * q ≤ x.1 := by
      have : r * q ≤ x.1 := by omega
      exact_mod_cast this
    unfold pairW prodW
    simp only
    rw [Real.mul_rpow (by positivity) (by positivity)]
    calc (x.1 : ℝ) ^ (-(1 + δ)) * (x.2 : ℝ) ^ (-(1 + δ))
        ≤ ((r : ℝ) * q) ^ (-(1 + δ)) * (x.2 : ℝ) ^ (-(1 + δ)) :=
          mul_le_mul_of_nonneg_right (rpow_neg_le_of_le (by positivity) hxa hδ.le)
            (by positivity)
      _ = (q : ℝ) ^ (-(1 + δ)) * ((x.2 : ℝ) ^ (-(1 + δ)) * (r : ℝ) ^ (-(1 + δ))) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]; ring
      _ ≤ (q : ℝ)⁻¹ * ((x.2 : ℝ) ^ (-(1 + δ)) * (r : ℝ) ^ (-(1 + δ))) :=
          mul_le_mul_of_nonneg_right (rpow_neg_le_inv hq' hδ.le) (by positivity)

/-- Class (ii): b ≤ a, a ≡ −b (mod q). With a + b = rq, r ≥ 1, a ≥ rq/2:
    Σ (ab)^{−(1+δ)} ≤ 2^{1+δ} q^{−1} ζ(1+δ)². -/
theorem sum_classB {δ : ℝ} (hδ : 0 < δ) {q : ℕ} (hq : 1 ≤ q) (s : Finset (ℕ × ℕ))
    (hs : ∀ x ∈ s, 1 ≤ x.2 ∧ x.2 ≤ x.1 ∧ q ∣ x.1 + x.2) :
    ∑ x ∈ s, pairW δ x ≤ (2 : ℝ) ^ (1 + δ) * (q : ℝ)⁻¹ * zsum δ ^ 2 := by
  rw [← tsum_prodW hδ]
  refine sum_le_of_injOn (fun x => (x.2, (x.1 + x.2) / q)) ?_ (by positivity)
    (prodW_nonneg δ) (summable_prodW hδ) ?_
  · intro x hx y hy hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h2, h1⟩ := hxy
    have ex := Nat.div_mul_cancel (hs x hx).2.2
    have ey := Nat.div_mul_cancel (hs y hy).2.2
    rw [h1] at ex
    ext <;> omega
  · intro x hx
    obtain ⟨hb, hba, hd⟩ := hs x hx
    set r := (x.1 + x.2) / q with hr
    have hrq : r * q = x.1 + x.2 := Nat.div_mul_cancel hd
    have hr1 : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · rw [h, zero_mul] at hrq; omega
      · exact h
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have hb' : (1 : ℝ) ≤ x.2 := by exact_mod_cast hb
    have hxa : (r : ℝ) * q / 2 ≤ x.1 := by
      have : r * q ≤ 2 * x.1 := by omega
      have : (r : ℝ) * q ≤ 2 * x.1 := by exact_mod_cast this
      linarith
    unfold pairW prodW
    simp only
    rw [Real.mul_rpow (by positivity) (by positivity)]
    calc (x.1 : ℝ) ^ (-(1 + δ)) * (x.2 : ℝ) ^ (-(1 + δ))
        ≤ ((r : ℝ) * q / 2) ^ (-(1 + δ)) * (x.2 : ℝ) ^ (-(1 + δ)) :=
          mul_le_mul_of_nonneg_right (rpow_neg_le_of_le (by positivity) hxa hδ.le)
            (by positivity)
      _ = (2 : ℝ) ^ (1 + δ) * (q : ℝ) ^ (-(1 + δ)) *
            ((x.2 : ℝ) ^ (-(1 + δ)) * (r : ℝ) ^ (-(1 + δ))) := by
          rw [Real.div_rpow (by positivity) (by norm_num),
            Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
          field_simp
      _ ≤ (2 : ℝ) ^ (1 + δ) * (q : ℝ)⁻¹ *
            ((x.2 : ℝ) ^ (-(1 + δ)) * (r : ℝ) ^ (-(1 + δ))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left (rpow_neg_le_inv hq' hδ.le) (by positivity)

/-- The constant K(δ) = 2(1 + 2^{1+δ}) ζ(1+δ)². -/
noncomputable def KG (δ : ℝ) : ℝ := 2 * (1 + (2 : ℝ) ^ (1 + δ)) * zsum δ ^ 2

theorem KG_nonneg (δ : ℝ) : 0 ≤ KG δ := by unfold KG; positivity

/-- The pairs with b ≤ a. -/
theorem sum_half {δ : ℝ} (hδ : 0 < δ) {q : ℕ} (hq : 1 ≤ q) (s : Finset (ℕ × ℕ))
    (hs : ∀ x ∈ s, 1 ≤ x.2 ∧ x.2 ≤ x.1 ∧ GCond q x.1 x.2) :
    ∑ x ∈ s, pairW δ x ≤ (1 + (2 : ℝ) ^ (1 + δ)) * zsum δ ^ 2 / q := by
  rw [← sum_filter_add_sum_filter_not s (fun x => x.1 ≡ x.2 [MOD q] ∧ x.1 ≠ x.2)]
  have hA := sum_classA hδ hq (s.filter (fun x => x.1 ≡ x.2 [MOD q] ∧ x.1 ≠ x.2)) (by
    intro x hx
    rw [mem_filter] at hx
    obtain ⟨h1, h2, -⟩ := hs x hx.1
    exact ⟨h1, lt_of_le_of_ne h2 (Ne.symm hx.2.2), hx.2.1⟩)
  have hB := sum_classB hδ hq (s.filter (fun x => ¬ (x.1 ≡ x.2 [MOD q] ∧ x.1 ≠ x.2))) (by
    intro x hx
    rw [mem_filter] at hx
    obtain ⟨h1, h2, h3⟩ := hs x hx.1
    refine ⟨h1, h2, ?_⟩
    rcases h3 with h | h
    · exact absurd h hx.2
    · exact h)
  have : (1 + (2 : ℝ) ^ (1 + δ)) * zsum δ ^ 2 / q
      = (q : ℝ)⁻¹ * zsum δ ^ 2 + (2 : ℝ) ^ (1 + δ) * (q : ℝ)⁻¹ * zsum δ ^ 2 := by ring
  rw [this]
  exact add_le_add hA hB

/-- **The core bound**: for δ > 0, q ≥ 1 and every finite set s of pairs a, b ≥ 1 with
    a ≡ b (mod q), a ≠ b, or a ≡ −b (mod q), Σ_{(a,b)∈s} (ab)^{−(1+δ)} ≤ K(δ)/q. -/
theorem sum_pairW_le {δ : ℝ} (hδ : 0 < δ) {q : ℕ} (hq : 1 ≤ q) (s : Finset (ℕ × ℕ))
    (hs : ∀ x ∈ s, 1 ≤ x.1 ∧ 1 ≤ x.2 ∧ GCond q x.1 x.2) :
    ∑ x ∈ s, pairW δ x ≤ KG δ / q := by
  rw [← sum_filter_add_sum_filter_not s (fun x => x.2 ≤ x.1)]
  have h1 := sum_half hδ hq (s.filter (fun x => x.2 ≤ x.1)) (by
    intro x hx
    rw [mem_filter] at hx
    obtain ⟨-, h2, h3⟩ := hs x hx.1
    exact ⟨h2, hx.2, h3⟩)
  set t := s.filter (fun x => ¬ x.2 ≤ x.1)
  have hsw : ∑ x ∈ t, pairW δ x = ∑ x ∈ t.image Prod.swap, pairW δ x := by
    rw [sum_image (fun x _ y _ h => Prod.swap_injective h)]
    exact sum_congr rfl (fun x _ => (pairW_swap δ x).symm)
  have h2 := sum_half hδ hq (t.image Prod.swap) (by
    intro x hx
    rw [mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [mem_filter] at hy
    obtain ⟨h1, -, h3⟩ := hs y hy.1
    exact ⟨h1, (not_le.1 hy.2).le, GCond_comm.1 h3⟩)
  rw [hsw]
  have : KG δ / q = (1 + (2 : ℝ) ^ (1 + δ)) * zsum δ ^ 2 / q +
      (1 + (2 : ℝ) ^ (1 + δ)) * zsum δ ^ 2 / q := by unfold KG; ring
  rw [this]
  exact add_le_add h1 h2

/-! ## The two clauses of Lemma lem:G -/

/-- x^e ≤ max(1, x) ≤ 1 + x for x > 0 and 0 ≤ e ≤ 1. -/
theorem rpow_le_one_add {x e : ℝ} (hx : 0 < x) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    x ^ e ≤ 1 + x := by
  rcases le_or_gt x 1 with h | h
  · have := Real.rpow_le_one hx.le h he0
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h.le he1
    rw [Real.rpow_one] at this
    linarith

/-- The weight of the second clause, by Rankin's trick: for n ≥ 1, W ≥ 1, B ≥ 2,
    0 ≤ c ≤ log 2W and 0 ≤ σ ≤ 1,
    n^{−1/2+c/log 2W}(1+n/W)^{−B} ≤ e^c W^σ n^{−1/2−σ}. -/
theorem weight_le_rankin {n W B c σ : ℝ} (hn : 1 ≤ n) (hW : 1 ≤ W) (hB : 2 ≤ B)
    (hc : 0 ≤ c) (hcW : c ≤ Real.log (2 * W)) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    n ^ (-(1 / 2 : ℝ) + c / Real.log (2 * W)) * (1 + n / W) ^ (-B)
      ≤ Real.exp c * W ^ σ * n ^ (-(1 / 2 : ℝ) - σ) := by
  have hn0 : 0 < n := by linarith
  have hW0 : 0 < W := by linarith
  have hL : 0 < Real.log (2 * W) := Real.log_pos (by linarith)
  set e := c / Real.log (2 * W) with he
  have he0 : 0 ≤ e := div_nonneg hc hL.le
  have he1 : e ≤ 1 := (div_le_one hL).2 hcW
  set y := 1 + n / W with hy
  have hy1 : 1 ≤ y := by have : 0 ≤ n / W := by positivity
                         linarith
  have hy0 : 0 < y := by linarith
  -- n^e ≤ e^c y
  have h1 : n ^ e ≤ Real.exp c * y := by
    have hsplit : n = (2 * W) * (n / (2 * W)) := by field_simp
    rw [hsplit, Real.mul_rpow (by positivity) (by positivity)]
    have h2W : (2 * W) ^ e = Real.exp c := by
      rw [Real.rpow_def_of_pos (by positivity), he, mul_div_cancel₀ _ hL.ne']
    rw [h2W]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos c).le
    calc (n / (2 * W)) ^ e ≤ 1 + n / (2 * W) := rpow_le_one_add (by positivity) he0 he1
      _ ≤ y := by
          rw [hy]
          have : n / (2 * W) ≤ n / W := div_le_div_of_nonneg_left hn0.le hW0 (by linarith)
          linarith
  -- y^{−B} ≤ y^{−2}
  have h2 : y ^ (-B) ≤ y ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
  -- y^{−1} ≤ W^σ n^{−σ}
  have h3 : y⁻¹ ≤ W ^ σ * n ^ (-σ) := by
    have hle : (n / W) ^ σ ≤ y := rpow_le_one_add (by positivity) hσ0 hσ1
    have hpos : 0 < (n / W) ^ σ := by positivity
    calc y⁻¹ ≤ ((n / W) ^ σ)⁻¹ := inv_anti₀ hpos hle
      _ = W ^ σ * n ^ (-σ) := by
          rw [Real.div_rpow hn0.le hW0.le, inv_div, Real.rpow_neg hn0.le, div_eq_mul_inv]
  have hsplitn : n ^ (-(1 / 2 : ℝ) + e) = n ^ (-(1 / 2 : ℝ)) * n ^ e :=
    Real.rpow_add hn0 _ _
  have hsplitσ : n ^ (-(1 / 2 : ℝ) - σ) = n ^ (-(1 / 2 : ℝ)) * n ^ (-σ) := by
    rw [sub_eq_add_neg, Real.rpow_add hn0]
  have hy2 : y * y ^ (-(2 : ℝ)) = y⁻¹ := by
    rw [Real.rpow_neg hy0.le, Real.rpow_two]; field_simp
  rw [hsplitn, hsplitσ]
  have hA : 0 ≤ n ^ (-(1 / 2 : ℝ)) := by positivity
  calc n ^ (-(1 / 2 : ℝ)) * n ^ e * y ^ (-B)
      ≤ n ^ (-(1 / 2 : ℝ)) * (Real.exp c * y) * y ^ (-(2 : ℝ)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 hA) h2 (by positivity) (by positivity)
    _ = Real.exp c * n ^ (-(1 / 2 : ℝ)) * (y * y ^ (-(2 : ℝ))) := by ring
    _ = Real.exp c * n ^ (-(1 / 2 : ℝ)) * y⁻¹ := by rw [hy2]
    _ ≤ Real.exp c * n ^ (-(1 / 2 : ℝ)) * (W ^ σ * n ^ (-σ)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = Real.exp c * W ^ σ * (n ^ (-(1 / 2 : ℝ)) * n ^ (-σ)) := by ring

/-- **Lemma lem:G, first clause** (lines 1536-1540): for j ≥ 1 and ε > 0 there is C
    (depending on j, ε) such that for every q ≥ 1 and Z ≥ 1, the sum of
    τ_j(a)τ_j(b)(ab)^{−1/2} over the pairs a, b ≥ 1 with ab ≤ Z and a ≡ b (mod q),
    a ≠ b, or a ≡ −b (mod q), is at most C Z^{1/2+ε}/q. (Every such pair has
    a, b ≤ Z, so the pairs are those of [1, ⌊Z⌋]² with ab ≤ Z.) -/
theorem lemG_first (j : ℕ) (hj : 1 ≤ j) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → ∀ Z : ℝ, 1 ≤ Z →
      ∑ x ∈ (Icc 1 ⌊Z⌋₊ ×ˢ Icc 1 ⌊Z⌋₊).filter
          (fun x => (x.1 : ℝ) * x.2 ≤ Z ∧ GCond q x.1 x.2),
        (tauJ j x.1 : ℝ) * tauJ j x.2 * ((x.1 : ℝ) * x.2) ^ (-(1 / 2 : ℝ))
        ≤ C * Z ^ (1 / 2 + ε) / q := by
  obtain ⟨C₁, hC₁, hτ⟩ := exists_tauJ_le j hj (ε / 2) (by positivity)
  refine ⟨C₁ ^ 2 * KG (ε / 2), by have := KG_nonneg (ε / 2); positivity, fun q hq Z hZ => ?_⟩
  set s := (Icc 1 ⌊Z⌋₊ ×ˢ Icc 1 ⌊Z⌋₊).filter (fun x => (x.1 : ℝ) * x.2 ≤ Z ∧ GCond q x.1 x.2)
  have hs : ∀ x ∈ s, 1 ≤ x.1 ∧ 1 ≤ x.2 ∧ (x.1 : ℝ) * x.2 ≤ Z ∧ GCond q x.1 x.2 := by
    intro x hx
    simp only [s, mem_filter, mem_product, mem_Icc] at hx
    exact ⟨hx.1.1.1, hx.1.2.1, hx.2⟩
  have hpt : ∀ x ∈ s, (tauJ j x.1 : ℝ) * tauJ j x.2 * ((x.1 : ℝ) * x.2) ^ (-(1 / 2 : ℝ))
      ≤ C₁ ^ 2 * Z ^ (1 / 2 + ε) * pairW (ε / 2) x := by
    intro x hx
    obtain ⟨ha, hb, hZab, -⟩ := hs x hx
    have ha' : (1 : ℝ) ≤ x.1 := by exact_mod_cast ha
    have hb' : (1 : ℝ) ≤ x.2 := by exact_mod_cast hb
    have hn : (1 : ℝ) ≤ (x.1 : ℝ) * x.2 := by nlinarith
    have hn0 : (0 : ℝ) < (x.1 : ℝ) * x.2 := by linarith
    have hττ : (tauJ j x.1 : ℝ) * tauJ j x.2 ≤ C₁ ^ 2 * ((x.1 : ℝ) * x.2) ^ (ε / 2) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      have h1 := hτ x.1 ha
      have h2 := hτ x.2 hb
      calc (tauJ j x.1 : ℝ) * tauJ j x.2
          ≤ (C₁ * (x.1 : ℝ) ^ (ε / 2)) * (C₁ * (x.2 : ℝ) ^ (ε / 2)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = _ := by ring
    have hZ' : ((x.1 : ℝ) * x.2) ^ (1 / 2 + ε) ≤ Z ^ (1 / 2 + ε) :=
      Real.rpow_le_rpow hn0.le hZab (by positivity)
    have hexp : ((x.1 : ℝ) * x.2) ^ (ε / 2) * ((x.1 : ℝ) * x.2) ^ (-(1 / 2 : ℝ))
        = ((x.1 : ℝ) * x.2) ^ (1 / 2 + ε) * pairW (ε / 2) x := by
      unfold pairW
      rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
      congr 1; ring
    calc (tauJ j x.1 : ℝ) * tauJ j x.2 * ((x.1 : ℝ) * x.2) ^ (-(1 / 2 : ℝ))
        ≤ C₁ ^ 2 * ((x.1 : ℝ) * x.2) ^ (ε / 2) * ((x.1 : ℝ) * x.2) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hττ (by positivity)
      _ = C₁ ^ 2 * (((x.1 : ℝ) * x.2) ^ (1 / 2 + ε) * pairW (ε / 2) x) := by
          rw [mul_assoc, hexp]
      _ ≤ C₁ ^ 2 * (Z ^ (1 / 2 + ε) * pairW (ε / 2) x) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hZ' (pairW_nonneg _ x)
      _ = C₁ ^ 2 * Z ^ (1 / 2 + ε) * pairW (ε / 2) x := by ring
  have hcore := sum_pairW_le (δ := ε / 2) (by positivity) hq s
    (fun x hx => ⟨(hs x hx).1, (hs x hx).2.1, (hs x hx).2.2.2⟩)
  calc _ ≤ ∑ x ∈ s, C₁ ^ 2 * Z ^ (1 / 2 + ε) * pairW (ε / 2) x := sum_le_sum hpt
    _ = C₁ ^ 2 * Z ^ (1 / 2 + ε) * ∑ x ∈ s, pairW (ε / 2) x := by rw [mul_sum]
    _ ≤ C₁ ^ 2 * Z ^ (1 / 2 + ε) * (KG (ε / 2) / q) :=
        mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = C₁ ^ 2 * KG (ε / 2) * Z ^ (1 / 2 + ε) / q := by ring

/-- The summand of the second clause of Lemma lem:G, as a function on ℕ × ℕ (zero off
    the pairs a, b ≥ 1 of the two classes):
    τ(a)τ(b)(ab)^{−1/2+c/log 2W}(1+ab/W)^{−B}. -/
noncomputable def lemGTerm (q : ℕ) (W B c : ℝ) (x : ℕ × ℕ) : ℝ :=
  if 1 ≤ x.1 ∧ 1 ≤ x.2 ∧ GCond q x.1 x.2 then
    (x.1.divisors.card : ℝ) * x.2.divisors.card *
      ((x.1 : ℝ) * x.2) ^ (-(1 / 2 : ℝ) + c / Real.log (2 * W)) *
      (1 + (x.1 : ℝ) * x.2 / W) ^ (-B)
  else 0

theorem lemGTerm_nonneg (q : ℕ) (W B c : ℝ) (x : ℕ × ℕ) (hW : 0 < W) :
    0 ≤ lemGTerm q W B c x := by
  unfold lemGTerm
  split_ifs
  · have : 0 ≤ 1 + (x.1 : ℝ) * x.2 / W := by positivity
    positivity
  · exact le_rfl

/-- **Lemma lem:G, second clause** (lines 1540-1543): for ε > 0 and c₀ ≥ 0 there is C
    (depending on c₀, ε) such that for every q ≥ 1, W ≥ 1, B ≥ 2 and 0 ≤ c ≤ c₀ with
    c ≤ log 2W, the sum over the pairs a, b ≥ 1 with a ≡ b (mod q), a ≠ b, or
    a ≡ −b (mod q) of τ(a)τ(b)(ab)^{−1/2+c/log 2W}(1+ab/W)^{−B} converges absolutely and
    is at most C W^{1/2+ε}/q. (The paper's ≪_{c,ε}; here uniform in c ∈ [0, c₀].) -/
theorem lemG_second (ε : ℝ) (hε : 0 < ε) (c₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → ∀ W : ℝ, 1 ≤ W → ∀ B : ℝ, 2 ≤ B →
      ∀ c : ℝ, 0 ≤ c → c ≤ c₀ → c ≤ Real.log (2 * W) →
        Summable (lemGTerm q W B c) ∧ ∑' x, lemGTerm q W B c x ≤ C * W ^ (1 / 2 + ε) / q := by
  set ε' := min ε (1 / 4) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 4 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  obtain ⟨C₁, hC₁, hτ⟩ := exists_card_divisors_le (ε' / 2) (by positivity)
  refine ⟨C₁ ^ 2 * Real.exp c₀ * KG (ε' / 2),
    by have := KG_nonneg (ε' / 2); positivity, fun q hq W hW B hB c hc hcc₀ hcW => ?_⟩
  have hW0 : 0 < W := by linarith
  have hnn : 0 ≤ lemGTerm q W B c := fun x => lemGTerm_nonneg q W B c x hW0
  -- pointwise bound on the support
  have hpt : ∀ x : ℕ × ℕ, 1 ≤ x.1 → 1 ≤ x.2 → GCond q x.1 x.2 →
      lemGTerm q W B c x ≤ C₁ ^ 2 * Real.exp c₀ * W ^ (1 / 2 + ε) * pairW (ε' / 2) x := by
    intro x ha hb hG
    unfold lemGTerm
    rw [ite_eq_left ⟨ha, hb, hG⟩]
    have ha' : (1 : ℝ) ≤ x.1 := by exact_mod_cast ha
    have hb' : (1 : ℝ) ≤ x.2 := by exact_mod_cast hb
    have hn : (1 : ℝ) ≤ (x.1 : ℝ) * x.2 := by nlinarith
    have hn0 : (0 : ℝ) < (x.1 : ℝ) * x.2 := by linarith
    have hττ : (x.1.divisors.card : ℝ) * x.2.divisors.card
        ≤ C₁ ^ 2 * ((x.1 : ℝ) * x.2) ^ (ε' / 2) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      calc (x.1.divisors.card : ℝ) * x.2.divisors.card
          ≤ (C₁ * (x.1 : ℝ) ^ (ε' / 2)) * (C₁ * (x.2 : ℝ) ^ (ε' / 2)) :=
            mul_le_mul (hτ x.1 ha) (hτ x.2 hb) (by positivity) (by positivity)
        _ = _ := by ring
    have hw := weight_le_rankin (σ := 1 / 2 + ε') hn hW hB hc hcW (by positivity)
      (by linarith)
    have hec : Real.exp c ≤ Real.exp c₀ := Real.exp_le_exp.2 hcc₀
    have hWe : W ^ (1 / 2 + ε') ≤ W ^ (1 / 2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hW (by linarith)
    have hexp : ((x.1 : ℝ) * x.2) ^ (ε' / 2) * ((x.1 : ℝ) * x.2) ^ (-(1 / 2 : ℝ) - (1 / 2 + ε'))
        = pairW (ε' / 2) x := by
      unfold pairW
      rw [← Real.rpow_add hn0]
      congr 1; ring
    calc (x.1.divisors.card : ℝ) * x.2.divisors.card *
          ((x.1 : ℝ) * x.2) ^ (-(1 / 2 : ℝ) + c / Real.log (2 * W)) *
          (1 + (x.1 : ℝ) * x.2 / W) ^ (-B)
        = (x.1.divisors.card : ℝ) * x.2.divisors.card *
          (((x.1 : ℝ) * x.2) ^ (-(1 / 2 : ℝ) + c / Real.log (2 * W)) *
          (1 + (x.1 : ℝ) * x.2 / W) ^ (-B)) := by ring
      _ ≤ (C₁ ^ 2 * ((x.1 : ℝ) * x.2) ^ (ε' / 2)) *
          (Real.exp c * W ^ (1 / 2 + ε') * ((x.1 : ℝ) * x.2) ^ (-(1 / 2 : ℝ) - (1 / 2 + ε'))) :=
          mul_le_mul hττ hw (by positivity) (by positivity)
      _ = C₁ ^ 2 * Real.exp c * W ^ (1 / 2 + ε') *
          (((x.1 : ℝ) * x.2) ^ (ε' / 2) *
            ((x.1 : ℝ) * x.2) ^ (-(1 / 2 : ℝ) - (1 / 2 + ε'))) := by ring
      _ = C₁ ^ 2 * Real.exp c * W ^ (1 / 2 + ε') * pairW (ε' / 2) x := by rw [hexp]
      _ ≤ C₁ ^ 2 * Real.exp c₀ * W ^ (1 / 2 + ε) * pairW (ε' / 2) x := by
          apply mul_le_mul_of_nonneg_right _ (pairW_nonneg _ x)
          apply mul_le_mul (mul_le_mul_of_nonneg_left hec (by positivity)) hWe
            (by positivity) (by positivity)
  -- finite sums
  have hfin : ∀ u : Finset (ℕ × ℕ),
      ∑ x ∈ u, lemGTerm q W B c x ≤ C₁ ^ 2 * Real.exp c₀ * KG (ε' / 2) * W ^ (1 / 2 + ε) / q := by
    intro u
    set P : ℕ × ℕ → Prop := fun x => 1 ≤ x.1 ∧ 1 ≤ x.2 ∧ GCond q x.1 x.2
    rw [← sum_filter_add_sum_filter_not u P]
    have h0 : ∑ x ∈ u.filter (fun x => ¬ P x), lemGTerm q W B c x = 0 := by
      apply sum_eq_zero
      intro x hx
      rw [mem_filter] at hx
      unfold lemGTerm
      rw [ite_eq_right hx.2]
    rw [h0, add_zero]
    have hcore := sum_pairW_le (δ := ε' / 2) (by positivity) hq (u.filter P)
      (fun x hx => (mem_filter.1 hx).2)
    calc ∑ x ∈ u.filter P, lemGTerm q W B c x
        ≤ ∑ x ∈ u.filter P, C₁ ^ 2 * Real.exp c₀ * W ^ (1 / 2 + ε) * pairW (ε' / 2) x := by
          apply sum_le_sum
          intro x hx
          obtain ⟨h1, h2, h3⟩ := (mem_filter.1 hx).2
          exact hpt x h1 h2 h3
      _ = C₁ ^ 2 * Real.exp c₀ * W ^ (1 / 2 + ε) * ∑ x ∈ u.filter P, pairW (ε' / 2) x := by
          rw [mul_sum]
      _ ≤ C₁ ^ 2 * Real.exp c₀ * W ^ (1 / 2 + ε) * (KG (ε' / 2) / q) :=
          mul_le_mul_of_nonneg_left hcore (by positivity)
      _ = _ := by ring
  exact ⟨summable_of_sum_le hnn hfin, Real.tsum_le_of_sum_le hnn hfin⟩

end ZetaGap.Paper1
