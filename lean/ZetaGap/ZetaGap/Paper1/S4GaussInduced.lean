/-
  ZetaGap/Paper1/S4GaussInduced.lean -- character-sum facts behind Lemma lem:delta of paper 1
  (Section 4.3, lines 849-906; milestone M6b). The paper's proof of Lemma lem:delta cites the
  decomposition [CGG, (5.6)-(5.11)]; here that decomposition is not assumed but proved, for
  squarefree k, from the following elementary facts (S4Delta.lean assembles them):

    * the Ramanujan sum at 1: Σ_{y unit mod M} e(y/M) = μ(M) (`ramanujan_one`), by Möbius
      inversion over d ∣ (y, M) and the vanishing of Σ_{z<L} e(z/L) for L > 1;
    * the Gauss sum of an induced character in the coprime case: if χ modulo N = K M,
      (K, M) = 1, is induced by ψ modulo K, then τ(χ) = μ(M) ψ(M) τ(ψ)
      (`gaussSum_changeLevel`, `gaussSum_changeLevel'`), by the Chinese remainder theorem
      (Mathlib's `ZMod.chineseRemainder`) and e(j/KM) = e(ju/K) e(jv/M) for uM + vK = 1;
    * the expansion of an additive character into multiplicative ones: for a unit a modulo N,
      Σ_χ χ(a) τ(χ̄) = φ(N) e(a/N) (`sum_char_mul_gaussSum_inv`), from Mathlib's orthogonality
      `DirichletCharacter.sum_char_inv_mul_char_eq`;
    * the reindexing of the characters modulo N by their conductor K ∣ N and the primitive
      character inducing them (`sum_by_conductor`), from Mathlib's `conductor`,
      `FactorsThrough`, `changeLevel_injective`, `conductor_changeLevel`.

  Conventions: τ(χ) = `gaussSum χ ZMod.stdAddChar`, e(a/N) = `ZMod.stdAddChar a`
  (Mathlib's `ZMod.stdAddChar_coe`: e^{2πi j/N} at the class of j), χ̄ = χ⁻¹. "Primitive
  modulo K" is `ψ.conductor = K` (definitionally Mathlib's `IsPrimitive`), used as a decidable
  filter.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.CharacterSums

open DirichletCharacter Complex Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace ZetaGap.Paper1


theorem sum_zmod_eq_sum_range (M : ℕ) [NeZero M] (f : ZMod M → ℂ) :
    ∑ y : ZMod M, f y = ∑ j ∈ Finset.range M, f (j : ZMod M) := by
  refine Finset.sum_nbij' (fun y => y.val) (fun j => (j : ZMod M)) ?_ ?_ ?_ ?_ ?_
  · intro y _; simp [ZMod.val_lt]
  · intro j _; simp
  · intro y _; simp
  · intro j hj
    rw [Finset.mem_range] at hj; simp [ZMod.val_cast_of_lt hj]
  · intro y _; simp

theorem sum_divisors_moebius (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℂ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f n) (coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← h]; simp

/-- Σ_{z < L} ζ_L^z = [L = 1] for ζ_L = e^{2πi/L}. -/
theorem sum_range_rootOfUnity {L : ℕ} (hL : 0 < L) :
    ∑ z ∈ Finset.range L, Complex.exp (2 * Real.pi * I / L) ^ z = if L = 1 then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · exact (Complex.isPrimitiveRoot_exp L hL.ne').geom_sum_eq_zero (by omega)

/-- **The Ramanujan sum at 1**: c_M(1) := Σ_{y unit mod M} e(y/M) = μ(M). -/
theorem ramanujan_one (M : ℕ) [NeZero M] :
    ∑ y : ZMod M, (if IsUnit y then ZMod.stdAddChar y else 0) = (μ M : ℂ) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  set ζ := Complex.exp (2 * Real.pi * I / M) with hζ
  rw [sum_zmod_eq_sum_range]
  have h1 : ∀ j ∈ Finset.range M, (if IsUnit (j : ZMod M) then ZMod.stdAddChar (j : ZMod M) else 0) =
      ∑ d ∈ M.divisors, if d ∣ j then (μ d : ℂ) * ζ ^ j else 0 := by
    intro j _
    have hs : ZMod.stdAddChar (j : ZMod M) = ζ ^ j := by
      have := ZMod.stdAddChar_coe (N := M) (j : ℤ)
      rw [Int.cast_natCast] at this
      rw [this, hζ, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    rw [hs]
    simp only [ZMod.isUnit_iff_coprime]
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have : M.divisors.filter (· ∣ j) = (Nat.gcd j M).divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h3, h1⟩, Nat.gcd_ne_zero_right h2⟩
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h2, hM.ne'⟩, h1⟩
    rw [this, sum_divisors_moebius]
    by_cases hc : Nat.Coprime j M
    · rw [ite_eq_left hc, ite_eq_left hc]; simp
    · rw [ite_eq_right hc, ite_eq_right hc]; simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ d ∈ M.divisors, ∑ j ∈ Finset.range M, (if d ∣ j then (μ d : ℂ) * ζ ^ j else 0) =
      (μ d : ℂ) * (if M / d = 1 then 1 else 0) := by
    intro d hd
    have hdM := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    have hL : 0 < M / d := Nat.div_pos (Nat.le_of_dvd hM hdM) hd0
    rw [← sum_range_rootOfUnity hL]
    have himg : (Finset.range M).filter (d ∣ ·) = (Finset.range (M / d)).image (fun z => d * z) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hj, z, rfl⟩
        refine ⟨z, ?_, rfl⟩
        rw [Nat.lt_div_iff_mul_lt' hdM]; linarith
      · rintro ⟨z, hz, rfl⟩
        refine ⟨?_, dvd_mul_right d z⟩
        rw [Nat.lt_div_iff_mul_lt' hdM] at hz; linarith
    rw [himg, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hd0 h)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [pow_mul, hζ, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
    congr 1
    have : ((M / d : ℕ) : ℂ) = (M : ℂ) / d := by
      rw [Nat.cast_div hdM (by exact_mod_cast hd0.ne')]
    rw [this]
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    field_simp
  rw [Finset.sum_congr rfl h2]
  rw [Finset.sum_eq_single M]
  · simp [Nat.div_self hM]
  · intro d hd hdM
    have hdvd := Nat.dvd_of_mem_divisors hd
    have : M / d ≠ 1 := by
      intro h
      apply hdM
      have := Nat.div_mul_cancel hdvd
      rw [h, one_mul] at this; exact this
    simp [this]
  · intro h; exact absurd (Nat.mem_divisors_self M hM.ne') h

theorem cr_fst {K M : ℕ} [NeZero K] [NeZero M] (h : K.Coprime M) (b : ZMod (K * M)) :
    (ZMod.chineseRemainder h b).1 = (b.val : ZMod K) := by
  have : NeZero (K * M) := ⟨mul_ne_zero (NeZero.ne K) (NeZero.ne M)⟩
  show (ZMod.cast b : ZMod K × ZMod M).1 = _
  rw [Prod.fst_zmod_cast, ZMod.cast_eq_val]

theorem cr_snd {K M : ℕ} [NeZero K] [NeZero M] (h : K.Coprime M) (b : ZMod (K * M)) :
    (ZMod.chineseRemainder h b).2 = (b.val : ZMod M) := by
  have : NeZero (K * M) := ⟨mul_ne_zero (NeZero.ne K) (NeZero.ne M)⟩
  show (ZMod.cast b : ZMod K × ZMod M).2 = _
  rw [Prod.snd_zmod_cast, ZMod.cast_eq_val]

/-- e(j/(KM)) = e(ju/K) e(jv/M) for uM + vK = 1. -/
theorem stdAddChar_split {K M : ℕ} [NeZero K] [NeZero M] (h : K.Coprime M) {u v : ℤ}
    (huv : u * M + v * K = 1) (b : ZMod (K * M)) :
    (ZMod.stdAddChar b : ℂ) = ZMod.stdAddChar ((ZMod.chineseRemainder h b).1 * (u : ZMod K)) *
      ZMod.stdAddChar ((ZMod.chineseRemainder h b).2 * (v : ZMod M)) := by
  have : NeZero (K * M) := ⟨mul_ne_zero (NeZero.ne K) (NeZero.ne M)⟩
  rw [cr_fst, cr_snd]
  have e1 : ((b.val : ℕ) : ZMod K) * (u : ZMod K) = (((b.val : ℤ) * u : ℤ) : ZMod K) := by push_cast; rfl
  have e2 : ((b.val : ℕ) : ZMod M) * (v : ZMod M) = (((b.val : ℤ) * v : ℤ) : ZMod M) := by push_cast; rfl
  have e0 : b = (((b.val : ℤ)) : ZMod (K * M)) := by simp
  rw [e1, e2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  conv_lhs => rw [e0, ZMod.stdAddChar_coe]
  rw [← Complex.exp_add]
  congr 1
  have hK : (K : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne K
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have huv' : (u : ℂ) * M + v * K = 1 := by exact_mod_cast huv
  push_cast
  rw [div_add_div _ _ hK hM, div_eq_div_iff (mul_ne_zero hK hM) (mul_ne_zero hK hM)]
  linear_combination (2 * Real.pi * I * (b.val : ℂ) * K * M) * huv'.symm

/-- The induced character on the CRT coordinates. -/
theorem changeLevel_cr {K M : ℕ} [NeZero K] [NeZero M] (h : K.Coprime M)
    (ψ : DirichletCharacter ℂ K) (b : ZMod (K * M)) :
    changeLevel (dvd_mul_right K M) ψ b =
      if IsUnit (ZMod.chineseRemainder h b).2 then ψ (ZMod.chineseRemainder h b).1 else 0 := by
  have : NeZero (K * M) := ⟨mul_ne_zero (NeZero.ne K) (NeZero.ne M)⟩
  have hunit : IsUnit b ↔ IsUnit (ZMod.chineseRemainder h b).1 ∧
      IsUnit (ZMod.chineseRemainder h b).2 := by
    rw [← Prod.isUnit_iff]
    exact (isUnit_map_iff (ZMod.chineseRemainder h) b).symm
  by_cases hb : IsUnit b
  · have h2 := (hunit.mp hb).2
    rw [ite_eq_left h2]
    have := changeLevel_eq_cast_of_dvd ψ (dvd_mul_right K M) hb.unit
    rw [IsUnit.unit_spec] at this
    rw [this, cr_fst, ZMod.cast_eq_val]
  · rw [MulChar.map_nonunit _ hb]
    split_ifs with h2
    · have h1 : ¬ IsUnit (ZMod.chineseRemainder h b).1 := fun h1 => hb (hunit.mpr ⟨h1, h2⟩)
      rw [MulChar.map_nonunit _ h1]
    · rfl

/-- **The Gauss sum of an induced character** (coprime case): for K ∣ N with (K, N/K) = 1,
    τ(χ) = μ(N/K) ψ(N/K) τ(ψ) when χ mod N is induced by ψ mod K. -/
theorem gaussSum_changeLevel {K M : ℕ} [NeZero K] [NeZero M] (h : K.Coprime M)
    (ψ : DirichletCharacter ℂ K) :
    haveI : NeZero (K * M) := ⟨mul_ne_zero (NeZero.ne K) (NeZero.ne M)⟩
    gaussSum (changeLevel (dvd_mul_right K M) ψ) (ZMod.stdAddChar (N := K * M)) =
      (μ M : ℂ) * ψ (M : ZMod K) * gaussSum ψ ZMod.stdAddChar := by
  have : NeZero (K * M) := ⟨mul_ne_zero (NeZero.ne K) (NeZero.ne M)⟩
  obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, u * M + v * K = 1 := by
    obtain ⟨a, b, hab⟩ := (Nat.Coprime.isCoprime h)
    exact ⟨b, a, by linarith⟩
  unfold gaussSum
  simp_rw [changeLevel_cr h ψ, stdAddChar_split h huv]
  rw [Fintype.sum_equiv (ZMod.chineseRemainder h).toEquiv (fun b =>
      (if IsUnit (ZMod.chineseRemainder h b).2 then ψ (ZMod.chineseRemainder h b).1 else 0) *
        (ZMod.stdAddChar ((ZMod.chineseRemainder h b).1 * (u : ZMod K)) *
          ZMod.stdAddChar ((ZMod.chineseRemainder h b).2 * (v : ZMod M))))
      (fun p : ZMod K × ZMod M =>
      (if IsUnit p.2 then ψ p.1 else 0) * (ZMod.stdAddChar (p.1 * (u : ZMod K)) *
        ZMod.stdAddChar (p.2 * (v : ZMod M)))) (fun b => rfl)]
  rw [Fintype.sum_prod_type]
  have hfac : ∀ x : ZMod K, ∑ y : ZMod M, (if IsUnit y then ψ x else 0) *
      (ZMod.stdAddChar (x * (u : ZMod K)) * ZMod.stdAddChar (y * (v : ZMod M))) =
      ψ x * ZMod.stdAddChar (x * (u : ZMod K)) *
        ∑ y : ZMod M, (if IsUnit y then ZMod.stdAddChar (y * (v : ZMod M)) else 0) := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  simp_rw [hfac]
  rw [← Finset.sum_mul]
  -- the M-part: Ramanujan's sum
  have hv : IsUnit (v : ZMod M) := by
    have : ((v : ℤ) : ZMod M) * (K : ZMod M) = 1 := by
      have := congrArg (fun z : ℤ => (z : ZMod M)) huv
      push_cast at this
      rwa [ZMod.natCast_self, mul_zero, zero_add] at this
    exact IsUnit.of_mul_eq_one _ this
  have hR : ∑ y : ZMod M, (if IsUnit y then ZMod.stdAddChar (y * (v : ZMod M)) else 0) = (μ M : ℂ) := by
    rw [← ramanujan_one M]
    refine Fintype.sum_bijective (· * (v : ZMod M)) ?_ _ _ fun y => ?_
    · exact (hv.unit.mulRight_bijective)
    · by_cases hy : IsUnit y
      · simp [hy, hv]
      · simp [hy, IsUnit.mul_iff]
  -- the K-part
  have hu : (u : ZMod K) * (M : ZMod K) = 1 := by
    have := congrArg (fun z : ℤ => (z : ZMod K)) huv
    push_cast at this
    rwa [ZMod.natCast_self, mul_zero, add_zero] at this
  have hMu : IsUnit (M : ZMod K) := IsUnit.of_mul_eq_one_right _ hu
  have hK : ∑ x : ZMod K, ψ x * ZMod.stdAddChar (x * (u : ZMod K)) =
      ψ (M : ZMod K) * ∑ x : ZMod K, ψ x * ZMod.stdAddChar x := by
    rw [Finset.mul_sum]
    symm
    refine Fintype.sum_bijective ((M : ZMod K) * ·) hMu.unit.mulLeft_bijective _ _ fun x => ?_
    rw [map_mul ψ, show (M : ZMod K) * x * (u : ZMod K) = x * ((u : ZMod K) * M) by ring, hu,
      mul_one]
    ring
  rw [hK, hR]
  ring

theorem inv_apply_unit {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {b : ZMod N} (hb : IsUnit b) :
    χ⁻¹ b = χ b⁻¹ := by
  have h0 : χ b ≠ 0 := (hb.map χ).ne_zero
  have h1 : χ⁻¹ b * χ b = 1 := by
    rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hb]
  have h2 : χ b⁻¹ * χ b = 1 := by
    rw [← map_mul, ZMod.inv_mul_of_unit b hb, map_one]
  exact mul_right_cancel₀ h0 (h1.trans h2.symm)

/-- e(a/N) in characters: Σ_χ χ(a) τ(χ̄) = φ(N) e(a/N) for a unit a. -/
theorem sum_char_mul_gaussSum_inv (N : ℕ) [NeZero N] {a : ZMod N} (ha : IsUnit a) :
    ∑ χ : DirichletCharacter ℂ N, χ a * gaussSum χ⁻¹ ZMod.stdAddChar =
      (Nat.totient N : ℂ) * ZMod.stdAddChar a := by
  unfold gaussSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ b : ZMod N, ∑ χ : DirichletCharacter ℂ N, χ a * (χ⁻¹ b * ZMod.stdAddChar b) =
      (if b = a then (Nat.totient N : ℂ) else 0) * ZMod.stdAddChar b := by
    intro b
    by_cases hb : IsUnit b
    · rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb a, Finset.sum_mul]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [inv_apply_unit χ hb]; ring
    · have hba : b ≠ a := fun h => hb (h ▸ ha)
      rw [ite_eq_right hba, zero_mul]
      refine Finset.sum_eq_zero fun χ _ => ?_
      rw [MulChar.map_nonunit _ hb]; ring
  simp_rw [this]
  simp

/-- The sum over the primitive characters ψ modulo K of F(χ), χ the character modulo N induced
    by ψ (0 unless K ∣ N, K ≠ 0). -/
noncomputable def primSum (N : ℕ) (F : DirichletCharacter ℂ N → ℂ) (K : ℕ) : ℂ :=
  if h : K ∣ N ∧ K ≠ 0 then
    haveI : NeZero K := ⟨h.2⟩
    ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ K => ψ.conductor = K),
      F (changeLevel h.1 ψ)
  else 0

/-- Every character modulo N is induced by exactly one primitive character, of conductor K ∣ N. -/
theorem sum_by_conductor (N : ℕ) [NeZero N] (F : DirichletCharacter ℂ N → ℂ) :
    ∑ χ, F χ = ∑ K ∈ N.divisors, primSum N F K := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := N.divisors)
    (g := fun χ : DirichletCharacter ℂ N => χ.conductor)
    (fun χ _ => Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne N⟩)]
  refine Finset.sum_congr rfl fun K hK => ?_
  have hKN := Nat.dvd_of_mem_divisors hK
  have hK0 : K ≠ 0 := (Nat.pos_of_mem_divisors hK).ne'
  unfold primSum
  rw [dite_eq_left ⟨hKN, hK0⟩]
  have : NeZero K := ⟨hK0⟩
  symm
  refine Finset.sum_bij (fun ψ _ => changeLevel hKN ψ) ?_ ?_ ?_ ?_
  · intro ψ hψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
    rw [conductor_changeLevel]; exact hψ
  · intro ψ₁ _ ψ₂ _ h
    exact changeLevel_injective hKN h
  · intro χ hχ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ
    have hft : χ.FactorsThrough K := hχ ▸ χ.factorsThrough_conductor
    refine ⟨hft.χ₀, ?_, hft.eq_changeLevel.symm⟩
    -- `rw`, not `simp`: a `simp` here makes Lean generate the auxiliary congruence lemma
    -- `DirichletCharacter.FactorsThrough.χ₀.congr_simp`, which Tau Ceti also generates, and the
    -- two cannot be imported together (`../Unconditional`).
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← conductor_changeLevel _ hKN, ← hft.eq_changeLevel, hχ]
  · intro ψ _; rfl

theorem inv_mul_self_unit {K : ℕ} (ψ : DirichletCharacter ℂ K) {x : ZMod K} (hx : IsUnit x) :
    ψ⁻¹ x * ψ x = 1 := by
  rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hx]

/-- The Gauss-sum formula at a general level N with K ∣ N, (K, N/K) = 1. -/
theorem gaussSum_changeLevel' {K N : ℕ} [NeZero K] [NeZero N] (hKN : K ∣ N)
    (hcop : K.Coprime (N / K)) (ψ : DirichletCharacter ℂ K) :
    gaussSum (changeLevel hKN ψ) (ZMod.stdAddChar (N := N)) =
      (μ (N / K) : ℂ) * ψ ((N / K : ℕ) : ZMod K) * gaussSum ψ ZMod.stdAddChar := by
  obtain ⟨M, rfl⟩ := hKN
  have hK0 : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  rw [Nat.mul_div_cancel_left _ hK0] at hcop ⊢
  have : NeZero M := ⟨fun h => by subst h; exact NeZero.ne (K * 0) (by simp)⟩
  exact gaussSum_changeLevel hcop ψ

theorem inv_apply_of_mul_eq_one {K : ℕ} (ψ : DirichletCharacter ℂ K) {x y : ZMod K}
    (hxy : x * y = 1) : ψ⁻¹ x = ψ y := by
  have hx : IsUnit x := IsUnit.of_mul_eq_one _ hxy
  have h0 : ψ x ≠ 0 := (hx.map ψ).ne_zero
  have h1 := inv_mul_self_unit ψ hx
  have h2 : ψ y * ψ x = 1 := by rw [← map_mul, mul_comm, hxy, map_one]
  exact mul_right_cancel₀ h0 (h1.trans h2.symm)

end ZetaGap.Paper1
