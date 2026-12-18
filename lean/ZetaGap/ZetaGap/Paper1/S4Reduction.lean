/-
  ZetaGap/Paper1/S4Reduction.lean -- Proposition prop:reduction of paper 1 (Section 4.5,
  lines 1134-1163 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`; milestone M6d).

  The proposition (lines 1134-1145). Assume the Riemann hypothesis and let y < q. Put
  𝒟_ν(s) := Σ_{kl≤y} b(kl)μ(k)k^{s−1}/(lφ(k)) D_ν(s;l,kq) (coprime squarefree k, l). Then for
  0 < ε ≤ 1/16, Main_ν = ((q−1)/q) Res_{s=1}[Ŵ(s)q^s𝒟_ν(s)] + O_{ε,P}(𝒦 q^{1/2+ε}).

  Lean form (`propReduction`): 𝒟_ν is `calD θ P q D1c` resp. `calD θ P q (D2c θ P q)` (the
  continuations of Lemma lem:Dnu, S4DnuDefs/S4Dnu), Res_{s=1} is `resCirc · 1 r`, the circle
  integral (2πi)^{−1}∮_{|s−1|=r} for any 0 < r < 1/2 (S4Residue.lean), Main_ν is M6b's
  `MainNu` at a = a_ν, Ŵ is `Whatsum`, 𝒦 is `Kcal σ T`. Hypotheses: `ZetaRHBounds` (Lemma
  lem:zetaRH), P(0) = 0 (for Theorem thm:mollsum), and the standing assumptions: σ admissible
  for T (Theorem 3.5(iii)), q prime, y < q, and y = q^θ ≥ 2 (thm:mollsum is stated for y ≥ 2;
  as in M6c's `propAnu`). The constant depends only on ε and P.

  Proof: `MainNu_eq_lineInt` (S4RedMellin), `reduction_general` (S4RedShift) with the
  ingredients of Lemma lem:Dnu (`Dser_a1_eq`, `differentiableAt_D1c`, `pole_D1c`,
  `lemDnu_bound`, and the ν = 2 versions), `What_bound` for both signs, and `sum_kl_le`
  (S4KLSum) for the k, l-sum on the line Re s = 1/2+2ε' with ε' = ε/32: the exponents are
  q^{1/2+2ε'} q^{8·2ε'} = q^{1/2+9ε/16} ≤ q^{1/2+ε} ("rename ε", line 1162).

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4RedShift
import ZetaGap.Paper1.S4KLSum

open DirichletCharacter Complex MeasureTheory Filter Topology

namespace ZetaGap.Paper1

/-- Sred on the line Re s = 1/2+δ is bounded by the sum of `sum_kl_le`. -/
theorem Sred_le_sum_kl (θ : ℝ) (q : ℕ) (δ : ℝ) :
    Sred θ q (1 / 2 + δ) ≤
      ∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, ∑ l ∈ Finset.Icc 1 ⌊ylen θ q⌋₊,
        (if Squarefree k then
          (k : ℝ) ^ (-(1 / 2 : ℝ) + δ) / ((l : ℝ) * (Nat.totient k : ℝ)) *
            ((tauJ 4 l : ℝ) * kappaH (l * (k * q)) ^ 3 *
              Real.log (3 * ((l * (k * q) : ℕ) : ℝ)) ^ 3)
        else 0) := by
  unfold Sred
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
  have he : (1 / 2 + δ) - 1 = -(1 / 2 : ℝ) + δ := by ring
  split_ifs with h1 h2
  · rw [he]
  · exact absurd h1.2.1 h2
  · have := Sred_term_nonneg k l q (1 / 2 + δ); rwa [he] at this
  · exact le_rfl

/-- The common bound behind both cases of `propReduction`. -/
theorem propReduction_aux {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 16) :
    ∃ CW Ckl J : ℝ, 0 ≤ CW ∧ 0 ≤ Ckl ∧ 0 ≤ J ∧
      (∀ σ T : ℝ, 0 < σ → 0 < T → Admissible σ T → ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 3 / 2 →
        ‖Whatsum σ T z‖ ≤ CW * Kcal σ T / (1 + |z.im|) ^ 2) ∧
      (∀ (θ : ℝ) (q : ℕ), 1 ≤ q → ylen θ q < q →
        Sred θ q (1 / 2 + 2 * (ε / 32)) ≤ Ckl * (q : ℝ) ^ (ε / 2)) ∧
      J = 3 * ∫ y : ℝ, (1 + |y|) ^ (-(2 - 5 * (ε / 32))) := by
  obtain ⟨C0, hC0, hWb⟩ := What_bound
  obtain ⟨Ckl, hCkl, hkl⟩ := sum_kl_le (δ := 2 * (ε / 32)) (by positivity) (by linarith)
  refine ⟨2 * C0, Ckl, 3 * ∫ y : ℝ, (1 + |y|) ^ (-(2 - 5 * (ε / 32))), by positivity, hCkl,
    ?_, ?_, ?_, rfl⟩
  · have : 0 ≤ ∫ y : ℝ, (1 + |y|) ^ (-(2 - 5 * (ε / 32))) :=
      integral_nonneg fun y => by positivity
    positivity
  · intro σ T hσ hT hadm z hz1 hz2
    unfold Whatsum
    have h1 := hWb σ T hσ hT hadm 1 (by simp) z hz1 hz2
    have h2 := hWb σ T hσ hT hadm (-1) (by simp) z hz1 hz2
    calc _ ≤ ‖What σ T 1 z‖ + ‖What σ T (-1) z‖ := norm_add_le _ _
      _ ≤ C0 * Kcal σ T / (1 + |z.im|) ^ 2 + C0 * Kcal σ T / (1 + |z.im|) ^ 2 := add_le_add h1 h2
      _ = _ := by ring
  · intro θ q hq hyq
    have hY : ⌊ylen θ q⌋₊ ≤ q := by
      have : ⌊ylen θ q⌋₊ < q := (Nat.floor_lt (ylen_nonneg θ q)).mpr hyq
      omega
    refine (Sred_le_sum_kl θ q _).trans ((hkl q _ hq hY).trans (le_of_eq ?_))
    congr 2; ring

/-- **Proposition prop:reduction** (lines 1134-1145): under `ZetaRHBounds`, for 0 < ε ≤ 1/16
    and P(0) = 0 there is C = C(ε,P) such that for all σ admissible for T, q prime and θ with
    2 ≤ y = q^θ < q, and every radius 0 < r < 1/2,
      |Main_ν − ((q−1)/q) Res_{s=1}[Ŵ(s)q^s𝒟_ν(s)]| ≤ C 𝒦 q^{1/2+ε}   (ν = 1, 2). -/
theorem propReduction (hZ : ZetaRHBounds) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 16)
    {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ T θ : ℝ) (q : ℕ) [NeZero q], 0 < σ → 0 < T → Admissible σ T →
      q.Prime → 2 ≤ ylen θ q → ylen θ q < q → ∀ r : ℝ, 0 < r → r < 1 / 2 →
      ‖MainNu θ P q σ T (cplxAF a1) - ((q : ℂ) - 1) / q *
          resCirc (fun s => Whatsum σ T s * (q : ℂ) ^ s * calD θ P q D1c s) 1 r‖ ≤
        C * Kcal σ T * (q : ℝ) ^ (1 / 2 + ε) ∧
      ‖MainNu θ P q σ T (cplxAF (a2 θ P q)) - ((q : ℂ) - 1) / q *
          resCirc (fun s => Whatsum σ T s * (q : ℂ) ^ s * calD θ P q (D2c θ P q) s) 1 r‖ ≤
        C * Kcal σ T * (q : ℝ) ^ (1 / 2 + ε) := by
  set ε' := ε / 32 with hε'
  have hε'0 : 0 < ε' := by positivity
  have hε'1 : ε' ≤ 1 / 16 := by linarith
  obtain ⟨CW, Ckl, J, hCW, hCkl, hJ, hW, hS, hJdef⟩ := propReduction_aux hε hε1
  obtain ⟨CD, hCD, hDb⟩ := lemDnu_bound hZ hε'0 hε'1 hP0
  have hPb := Pbound_nonneg P
  refine ⟨(2 * Real.pi)⁻¹ * CW * Pbound P * CD * Ckl * J, by positivity, ?_⟩
  intro σ T θ q _ hσ hT hadm hq hy hyq r hr hr1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
  have hKcal : 0 ≤ Kcal σ T := by unfold Kcal; positivity
  have hSq := hS θ q hq.one_lt.le hyq
  -- the final arithmetic
  have hfin : ∀ X : ℝ, X ≤ (2 * Real.pi)⁻¹ * CW * Kcal σ T * (q : ℝ) ^ (1 / 2 + 2 * ε') *
      Pbound P * CD * Sred θ q (1 / 2 + 2 * ε') * J →
      X ≤ (2 * Real.pi)⁻¹ * CW * Pbound P * CD * Ckl * J * Kcal σ T * (q : ℝ) ^ (1 / 2 + ε) := by
    intro X hX
    refine hX.trans ?_
    have hS0 : 0 ≤ Sred θ q (1 / 2 + 2 * ε') := by
      unfold Sred
      refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => ?_
      split_ifs
      · exact Sred_term_nonneg k l q _
      · exact le_rfl
    have hqq : (q : ℝ) ^ (1 / 2 + 2 * ε') * (q : ℝ) ^ (ε / 2) ≤ (q : ℝ) ^ (1 / 2 + ε) := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by rw [hε']; linarith)
    have h0 : 0 ≤ (2 * Real.pi)⁻¹ * CW * Kcal σ T * Pbound P * CD * J := by positivity
    calc (2 * Real.pi)⁻¹ * CW * Kcal σ T * (q : ℝ) ^ (1 / 2 + 2 * ε') * Pbound P * CD *
          Sred θ q (1 / 2 + 2 * ε') * J
        = ((2 * Real.pi)⁻¹ * CW * Kcal σ T * Pbound P * CD * J) *
          ((q : ℝ) ^ (1 / 2 + 2 * ε') * Sred θ q (1 / 2 + 2 * ε')) := by ring
      _ ≤ ((2 * Real.pi)⁻¹ * CW * Kcal σ T * Pbound P * CD * J) *
          ((q : ℝ) ^ (1 / 2 + 2 * ε') * (Ckl * (q : ℝ) ^ (ε / 2))) := by gcongr
      _ = ((2 * Real.pi)⁻¹ * CW * Kcal σ T * Pbound P * CD * J * Ckl) *
          ((q : ℝ) ^ (1 / 2 + 2 * ε') * (q : ℝ) ^ (ε / 2)) := by ring
      _ ≤ ((2 * Real.pi)⁻¹ * CW * Kcal σ T * Pbound P * CD * J * Ckl) *
          (q : ℝ) ^ (1 / 2 + ε) := by gcongr
      _ = _ := by ring
  constructor
  · refine hfin _ ?_
    rw [hJdef]
    refine reduction_general hσ hT hadm θ P hq hyq summableCoef_a1 (Dc := D1c) ?_ ?_ ?_
      hε'0 hε'1 hCD ?_ hCW (hW σ T hσ hT hadm) hr hr1
    · intro l k' hl hk' hsq hcop s hs
      have : NeZero k' := ⟨by omega⟩
      exact Dser_a1_eq hl hsq hcop hs
    · intro l k' s hs hs1
      exact differentiableAt_D1c hZ l k' hs hs1
    · intro l k'
      obtain ⟨h, hh, heq⟩ := pole_D1c hZ l k'
      refine ⟨fun s => (s - 1) ^ 2 * h s, fun s hs =>
        ((differentiableAt_id.sub_const 1).pow 2).differentiableWithinAt.mul (hh s hs),
        fun s hs hs1 => ?_⟩
      show (s - 1) ^ 5 * D1c l k' s = (s - 1) ^ 2 * h s
      rw [← heq s hs hs1]; ring
    · intro l k' hl hk' s hs1 hs2 hreg
      exact (hDb θ q hy l k' hl hk' s hs1 hs2 hreg).1
  · refine hfin _ ?_
    rw [hJdef]
    refine reduction_general hσ hT hadm θ P hq hyq (summableCoef_a2 θ P q) (Dc := D2c θ P q)
      ?_ ?_ ?_ hε'0 hε'1 hCD ?_ hCW (hW σ T hσ hT hadm) hr hr1
    · intro l k' hl hk' hsq hcop s hs
      have : NeZero k' := ⟨by omega⟩
      exact Dser_a2_eq θ P q hl hsq hcop hs
    · intro l k' s hs hs1
      exact differentiableAt_D2c hZ θ P q l k' hs hs1
    · intro l k'
      exact pole_D2c hZ θ P q l k'
    · intro l k' hl hk' s hs1 hs2 hreg
      exact (hDb θ q hy l k' hl hk' s hs1 hs2 hreg).2

end ZetaGap.Paper1
