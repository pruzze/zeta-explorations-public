/-
  ZetaGap/Paper1/S4EulerLocal.lean -- the local bounds in the proof of Proposition prop:euler of
  paper 1 (Section 4.5, lines 1222-1254 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`;
  milestone M6e):

    "On ℛ one has |u| ≤ p^{−9/10}, |r| ≤ p^{1/5} and |p^{−η}| ≤ p^{1/10} [...]
     f_p = 1 + B_p + O(p^{−8/5}) [...] E_p = 1 + B_p − rB_p + r/p + O(p^{−7/5}) [...]
     Z_p = 1 + B_p − rB_p + r/p + O(p^{−8/5}) and |Z_p| ≥ (1+2^{−4/5})^{−6}(1−2^{−4/5})^5.
     Hence A_p = 1 + (E_p − Z_p)/Z_p = 1 + O(p^{−7/5}) uniformly on ℛ [...]
     At the point, E_p = p/(p−1) = Z_p for p ≠ q [...] and A_q = 1 + O(q^{−4/5})."

  `exists_norm_Zp1Eu_ge`, `exists_norm_Zp2Eu_ge`: |Z_p| ≥ c > 0 on ℛ (every prime p);
  `exists_norm_Ap1Eu_sub_one_le`, `exists_norm_Ap2Eu_sub_one_le`: |A_p − 1| ≤ C p^{−7/5};
  `exists_norm_Aq1Eu_sub_one_le`, `exists_norm_Aq2Eu_sub_one_le`: |A_q − 1| ≤ C q^{−4/5};
  `Ap1Eu_point`, `Ap2Eu_point`: A_p = 1 at s = 1, w = w' = α = β = γ = 0.
  Also `Zp1Eu_ne_zero`, `Zp2Eu_ne_zero`.

  Method. With δ := p^{−4/5}, every factor of f_p and of Z_p is (1 − y)^{±1} with y = p^{−z},
  Re z ≥ 4/5, so |y| ≤ δ ≤ 2/3; then (1 − y)^{−1} = 1 + y + O(δ²) and a product of factors
  1 + L_i + O(δ²) with |L_i| ≤ k_i δ is 1 + Σ L_i + O(δ²) (`EulLocNear`, with constants
  existentially quantified and uniform over the parameter set). The first-order terms of E_p and
  Z_p agree by the exponent identities r u = p^{−1−w}, r p^{−(s+η)} = p^{−(1+w+η)},
  r/p = p^{−(1+w−x)}; this is `eulLoc_alg1`/`eulLoc_alg2`. The lower bound for |Z_p| is the
  cruder (1/3)^7 resp. (1/3)^11 (every factor has norm ≥ 1/3 as |y| ≤ 2/3). The constants are
  not optimised.

  Canonical text: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition);
  line numbers refer to that file.
-/
import ZetaGap.Paper1.S4EulerDefs

open Complex

namespace ZetaGap.Paper1

/-! ## Real-variable facts about p^{−4/5} -/

private lemma eulLoc_two_rpow_le : (2 : ℝ) ^ (-(4 / 5 : ℝ)) ≤ 2 / 3 := by
  have h : ((2 : ℝ) ^ (-(4 / 5 : ℝ))) ^ (5 : ℕ) = (2 : ℝ) ^ (-4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2 : (2 : ℝ) ^ (-4 : ℝ) = 1 / 16 := by
    rw [Real.rpow_neg (by norm_num)]; norm_num
  by_contra hc
  rw [not_le] at hc
  have := pow_lt_pow_left₀ hc (by norm_num) (by norm_num : (5 : ℕ) ≠ 0)
  rw [h, h2] at this
  norm_num at this

private lemma eulLoc_delta_le {P : ℝ} (hP : 2 ≤ P) : P ^ (-(4 / 5 : ℝ)) ≤ 2 / 3 :=
  (Real.rpow_le_rpow_of_nonpos (by norm_num) hP (by norm_num)).trans eulLoc_two_rpow_le

private lemma eulLoc_norm_cpow_le {p : ℕ} (hp : 2 ≤ p) {z : ℂ} {a : ℝ} (hz : z.re ≤ a) :
    ‖(p : ℂ) ^ z‖ ≤ (p : ℝ) ^ a := by
  rw [norm_natCast_cpow_of_pos (by omega) z]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ p)) hz

private lemma eulLoc_rpow_facts {P : ℝ} (hP : 2 ≤ P) :
    (P ^ (-(4 / 5 : ℝ))) ^ 2 ≤ P ^ (-(7 / 5 : ℝ)) ∧
      P ^ (1 / 5 : ℝ) * (P ^ (-(4 / 5 : ℝ))) ^ 2 = P ^ (-(7 / 5 : ℝ)) ∧
      P ^ (1 / 5 : ℝ) / (P * (P - 1)) ≤ 2 * P ^ (-(7 / 5 : ℝ)) := by
  have hP0 : 0 < P := by linarith
  have e1 : (P ^ (-(4 / 5 : ℝ))) ^ 2 = P ^ (-(8 / 5 : ℝ)) := by
    rw [sq, ← Real.rpow_add hP0]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  · rw [e1, ← Real.rpow_add hP0]; norm_num
  · have e2 : P ^ (1 / 5 : ℝ) = P ^ (-(9 / 5 : ℝ)) * P * P := by
      calc P ^ (1 / 5 : ℝ) = P ^ (-(9 / 5 : ℝ) + 1 + 1) := by norm_num
        _ = P ^ (-(9 / 5 : ℝ)) * P ^ (1 : ℝ) * P ^ (1 : ℝ) := by
          rw [Real.rpow_add hP0, Real.rpow_add hP0]
        _ = _ := by rw [Real.rpow_one]
    have hab : P ^ (-(9 / 5 : ℝ)) ≤ P ^ (-(7 / 5 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have ha : 0 ≤ P ^ (-(9 / 5 : ℝ)) := Real.rpow_nonneg hP0.le _
    have hb : 0 ≤ P ^ (-(7 / 5 : ℝ)) := Real.rpow_nonneg hP0.le _
    rw [e2, div_le_iff₀ (by nlinarith)]
    have h1 : P ^ (-(9 / 5 : ℝ)) * P * P ≤ P ^ (-(7 / 5 : ℝ)) * P * P := by gcongr
    nlinarith [mul_nonneg (mul_nonneg hb hP0.le) (sub_nonneg.2 hP)]

private lemma eulLoc_rpow_facts_q {Q : ℝ} (hQ : 2 ≤ Q) :
    Q ^ (1 / 5 : ℝ) / (Q - 1) ≤ 2 * Q ^ (-(4 / 5 : ℝ)) ∧
      Q ^ (-(9 / 10 : ℝ)) * Q ^ (1 / 10 : ℝ) = Q ^ (-(4 / 5 : ℝ)) := by
  have hQ0 : 0 < Q := by linarith
  refine ⟨?_, ?_⟩
  · have e : Q ^ (1 / 5 : ℝ) = Q ^ (-(4 / 5 : ℝ)) * Q := by
      calc Q ^ (1 / 5 : ℝ) = Q ^ (-(4 / 5 : ℝ) + 1) := by norm_num
        _ = Q ^ (-(4 / 5 : ℝ)) * Q ^ (1 : ℝ) := by rw [Real.rpow_add hQ0]
        _ = _ := by rw [Real.rpow_one]
    have hb : 0 ≤ Q ^ (-(4 / 5 : ℝ)) := Real.rpow_nonneg hQ0.le _
    rw [e, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hb (sub_nonneg.2 hQ)]
  · rw [← Real.rpow_add hQ0]; norm_num

/-! ## Pointwise complex estimates -/

private lemma eulLoc_one_sub_ge {y : ℂ} {δ : ℝ} (hy : ‖y‖ ≤ δ) (hδ : δ ≤ 2 / 3) :
    1 / 3 ≤ ‖1 - y‖ := by
  have := norm_sub_norm_le (1 : ℂ) y
  rw [norm_one] at this; linarith

private lemma eulLoc_zl_pt {y : ℂ} {δ : ℝ} (hy : ‖y‖ ≤ δ) (hδ : δ ≤ 2 / 3) :
    ‖(1 - y)⁻¹ - (1 + y)‖ ≤ 3 * δ ^ 2 := by
  have h1 := eulLoc_one_sub_ge hy hδ
  have hne : (1 - y) ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; norm_num at h1
  have hid : (1 - y)⁻¹ - (1 + y) = y ^ 2 / (1 - y) := by
    field_simp; ring
  rw [hid, norm_div, norm_pow, div_le_iff₀ (by linarith)]
  have : ‖y‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
  nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.2 h1)]

private lemma eulLoc_mul_pt {X Y L M : ℂ} {δ c1 c2 k1 k2 : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2)
    (hX : ‖X - (1 + L)‖ ≤ c1 * δ ^ 2) (hL : ‖L‖ ≤ k1 * δ)
    (hY : ‖Y - (1 + M)‖ ≤ c2 * δ ^ 2) (hM : ‖M‖ ≤ k2 * δ) :
    ‖X * Y - (1 + (L + M))‖ ≤ (k1 * k2 + (1 + k1) * c2 + c1 * (1 + k2 + c2)) * δ ^ 2 := by
  have hid : X * Y - (1 + (L + M)) = L * M + (1 + L) * (Y - (1 + M)) +
      (X - (1 + L)) * (1 + M + (Y - (1 + M))) := by ring
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have hk1δ : k1 * δ ≤ k1 := by nlinarith
  have hk2δ : k2 * δ ≤ k2 := by nlinarith
  have hc2δ : c2 * δ ^ 2 ≤ c2 := by nlinarith
  have e1 : ‖L * M‖ ≤ k1 * k2 * δ ^ 2 := by
    rw [norm_mul]
    calc ‖L‖ * ‖M‖ ≤ (k1 * δ) * (k2 * δ) := mul_le_mul hL hM (norm_nonneg _) (by positivity)
      _ = k1 * k2 * δ ^ 2 := by ring
  have n1 : ‖1 + L‖ ≤ 1 + k1 := by
    calc ‖1 + L‖ ≤ ‖(1 : ℂ)‖ + ‖L‖ := norm_add_le _ _
      _ ≤ 1 + k1 := by rw [norm_one]; linarith
  have n2 : ‖1 + M + (Y - (1 + M))‖ ≤ 1 + k2 + c2 := by
    calc _ ≤ ‖1 + M‖ + ‖Y - (1 + M)‖ := norm_add_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖M‖) + ‖Y - (1 + M)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 1 + k2 + c2 := by rw [norm_one]; linarith
  have e2 : ‖(1 + L) * (Y - (1 + M))‖ ≤ (1 + k1) * c2 * δ ^ 2 := by
    rw [norm_mul, mul_assoc]; exact mul_le_mul n1 hY (norm_nonneg _) (by positivity)
  have e3 : ‖(X - (1 + L)) * (1 + M + (Y - (1 + M)))‖ ≤ c1 * (1 + k2 + c2) * δ ^ 2 := by
    rw [norm_mul]
    calc _ ≤ (c1 * δ ^ 2) * (1 + k2 + c2) := mul_le_mul hX n2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [hid]
  calc _ ≤ ‖L * M + (1 + L) * (Y - (1 + M))‖ + ‖(X - (1 + L)) * (1 + M + (Y - (1 + M)))‖ :=
        norm_add_le _ _
    _ ≤ ‖L * M‖ + ‖(1 + L) * (Y - (1 + M))‖ + ‖(X - (1 + L)) * (1 + M + (Y - (1 + M)))‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ k1 * k2 * δ ^ 2 + (1 + k1) * c2 * δ ^ 2 + c1 * (1 + k2 + c2) * δ ^ 2 := by linarith
    _ = _ := by ring

private lemma eulLoc_div_sub_one {E Z : ℂ} {m B : ℝ} (hm : 0 < m) (hZ : m ≤ ‖Z‖)
    (hEZ : ‖E - Z‖ ≤ B) : ‖E / Z - 1‖ ≤ B / m := by
  have hZ0 : Z ≠ 0 := by intro h; rw [h, norm_zero] at hZ; linarith
  rw [show E / Z - 1 = (E - Z) / Z by field_simp, norm_div]
  exact div_le_div₀ (le_trans (norm_nonneg _) hEZ) hEZ hm hZ

private lemma eulLoc_cpow_mul {p : ℕ} (hp : p ≠ 0) {a b c : ℂ} (h : a + b = c) :
    (p : ℂ) ^ a * (p : ℂ) ^ b = (p : ℂ) ^ c := by
  rw [← cpow_add _ _ (by exact_mod_cast hp), h]

/-- The bound for E_p − Z_p once it is written as R_F − rR_F + r/(p(p−1)) − R_Z. -/
private lemma eulLoc_EZ_bound {P : ℝ} (hP : 2 ≤ P) {RF RZ r Pc : ℂ} {cF cZ : ℝ}
    (hcF : 0 ≤ cF) (hcZ : 0 ≤ cZ) (hRF : ‖RF‖ ≤ cF * (P ^ (-(4 / 5 : ℝ))) ^ 2)
    (hRZ : ‖RZ‖ ≤ cZ * (P ^ (-(4 / 5 : ℝ))) ^ 2) (hr : ‖r‖ ≤ P ^ (1 / 5 : ℝ))
    (hPc : ‖Pc‖ = P) (hPc1 : P - 1 ≤ ‖Pc - 1‖) :
    ‖RF - r * RF + r / (Pc * (Pc - 1)) - RZ‖ ≤ (2 * cF + cZ + 2) * P ^ (-(7 / 5 : ℝ)) := by
  obtain ⟨f1, f2, f3⟩ := eulLoc_rpow_facts hP
  have hP0 : 0 < P := by linarith
  have t1 : ‖r * RF‖ ≤ cF * P ^ (-(7 / 5 : ℝ)) := by
    rw [norm_mul]
    calc ‖r‖ * ‖RF‖ ≤ P ^ (1 / 5 : ℝ) * (cF * (P ^ (-(4 / 5 : ℝ))) ^ 2) :=
          mul_le_mul hr hRF (norm_nonneg _) (Real.rpow_nonneg hP0.le _)
      _ = cF * (P ^ (1 / 5 : ℝ) * (P ^ (-(4 / 5 : ℝ))) ^ 2) := by ring
      _ = _ := by rw [f2]
  have t2 : ‖r / (Pc * (Pc - 1))‖ ≤ 2 * P ^ (-(7 / 5 : ℝ)) := by
    rw [norm_div, norm_mul, hPc]
    refine le_trans ?_ f3
    exact div_le_div₀ (Real.rpow_nonneg hP0.le _) hr (by nlinarith)
      (mul_le_mul_of_nonneg_left hPc1 hP0.le)
  have t3 : ‖RF‖ ≤ cF * P ^ (-(7 / 5 : ℝ)) := hRF.trans (mul_le_mul_of_nonneg_left f1 hcF)
  have t4 : ‖RZ‖ ≤ cZ * P ^ (-(7 / 5 : ℝ)) := hRZ.trans (mul_le_mul_of_nonneg_left f1 hcZ)
  have a1 := norm_sub_le (RF - r * RF + r / (Pc * (Pc - 1))) RZ
  have a2 := norm_add_le (RF - r * RF) (r / (Pc * (Pc - 1)))
  have a3 := norm_sub_le RF (r * RF)
  calc _ ≤ cF * P ^ (-(7 / 5 : ℝ)) + cF * P ^ (-(7 / 5 : ℝ)) + 2 * P ^ (-(7 / 5 : ℝ)) +
        cZ * P ^ (-(7 / 5 : ℝ)) := by linarith
    _ = _ := by ring

/-- The bound for E_q − 1 = q^{x−w}/(q−1) − q^{−1−w} f(q). -/
private lemma eulLoc_Eq_bound {Q : ℝ} (hQ : 2 ≤ Q) {Qc r v fq : ℂ} {n : ℝ}
    (hQc1 : Q - 1 ≤ ‖Qc - 1‖) (hr : ‖r‖ ≤ Q ^ (1 / 5 : ℝ)) (hv : ‖v‖ ≤ Q ^ (-(9 / 10 : ℝ)))
    (hf : ‖fq‖ ≤ n * Q ^ (1 / 10 : ℝ)) :
    ‖r / (Qc - 1) - v * fq‖ ≤ (2 + n) * Q ^ (-(4 / 5 : ℝ)) := by
  obtain ⟨g1, g2⟩ := eulLoc_rpow_facts_q hQ
  have hQ0 : 0 < Q := by linarith
  have t1 : ‖r / (Qc - 1)‖ ≤ 2 * Q ^ (-(4 / 5 : ℝ)) := by
    rw [norm_div]
    exact le_trans (div_le_div₀ (Real.rpow_nonneg hQ0.le _) hr (by linarith) hQc1) g1
  have t2 : ‖v * fq‖ ≤ n * Q ^ (-(4 / 5 : ℝ)) := by
    rw [norm_mul]
    calc ‖v‖ * ‖fq‖ ≤ Q ^ (-(9 / 10 : ℝ)) * (n * Q ^ (1 / 10 : ℝ)) :=
          mul_le_mul hv hf (norm_nonneg _) (Real.rpow_nonneg hQ0.le _)
      _ = n * (Q ^ (-(9 / 10 : ℝ)) * Q ^ (1 / 10 : ℝ)) := by ring
      _ = _ := by rw [g2]
  calc _ ≤ ‖r / (Qc - 1)‖ + ‖v * fq‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

/-! ## The algebraic identities E_p − Z_p = R_F − rR_F + r/(p(p−1)) − R_Z -/

private lemma eulLoc_alg1 {P r u y1 y2 y3 y4 y6 y7 F Z : ℂ} (hP : P ≠ 0) (hP1 : P - 1 ≠ 0)
    (h3 : r * P⁻¹ = y3) (h4 : r * u = y4) (h6 : r * y1 = y6) (h7 : r * y2 = y7) :
    F * (1 - r) + r * (P / (P - 1)) - Z =
      (F - (1 + (-u + y1 + y2))) - r * (F - (1 + (-u + y1 + y2))) + r / (P * (P - 1)) -
        (Z - (1 + (y1 + y2 + y3 + y4 + (-u + -y6 + -y7)))) := by
  subst h3 h4 h6 h7
  field_simp
  ring

private lemma eulLoc_alg2 {P r u v y1 y2 y5 y3 y4 yw y6 y7 y8 F Z : ℂ} (hP : P ≠ 0)
    (hP1 : P - 1 ≠ 0) (h3 : r * P⁻¹ = y3) (h4 : r * u = y4) (hw : r * v = yw)
    (h6 : r * y1 = y6) (h7 : r * y2 = y7) (h8 : r * y5 = y8) :
    F * (1 - r) + r * (P / (P - 1)) - Z =
      (F - (1 + (-u + -v + y1 + y2 + y5))) - r * (F - (1 + (-u + -v + y1 + y2 + y5))) +
          r / (P * (P - 1)) -
        (Z - (1 + (y1 + y2 + y5 + y3 + y4 + yw + (-u + -v + -y6 + -y7 + -y8)))) := by
  subst h3 h4 hw h6 h7 h8
  field_simp
  ring

/-! ## Uniform first-order expansions over a parameter set -/

/-- A parameter point (p, s, w, w', α, β, γ). -/
private structure EulLocPt where
  p : ℕ
  s : ℂ
  w : ℂ
  w' : ℂ
  α : ℂ
  β : ℂ
  γ : ℂ

/-- The scale δ = p^{−4/5}. -/
private noncomputable def eulLoc_δ (x : EulLocPt) : ℝ := (x.p : ℝ) ^ (-(4 / 5 : ℝ))

private lemma eulLoc_δ_nonneg (x : EulLocPt) : 0 ≤ eulLoc_δ x := Real.rpow_nonneg (by positivity) _

private lemma eulLoc_δ_le {x : EulLocPt} (hp : 2 ≤ x.p) : eulLoc_δ x ≤ 2 / 3 :=
  eulLoc_delta_le (by exact_mod_cast hp)

/-- X = 1 + L + O(δ²) with |L| = O(δ), uniformly on S. -/
private def EulLocNear (S : Set EulLocPt) (X L : EulLocPt → ℂ) : Prop :=
  ∃ c k : ℝ, 0 ≤ c ∧ 0 ≤ k ∧
    ∀ x ∈ S, ‖X x - (1 + L x)‖ ≤ c * eulLoc_δ x ^ 2 ∧ ‖L x‖ ≤ k * eulLoc_δ x

/-- |X| is bounded below by a positive constant on S. -/
private def EulLocGe (S : Set EulLocPt) (X : EulLocPt → ℂ) : Prop :=
  ∃ m : ℝ, 0 < m ∧ ∀ x ∈ S, m ≤ ‖X x‖

private lemma eulLoc_y_le {S : Set EulLocPt} (hS : ∀ x ∈ S, 2 ≤ x.p) {z : EulLocPt → ℂ}
    (hz : ∀ x ∈ S, 4 / 5 ≤ (z x).re) : ∀ x ∈ S, ‖(x.p : ℂ) ^ (-(z x))‖ ≤ eulLoc_δ x := by
  intro x hx
  apply eulLoc_norm_cpow_le (hS x hx)
  rw [neg_re]; linarith [hz x hx]

private lemma eulLoc_near_zl {S : Set EulLocPt} (hS : ∀ x ∈ S, 2 ≤ x.p) {z : EulLocPt → ℂ}
    (hz : ∀ x ∈ S, 4 / 5 ≤ (z x).re) :
    EulLocNear S (fun x => zlocEu x.p (z x)) (fun x => (x.p : ℂ) ^ (-(z x))) :=
  ⟨3, 1, by norm_num, by norm_num, fun x hx =>
    ⟨eulLoc_zl_pt (eulLoc_y_le hS hz x hx) (eulLoc_δ_le (hS x hx)),
      by rw [one_mul]; exact eulLoc_y_le hS hz x hx⟩⟩

private lemma eulLoc_near_one_sub {S : Set EulLocPt} (hS : ∀ x ∈ S, 2 ≤ x.p)
    {z : EulLocPt → ℂ} (hz : ∀ x ∈ S, 4 / 5 ≤ (z x).re) :
    EulLocNear S (fun x => 1 - (x.p : ℂ) ^ (-(z x))) (fun x => -((x.p : ℂ) ^ (-(z x)))) :=
  ⟨0, 1, le_refl _, by norm_num, fun x hx =>
    ⟨by rw [show (1 : ℂ) - (x.p : ℂ) ^ (-(z x)) - (1 + -((x.p : ℂ) ^ (-(z x)))) = 0 by ring];
        simp,
      by rw [one_mul, norm_neg]; exact eulLoc_y_le hS hz x hx⟩⟩

private lemma eulLoc_near_mul {S : Set EulLocPt} (hS : ∀ x ∈ S, 2 ≤ x.p)
    {X Y L M : EulLocPt → ℂ} (hX : EulLocNear S X L) (hY : EulLocNear S Y M) :
    EulLocNear S (fun x => X x * Y x) (fun x => L x + M x) := by
  obtain ⟨c1, k1, hc1, hk1, h1⟩ := hX
  obtain ⟨c2, k2, hc2, hk2, h2⟩ := hY
  refine ⟨k1 * k2 + (1 + k1) * c2 + c1 * (1 + k2 + c2), k1 + k2, by positivity, by positivity,
    fun x hx => ?_⟩
  obtain ⟨hX1, hL1⟩ := h1 x hx
  obtain ⟨hY1, hM1⟩ := h2 x hx
  have hδ1 : eulLoc_δ x ≤ 1 := (eulLoc_δ_le (hS x hx)).trans (by norm_num)
  exact ⟨eulLoc_mul_pt (eulLoc_δ_nonneg x) hδ1 hc1 hc2 hk1 hk2 hX1 hL1 hY1 hM1,
    (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add hL1 hM1)⟩

private lemma eulLoc_ge_zl {S : Set EulLocPt} (hS : ∀ x ∈ S, 2 ≤ x.p) {z : EulLocPt → ℂ}
    (hz : ∀ x ∈ S, 4 / 5 ≤ (z x).re) : EulLocGe S (fun x => zlocEu x.p (z x)) := by
  refine ⟨1 / 3, by norm_num, fun x hx => ?_⟩
  have hy := eulLoc_y_le hS hz x hx
  have hδ := eulLoc_δ_le (hS x hx)
  have h1 := eulLoc_one_sub_ge hy hδ
  have h2 : ‖1 - (x.p : ℂ) ^ (-(z x))‖ ≤ 3 := by
    have := norm_sub_le (1 : ℂ) ((x.p : ℂ) ^ (-(z x)))
    rw [norm_one] at this; linarith
  show 1 / 3 ≤ ‖(1 - (x.p : ℂ) ^ (-(z x)))⁻¹‖
  rw [norm_inv, one_div, inv_le_inv₀ (by norm_num) (by linarith)]
  exact h2

private lemma eulLoc_ge_one_sub {S : Set EulLocPt} (hS : ∀ x ∈ S, 2 ≤ x.p)
    {z : EulLocPt → ℂ} (hz : ∀ x ∈ S, 4 / 5 ≤ (z x).re) :
    EulLocGe S (fun x => 1 - (x.p : ℂ) ^ (-(z x))) :=
  ⟨1 / 3, by norm_num, fun x hx => eulLoc_one_sub_ge (eulLoc_y_le hS hz x hx)
    (eulLoc_δ_le (hS x hx))⟩

private lemma eulLoc_ge_mul {S : Set EulLocPt} {X Y : EulLocPt → ℂ} (hX : EulLocGe S X)
    (hY : EulLocGe S Y) : EulLocGe S (fun x => X x * Y x) := by
  obtain ⟨m1, hm1, h1⟩ := hX
  obtain ⟨m2, hm2, h2⟩ := hY
  exact ⟨m1 * m2, mul_pos hm1 hm2, fun x hx => by
    rw [norm_mul]; exact mul_le_mul (h1 x hx) (h2 x hx) hm2.le (norm_nonneg _)⟩

/-! ## The region ℛ: every zeta argument has real part ≥ 4/5 -/

private lemma eulLoc_re1 {s w α β : ℂ} (h : InR1Eu s w α β) :
    4 / 5 ≤ (s + α).re ∧ 4 / 5 ≤ (s + β).re ∧ 4 / 5 ≤ (1 + w - (s - 1)).re ∧
      4 / 5 ≤ (1 + w).re ∧ 4 / 5 ≤ s.re ∧ 4 / 5 ≤ (1 + w + α).re ∧ 4 / 5 ≤ (1 + w + β).re := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [abs_le] at h4 h5
  simp only [add_re, sub_re, one_re] at *
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith⟩

private lemma eulLoc_re2 {s w w' α β γ : ℂ} (h : InR2Eu s w w' α β γ) :
    4 / 5 ≤ (s + γ).re ∧ 4 / 5 ≤ (s + w').re ∧ 4 / 5 ≤ (1 + w + w').re ∧
      4 / 5 ≤ (1 + w + γ).re := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7⟩ := h
  rw [abs_le] at h7
  simp only [add_re, one_re] at *
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private def eulLoc_S1 : Set EulLocPt := {x | x.p.Prime ∧ InR1Eu x.s x.w x.α x.β}

private def eulLoc_S2 : Set EulLocPt := {x | x.p.Prime ∧ InR2Eu x.s x.w x.w' x.α x.β x.γ}

private lemma eulLoc_S1_two : ∀ x ∈ eulLoc_S1, 2 ≤ x.p := fun _ hx => hx.1.two_le

private lemma eulLoc_S2_two : ∀ x ∈ eulLoc_S2, 2 ≤ x.p := fun _ hx => hx.1.two_le

/-! ## ν = 1: f_p, Z_p -/

private lemma eulLoc_near_fp1 : EulLocNear eulLoc_S1 (fun x => fp1Eu x.p x.s x.α x.β)
    (fun x => -((x.p : ℂ) ^ (-x.s)) + (x.p : ℂ) ^ (-(x.s + x.α)) +
      (x.p : ℂ) ^ (-(x.s + x.β))) := by
  have h := eulLoc_near_mul eulLoc_S1_two
    (eulLoc_near_mul eulLoc_S1_two
      (eulLoc_near_one_sub eulLoc_S1_two (z := fun x => x.s)
        fun x hx => (eulLoc_re1 hx.2).2.2.2.2.1)
      (eulLoc_near_zl eulLoc_S1_two (z := fun x => x.s + x.α)
        fun x hx => (eulLoc_re1 hx.2).1))
    (eulLoc_near_zl eulLoc_S1_two (z := fun x => x.s + x.β)
      fun x hx => (eulLoc_re1 hx.2).2.1)
  exact h

private lemma eulLoc_near_Zp1 : EulLocNear eulLoc_S1 (fun x => Zp1Eu x.p x.s x.w x.α x.β)
    (fun x => (x.p : ℂ) ^ (-(x.s + x.α)) + (x.p : ℂ) ^ (-(x.s + x.β)) +
      (x.p : ℂ) ^ (-(1 + x.w - (x.s - 1))) + (x.p : ℂ) ^ (-(1 + x.w)) +
      (-((x.p : ℂ) ^ (-x.s)) + -((x.p : ℂ) ^ (-(1 + x.w + x.α))) +
        -((x.p : ℂ) ^ (-(1 + x.w + x.β))))) := by
  have hS := eulLoc_S1_two
  have h := eulLoc_near_mul hS
    (eulLoc_near_mul hS
      (eulLoc_near_mul hS
        (eulLoc_near_mul hS
          (eulLoc_near_zl hS (z := fun x => x.s + x.α) fun x hx => (eulLoc_re1 hx.2).1)
          (eulLoc_near_zl hS (z := fun x => x.s + x.β) fun x hx => (eulLoc_re1 hx.2).2.1))
        (eulLoc_near_zl hS (z := fun x => 1 + x.w - (x.s - 1))
          fun x hx => (eulLoc_re1 hx.2).2.2.1))
      (eulLoc_near_zl hS (z := fun x => 1 + x.w) fun x hx => (eulLoc_re1 hx.2).2.2.2.1))
    (eulLoc_near_mul hS
      (eulLoc_near_mul hS
        (eulLoc_near_one_sub hS (z := fun x => x.s) fun x hx => (eulLoc_re1 hx.2).2.2.2.2.1)
        (eulLoc_near_one_sub hS (z := fun x => 1 + x.w + x.α)
          fun x hx => (eulLoc_re1 hx.2).2.2.2.2.2.1))
      (eulLoc_near_one_sub hS (z := fun x => 1 + x.w + x.β)
        fun x hx => (eulLoc_re1 hx.2).2.2.2.2.2.2))
  exact h

private lemma eulLoc_ge_Zp1 : EulLocGe eulLoc_S1 (fun x => Zp1Eu x.p x.s x.w x.α x.β) := by
  have hS := eulLoc_S1_two
  have h := eulLoc_ge_mul
    (eulLoc_ge_mul
      (eulLoc_ge_mul
        (eulLoc_ge_mul
          (eulLoc_ge_zl hS (z := fun x => x.s + x.α) fun x hx => (eulLoc_re1 hx.2).1)
          (eulLoc_ge_zl hS (z := fun x => x.s + x.β) fun x hx => (eulLoc_re1 hx.2).2.1))
        (eulLoc_ge_zl hS (z := fun x => 1 + x.w - (x.s - 1))
          fun x hx => (eulLoc_re1 hx.2).2.2.1))
      (eulLoc_ge_zl hS (z := fun x => 1 + x.w) fun x hx => (eulLoc_re1 hx.2).2.2.2.1))
    (eulLoc_ge_mul
      (eulLoc_ge_mul
        (eulLoc_ge_one_sub hS (z := fun x => x.s) fun x hx => (eulLoc_re1 hx.2).2.2.2.2.1)
        (eulLoc_ge_one_sub hS (z := fun x => 1 + x.w + x.α)
          fun x hx => (eulLoc_re1 hx.2).2.2.2.2.2.1))
      (eulLoc_ge_one_sub hS (z := fun x => 1 + x.w + x.β)
        fun x hx => (eulLoc_re1 hx.2).2.2.2.2.2.2))
  exact h

/-! ## ν = 2: f_p, Z_p -/

private lemma eulLoc_near_fp2 : EulLocNear eulLoc_S2 (fun x => fp2Eu x.p x.s x.w' x.α x.β x.γ)
    (fun x => -((x.p : ℂ) ^ (-x.s)) + -((x.p : ℂ) ^ (-(x.s + x.w'))) +
      (x.p : ℂ) ^ (-(x.s + x.α)) + (x.p : ℂ) ^ (-(x.s + x.β)) +
      (x.p : ℂ) ^ (-(x.s + x.γ))) := by
  have hS := eulLoc_S2_two
  have h := eulLoc_near_mul hS
    (eulLoc_near_mul hS
      (eulLoc_near_mul hS
        (eulLoc_near_mul hS
          (eulLoc_near_one_sub hS (z := fun x => x.s)
            fun x hx => (eulLoc_re1 hx.2.1).2.2.2.2.1)
          (eulLoc_near_one_sub hS (z := fun x => x.s + x.w')
            fun x hx => (eulLoc_re2 hx.2).2.1))
        (eulLoc_near_zl hS (z := fun x => x.s + x.α) fun x hx => (eulLoc_re1 hx.2.1).1))
      (eulLoc_near_zl hS (z := fun x => x.s + x.β) fun x hx => (eulLoc_re1 hx.2.1).2.1))
    (eulLoc_near_zl hS (z := fun x => x.s + x.γ) fun x hx => (eulLoc_re2 hx.2).1)
  exact h

private lemma eulLoc_near_Zp2 :
    EulLocNear eulLoc_S2 (fun x => Zp2Eu x.p x.s x.w x.w' x.α x.β x.γ)
    (fun x => (x.p : ℂ) ^ (-(x.s + x.α)) + (x.p : ℂ) ^ (-(x.s + x.β)) +
      (x.p : ℂ) ^ (-(x.s + x.γ)) + (x.p : ℂ) ^ (-(1 + x.w - (x.s - 1))) +
      (x.p : ℂ) ^ (-(1 + x.w)) + (x.p : ℂ) ^ (-(1 + x.w + x.w')) +
      (-((x.p : ℂ) ^ (-x.s)) + -((x.p : ℂ) ^ (-(x.s + x.w'))) +
        -((x.p : ℂ) ^ (-(1 + x.w + x.α))) + -((x.p : ℂ) ^ (-(1 + x.w + x.β))) +
        -((x.p : ℂ) ^ (-(1 + x.w + x.γ))))) := by
  have hS := eulLoc_S2_two
  have h := eulLoc_near_mul hS
    (eulLoc_near_mul hS
      (eulLoc_near_mul hS
        (eulLoc_near_mul hS
          (eulLoc_near_mul hS
            (eulLoc_near_mul hS
              (eulLoc_near_zl hS (z := fun x => x.s + x.α)
                fun x hx => (eulLoc_re1 hx.2.1).1)
              (eulLoc_near_zl hS (z := fun x => x.s + x.β)
                fun x hx => (eulLoc_re1 hx.2.1).2.1))
            (eulLoc_near_zl hS (z := fun x => x.s + x.γ) fun x hx => (eulLoc_re2 hx.2).1))
          (eulLoc_near_zl hS (z := fun x => 1 + x.w - (x.s - 1))
            fun x hx => (eulLoc_re1 hx.2.1).2.2.1))
        (eulLoc_near_zl hS (z := fun x => 1 + x.w) fun x hx => (eulLoc_re1 hx.2.1).2.2.2.1))
      (eulLoc_near_zl hS (z := fun x => 1 + x.w + x.w') fun x hx => (eulLoc_re2 hx.2).2.2.1))
    (eulLoc_near_mul hS
      (eulLoc_near_mul hS
        (eulLoc_near_mul hS
          (eulLoc_near_mul hS
            (eulLoc_near_one_sub hS (z := fun x => x.s)
              fun x hx => (eulLoc_re1 hx.2.1).2.2.2.2.1)
            (eulLoc_near_one_sub hS (z := fun x => x.s + x.w')
              fun x hx => (eulLoc_re2 hx.2).2.1))
          (eulLoc_near_one_sub hS (z := fun x => 1 + x.w + x.α)
            fun x hx => (eulLoc_re1 hx.2.1).2.2.2.2.2.1))
        (eulLoc_near_one_sub hS (z := fun x => 1 + x.w + x.β)
          fun x hx => (eulLoc_re1 hx.2.1).2.2.2.2.2.2))
      (eulLoc_near_one_sub hS (z := fun x => 1 + x.w + x.γ)
        fun x hx => (eulLoc_re2 hx.2).2.2.2))
  exact h

private lemma eulLoc_ge_Zp2 :
    EulLocGe eulLoc_S2 (fun x => Zp2Eu x.p x.s x.w x.w' x.α x.β x.γ) := by
  have hS := eulLoc_S2_two
  have h := eulLoc_ge_mul
    (eulLoc_ge_mul
      (eulLoc_ge_mul
        (eulLoc_ge_mul
          (eulLoc_ge_mul
            (eulLoc_ge_mul
              (eulLoc_ge_zl hS (z := fun x => x.s + x.α) fun x hx => (eulLoc_re1 hx.2.1).1)
              (eulLoc_ge_zl hS (z := fun x => x.s + x.β)
                fun x hx => (eulLoc_re1 hx.2.1).2.1))
            (eulLoc_ge_zl hS (z := fun x => x.s + x.γ) fun x hx => (eulLoc_re2 hx.2).1))
          (eulLoc_ge_zl hS (z := fun x => 1 + x.w - (x.s - 1))
            fun x hx => (eulLoc_re1 hx.2.1).2.2.1))
        (eulLoc_ge_zl hS (z := fun x => 1 + x.w) fun x hx => (eulLoc_re1 hx.2.1).2.2.2.1))
      (eulLoc_ge_zl hS (z := fun x => 1 + x.w + x.w') fun x hx => (eulLoc_re2 hx.2).2.2.1))
    (eulLoc_ge_mul
      (eulLoc_ge_mul
        (eulLoc_ge_mul
          (eulLoc_ge_mul
            (eulLoc_ge_one_sub hS (z := fun x => x.s)
              fun x hx => (eulLoc_re1 hx.2.1).2.2.2.2.1)
            (eulLoc_ge_one_sub hS (z := fun x => x.s + x.w')
              fun x hx => (eulLoc_re2 hx.2).2.1))
          (eulLoc_ge_one_sub hS (z := fun x => 1 + x.w + x.α)
            fun x hx => (eulLoc_re1 hx.2.1).2.2.2.2.2.1))
        (eulLoc_ge_one_sub hS (z := fun x => 1 + x.w + x.β)
          fun x hx => (eulLoc_re1 hx.2.1).2.2.2.2.2.2))
      (eulLoc_ge_one_sub hS (z := fun x => 1 + x.w + x.γ)
        fun x hx => (eulLoc_re2 hx.2).2.2.2))
  exact h

/-! ## Facts about p as a complex number -/

private lemma eulLoc_natCast_facts {p : ℕ} (hp : 2 ≤ p) :
    (p : ℂ) ≠ 0 ∧ (p : ℂ) - 1 ≠ 0 ∧ ‖(p : ℂ)‖ = (p : ℝ) ∧ (p : ℝ) - 1 ≤ ‖(p : ℂ) - 1‖ := by
  have h1 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have h2 : (p : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (by omega : p ≠ 1)
  have h3 : ‖(p : ℂ)‖ = (p : ℝ) := Complex.norm_natCast p
  refine ⟨h1, h2, h3, ?_⟩
  have := norm_sub_norm_le (p : ℂ) 1
  rw [h3, norm_one] at this; exact this

/-! ## The bounds of prop:euler (lines 1222-1254) -/

/-- |Z_p| is bounded below on ℛ, uniformly in the prime p (ν = 1, line 1249). -/
theorem exists_norm_Zp1Eu_ge : ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime → ∀ s w α β : ℂ,
    InR1Eu s w α β → c ≤ ‖Zp1Eu p s w α β‖ := by
  obtain ⟨m, hm, h⟩ := eulLoc_ge_Zp1
  exact ⟨m, hm, fun p hp s w α β hR => h ⟨p, s, w, 0, α, β, 0⟩ ⟨hp, hR⟩⟩

/-- |Z_p| is bounded below on ℛ, uniformly in the prime p (ν = 2, line 1249). -/
theorem exists_norm_Zp2Eu_ge : ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime → ∀ s w w' α β γ : ℂ,
    InR2Eu s w w' α β γ → c ≤ ‖Zp2Eu p s w w' α β γ‖ := by
  obtain ⟨m, hm, h⟩ := eulLoc_ge_Zp2
  exact ⟨m, hm, fun p hp s w w' α β γ hR => h ⟨p, s, w, w', α, β, γ⟩ ⟨hp, hR⟩⟩

/-- Z_p ≠ 0 on ℛ (ν = 1). -/
theorem Zp1Eu_ne_zero {p : ℕ} (hp : p.Prime) {s w α β : ℂ} (hR : InR1Eu s w α β) :
    Zp1Eu p s w α β ≠ 0 := by
  obtain ⟨c, hc, h⟩ := exists_norm_Zp1Eu_ge
  intro h0
  have := h p hp s w α β hR
  rw [h0, norm_zero] at this; linarith

/-- Z_p ≠ 0 on ℛ (ν = 2). -/
theorem Zp2Eu_ne_zero {p : ℕ} (hp : p.Prime) {s w w' α β γ : ℂ} (hR : InR2Eu s w w' α β γ) :
    Zp2Eu p s w w' α β γ ≠ 0 := by
  obtain ⟨c, hc, h⟩ := exists_norm_Zp2Eu_ge
  intro h0
  have := h p hp s w w' α β γ hR
  rw [h0, norm_zero] at this; linarith

/-- A_p = 1 + O(p^{−7/5}) uniformly on ℛ (ν = 1, lines 1250-1251). -/
theorem exists_norm_Ap1Eu_sub_one_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, p.Prime → ∀ s w α β : ℂ,
    InR1Eu s w α β → ‖Ap1Eu p s w α β - 1‖ ≤ C * (p : ℝ) ^ (-(7 / 5 : ℝ)) := by
  obtain ⟨cF, _, hcF, _, hF⟩ := eulLoc_near_fp1
  obtain ⟨cZ, _, hcZ, _, hZ⟩ := eulLoc_near_Zp1
  obtain ⟨m, hm, hZm⟩ := eulLoc_ge_Zp1
  refine ⟨(2 * cF + cZ + 2) / m, by positivity, fun p hp s w α β hR => ?_⟩
  have hx : (⟨p, s, w, 0, α, β, 0⟩ : EulLocPt) ∈ eulLoc_S1 := ⟨hp, hR⟩
  have hF1 := (hF _ hx).1
  have hZ1 := (hZ _ hx).1
  have hZm1 := hZm _ hx
  simp only [eulLoc_δ] at hF1 hZ1 hZm1
  have hp2 := hp.two_le
  obtain ⟨hP0, hP1, hPc, hPc1⟩ := eulLoc_natCast_facts hp2
  have hp0 : p ≠ 0 := by omega
  have h3 : (p : ℂ) ^ (s - 1 - w) * (p : ℂ)⁻¹ = (p : ℂ) ^ (-(1 + w - (s - 1))) := by
    rw [← cpow_neg_one]; exact eulLoc_cpow_mul hp0 (by ring)
  have key := eulLoc_alg1 (F := fp1Eu p s α β) (Z := Zp1Eu p s w α β) hP0 hP1 h3
    (eulLoc_cpow_mul hp0 (a := s - 1 - w) (b := -s) (c := -(1 + w)) (by ring))
    (eulLoc_cpow_mul hp0 (a := s - 1 - w) (b := -(s + α)) (c := -(1 + w + α)) (by ring))
    (eulLoc_cpow_mul hp0 (a := s - 1 - w) (b := -(s + β)) (c := -(1 + w + β)) (by ring))
  have hr : ‖(p : ℂ) ^ (s - 1 - w)‖ ≤ (p : ℝ) ^ (1 / 5 : ℝ) := eulLoc_norm_cpow_le hp2 hR.2.2.1
  rw [div_mul_eq_mul_div]
  apply eulLoc_div_sub_one hm hZm1
  unfold EpEu
  rw [key]
  exact eulLoc_EZ_bound (by exact_mod_cast hp2) hcF hcZ hF1 hZ1 hr hPc hPc1

/-- A_p = 1 + O(p^{−7/5}) uniformly on ℛ (ν = 2, lines 1250-1251). -/
theorem exists_norm_Ap2Eu_sub_one_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, p.Prime → ∀ s w w' α β γ : ℂ,
    InR2Eu s w w' α β γ → ‖Ap2Eu p s w w' α β γ - 1‖ ≤ C * (p : ℝ) ^ (-(7 / 5 : ℝ)) := by
  obtain ⟨cF, _, hcF, _, hF⟩ := eulLoc_near_fp2
  obtain ⟨cZ, _, hcZ, _, hZ⟩ := eulLoc_near_Zp2
  obtain ⟨m, hm, hZm⟩ := eulLoc_ge_Zp2
  refine ⟨(2 * cF + cZ + 2) / m, by positivity, fun p hp s w w' α β γ hR => ?_⟩
  have hx : (⟨p, s, w, w', α, β, γ⟩ : EulLocPt) ∈ eulLoc_S2 := ⟨hp, hR⟩
  have hF1 := (hF _ hx).1
  have hZ1 := (hZ _ hx).1
  have hZm1 := hZm _ hx
  simp only [eulLoc_δ] at hF1 hZ1 hZm1
  have hp2 := hp.two_le
  obtain ⟨hP0, hP1, hPc, hPc1⟩ := eulLoc_natCast_facts hp2
  have hp0 : p ≠ 0 := by omega
  have h3 : (p : ℂ) ^ (s - 1 - w) * (p : ℂ)⁻¹ = (p : ℂ) ^ (-(1 + w - (s - 1))) := by
    rw [← cpow_neg_one]; exact eulLoc_cpow_mul hp0 (by ring)
  have key := eulLoc_alg2 (F := fp2Eu p s w' α β γ) (Z := Zp2Eu p s w w' α β γ) hP0 hP1 h3
    (eulLoc_cpow_mul hp0 (a := s - 1 - w) (b := -s) (c := -(1 + w)) (by ring))
    (eulLoc_cpow_mul hp0 (a := s - 1 - w) (b := -(s + w')) (c := -(1 + w + w')) (by ring))
    (eulLoc_cpow_mul hp0 (a := s - 1 - w) (b := -(s + α)) (c := -(1 + w + α)) (by ring))
    (eulLoc_cpow_mul hp0 (a := s - 1 - w) (b := -(s + β)) (c := -(1 + w + β)) (by ring))
    (eulLoc_cpow_mul hp0 (a := s - 1 - w) (b := -(s + γ)) (c := -(1 + w + γ)) (by ring))
  have hr : ‖(p : ℂ) ^ (s - 1 - w)‖ ≤ (p : ℝ) ^ (1 / 5 : ℝ) :=
    eulLoc_norm_cpow_le hp2 hR.1.2.2.1
  rw [div_mul_eq_mul_div]
  apply eulLoc_div_sub_one hm hZm1
  unfold EpEu
  rw [key]
  exact eulLoc_EZ_bound (by exact_mod_cast hp2) hcF hcZ hF1 hZ1 hr hPc hPc1

/-- |q^{−η}| ≤ q^{1/10} for |Re η| ≤ 1/10. -/
private lemma eulLoc_norm_cpow_neg_le {q : ℕ} (hq : 2 ≤ q) {η : ℂ} (h : |η.re| ≤ 1 / 10) :
    ‖(q : ℂ) ^ (-η)‖ ≤ (q : ℝ) ^ (1 / 10 : ℝ) := by
  apply eulLoc_norm_cpow_le hq
  rw [neg_re]; linarith [(abs_le.mp h).1]

private lemma eulLoc_one_le_rpow {q : ℕ} (hq : 2 ≤ q) : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 10 : ℝ) :=
  Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ q)) (by norm_num)

/-- The common last step for A_q: |E_q − Z_q| ≤ (2 + n + c + k) q^{−4/5}. -/
private lemma eulLoc_Aq_bound {Q δ : ℝ} (hQ : 2 ≤ Q) (hδ : δ = Q ^ (-(4 / 5 : ℝ)))
    {Qc r v fq Z L : ℂ} {n c k : ℝ} (hc : 0 ≤ c)
    (hQc1 : Q - 1 ≤ ‖Qc - 1‖) (hr : ‖r‖ ≤ Q ^ (1 / 5 : ℝ)) (hv : ‖v‖ ≤ Q ^ (-(9 / 10 : ℝ)))
    (hf : ‖fq‖ ≤ n * Q ^ (1 / 10 : ℝ)) (hZ : ‖Z - (1 + L)‖ ≤ c * δ ^ 2) (hL : ‖L‖ ≤ k * δ) :
    ‖1 + r / (Qc - 1) - v * fq - Z‖ ≤ (2 + n + c + k) * Q ^ (-(4 / 5 : ℝ)) := by
  have hE := eulLoc_Eq_bound hQ hQc1 hr hv hf
  have hδ0 : 0 ≤ δ := by rw [hδ]; exact Real.rpow_nonneg (by linarith) _
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact (eulLoc_delta_le hQ).trans (by norm_num)
  have hcδ : c * δ ^ 2 ≤ c * δ := mul_le_mul_of_nonneg_left (by nlinarith) hc
  rw [show 1 + r / (Qc - 1) - v * fq - Z = (r / (Qc - 1) - v * fq) - (Z - (1 + L)) - L by ring]
  have a1 := norm_sub_le (r / (Qc - 1) - v * fq - (Z - (1 + L))) L
  have a2 := norm_sub_le (r / (Qc - 1) - v * fq) (Z - (1 + L))
  rw [← hδ]
  calc _ ≤ (2 + n) * δ + c * δ + k * δ := by rw [← hδ] at hE; linarith
    _ = _ := by ring

/-- A_q = 1 + O(q^{−4/5}) uniformly on ℛ (ν = 1, lines 1253-1254). -/
theorem exists_norm_Aq1Eu_sub_one_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q.Prime → ∀ s w α β : ℂ,
    InR1Eu s w α β → ‖Aq1Eu q s w α β - 1‖ ≤ C * (q : ℝ) ^ (-(4 / 5 : ℝ)) := by
  obtain ⟨cZ, kZ, hcZ, hkZ, hZ⟩ := eulLoc_near_Zp1
  obtain ⟨m, hm, hZm⟩ := eulLoc_ge_Zp1
  refine ⟨(2 + 3 + cZ + kZ) / m, by positivity, fun q hq s w α β hR => ?_⟩
  have hx : (⟨q, s, w, 0, α, β, 0⟩ : EulLocPt) ∈ eulLoc_S1 := ⟨hq, hR⟩
  obtain ⟨hZ1, hL1⟩ := hZ _ hx
  have hZm1 := hZm _ hx
  simp only [eulLoc_δ] at hZ1 hL1 hZm1
  have hq2 := hq.two_le
  obtain ⟨-, -, -, hQc1⟩ := eulLoc_natCast_facts hq2
  have hr : ‖(q : ℂ) ^ (s - 1 - w)‖ ≤ (q : ℝ) ^ (1 / 5 : ℝ) := eulLoc_norm_cpow_le hq2 hR.2.2.1
  have hv : ‖(q : ℂ) ^ (-1 - w)‖ ≤ (q : ℝ) ^ (-(9 / 10 : ℝ)) := by
    apply eulLoc_norm_cpow_le hq2
    simp only [sub_re, neg_re, one_re]; linarith [hR.2.1]
  have hf : ‖fval1Eu q α β‖ ≤ 3 * (q : ℝ) ^ (1 / 10 : ℝ) := by
    have h1 := eulLoc_norm_cpow_neg_le hq2 hR.2.2.2.1
    have h2 := eulLoc_norm_cpow_neg_le hq2 hR.2.2.2.2
    have h0 := eulLoc_one_le_rpow hq2
    unfold fval1Eu
    have a1 := norm_sub_le ((q : ℂ) ^ (-α) + (q : ℂ) ^ (-β)) 1
    have a2 := norm_add_le ((q : ℂ) ^ (-α)) ((q : ℂ) ^ (-β))
    rw [norm_one] at a1
    linarith
  rw [div_mul_eq_mul_div]
  apply eulLoc_div_sub_one hm hZm1
  unfold EqEu
  exact eulLoc_Aq_bound (by exact_mod_cast hq2) rfl hcZ hQc1 hr hv hf hZ1 hL1

/-- A_q = 1 + O(q^{−4/5}) uniformly on ℛ (ν = 2, lines 1253-1254). -/
theorem exists_norm_Aq2Eu_sub_one_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, q.Prime → ∀ s w w' α β γ : ℂ,
    InR2Eu s w w' α β γ → ‖Aq2Eu q s w w' α β γ - 1‖ ≤ C * (q : ℝ) ^ (-(4 / 5 : ℝ)) := by
  obtain ⟨cZ, kZ, hcZ, hkZ, hZ⟩ := eulLoc_near_Zp2
  obtain ⟨m, hm, hZm⟩ := eulLoc_ge_Zp2
  refine ⟨(2 + 5 + cZ + kZ) / m, by positivity, fun q hq s w w' α β γ hR => ?_⟩
  have hx : (⟨q, s, w, w', α, β, γ⟩ : EulLocPt) ∈ eulLoc_S2 := ⟨hq, hR⟩
  obtain ⟨hZ1, hL1⟩ := hZ _ hx
  have hZm1 := hZm _ hx
  simp only [eulLoc_δ] at hZ1 hL1 hZm1
  have hq2 := hq.two_le
  obtain ⟨-, -, -, hQc1⟩ := eulLoc_natCast_facts hq2
  have hr : ‖(q : ℂ) ^ (s - 1 - w)‖ ≤ (q : ℝ) ^ (1 / 5 : ℝ) :=
    eulLoc_norm_cpow_le hq2 hR.1.2.2.1
  have hv : ‖(q : ℂ) ^ (-1 - w)‖ ≤ (q : ℝ) ^ (-(9 / 10 : ℝ)) := by
    apply eulLoc_norm_cpow_le hq2
    simp only [sub_re, neg_re, one_re]; linarith [hR.1.2.1]
  have hf : ‖fval2Eu q w' α β γ‖ ≤ 5 * (q : ℝ) ^ (1 / 10 : ℝ) := by
    have h1 := eulLoc_norm_cpow_neg_le hq2 hR.1.2.2.2.1
    have h2 := eulLoc_norm_cpow_neg_le hq2 hR.1.2.2.2.2
    have h3 := eulLoc_norm_cpow_neg_le hq2 hR.2.2
    have h4 : ‖(q : ℂ) ^ (-w')‖ ≤ (q : ℝ) ^ (1 / 10 : ℝ) := by
      apply eulLoc_norm_cpow_le hq2
      rw [neg_re]; linarith [hR.2.1]
    have h0 := eulLoc_one_le_rpow hq2
    unfold fval2Eu
    have a1 := norm_sub_le ((q : ℂ) ^ (-α) + (q : ℂ) ^ (-β) + (q : ℂ) ^ (-γ) - 1)
      ((q : ℂ) ^ (-w'))
    have a2 := norm_sub_le ((q : ℂ) ^ (-α) + (q : ℂ) ^ (-β) + (q : ℂ) ^ (-γ)) 1
    have a3 := norm_add_le ((q : ℂ) ^ (-α) + (q : ℂ) ^ (-β)) ((q : ℂ) ^ (-γ))
    have a4 := norm_add_le ((q : ℂ) ^ (-α)) ((q : ℂ) ^ (-β))
    rw [norm_one] at a2
    linarith
  rw [div_mul_eq_mul_div]
  apply eulLoc_div_sub_one hm hZm1
  unfold EqEu
  exact eulLoc_Aq_bound (by exact_mod_cast hq2) rfl hcZ hQc1 hr hv hf hZ1 hL1

/-! ## The point s = 1, w = w' = α = β = γ = 0 (lines 1251-1253) -/

/-- At the point, E_p = p/(p−1) = Z_p, so A_p = 1 (ν = 1). `Ap1Eu` is the local factor for
    p ≠ q (the factor at q is `Aq1Eu`); the identity holds for every prime p. -/
theorem Ap1Eu_point {p : ℕ} (hp : p.Prime) : Ap1Eu p 1 0 0 0 = 1 := by
  obtain ⟨hP0, hP1, -, -⟩ := eulLoc_natCast_facts hp.two_le
  have ht : (1 : ℂ) - (p : ℂ)⁻¹ ≠ 0 := by
    rw [show (1 : ℂ) - (p : ℂ)⁻¹ = ((p : ℂ) - 1) / p by field_simp]
    exact div_ne_zero hP1 hP0
  unfold Ap1Eu EpEu fp1Eu Zp1Eu zlocEu
  simp only [add_zero, sub_self, cpow_zero, sub_zero, cpow_neg_one]
  have hpa : (p : ℂ) / ((p : ℂ) - 1) = (1 - (p : ℂ)⁻¹)⁻¹ := by field_simp
  rw [hpa]
  field_simp
  ring

/-- At the point, E_p = p/(p−1) = Z_p, so A_p = 1 (ν = 2). `Ap2Eu` is the local factor for
    p ≠ q (the factor at q is `Aq2Eu`); the identity holds for every prime p. -/
theorem Ap2Eu_point {p : ℕ} (hp : p.Prime) : Ap2Eu p 1 0 0 0 0 0 = 1 := by
  obtain ⟨hP0, hP1, -, -⟩ := eulLoc_natCast_facts hp.two_le
  have ht : (1 : ℂ) - (p : ℂ)⁻¹ ≠ 0 := by
    rw [show (1 : ℂ) - (p : ℂ)⁻¹ = ((p : ℂ) - 1) / p by field_simp]
    exact div_ne_zero hP1 hP0
  unfold Ap2Eu EpEu fp2Eu Zp2Eu zlocEu
  simp only [add_zero, sub_self, cpow_zero, sub_zero, cpow_neg_one]
  have hpa : (p : ℂ) / ((p : ℂ) - 1) = (1 - (p : ℂ)⁻¹)⁻¹ := by field_simp
  rw [hpa]
  field_simp
  ring

end ZetaGap.Paper1
