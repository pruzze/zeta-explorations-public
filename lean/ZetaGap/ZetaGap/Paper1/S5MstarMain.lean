/-
  ZetaGap/Paper1/S5MstarMain.lean -- **Lemma lem:Mstar** of paper 1 (milestone M5e), lines
  1752-1790 of `after-grh/paper1-arxiv/cgg-family-arxiv.tex`:

      Assume the Riemann hypothesis and fix C ≥ 1. Uniformly for q with L ≥ 8(2C+1), real t
      with |t| ≤ q, κ ∈ {0,1} and |a|, |b| ≤ C,
        𝓜_κ(a/L, b/L, t) = 𝓜*(a,b) + O(log(|t|+2)/L),
      and the same holds for ∂_a∂_b of both sides.

  Proof (the paper's): with C₀ = 2C+1 and |a+b| ≥ 1/2 (`norm_MkExt_sub_Mstar_far_smm`):
  ζ(1 ± (α+β)) = ±L/(a+b) + ζ_reg(±(α+β)) (S5MstarAux.lean), S(β,α) = f(a,b)/(θL) + O(L^{−2})
  and S(−α,−β) = f(−a,−b)/(θL) + O(L^{−2}) by Lemma lem:Ssum(a) (S5SsumA.lean, with
  C₁ = θC₀), 𝒳_κ = e^{−(a+b)} + O((|α|+|β|)(log(|t|+2)+1)) (S5XAsymp.lean), and
  𝓜* = (f(a,b) − e^{−(a+b)}f(−a,−b))/(θ(a+b)) (S5Mstar.lean); then the maximum principle in a
  and the torus Cauchy estimate (S5MstarCauchy.lean). 𝓜_κ is M5d's holomorphic extension
  `MkExt` (= the paper's formula off α+β = 0, `MkExt_eq_Mk`).
-/
import ZetaGap.Paper1.S5SsumA
import ZetaGap.Paper1.S5Mstar
import ZetaGap.Paper1.S5XAsymp
import ZetaGap.Paper1.S5MstarAux
import ZetaGap.Paper1.S5MstarCauchy
import ZetaGap.Paper1.S5Twisted
import ZetaGap.Paper1.S5TwistHolo

open Complex

namespace ZetaGap.Paper1

/-- The arithmetic core of the region |a+b| ≥ 1/4: with u = L/s, the difference
    (u + z₁)(F/(θL) + E₁) + (e + E₃)(−u + z₂)(G/(θL) + E₂) − (F − eG)/(θs) is
    ≤ K_c λ/L when the pieces satisfy the bounds of the proof. -/
theorem core_bound_smm {θ L KZ Kf KS eC C0 KX lam : ℝ} (hθ : 0 < θ) (hL1 : 1 ≤ L)
    (hKZ : 0 ≤ KZ) (hKf : 0 ≤ Kf) (hKS : 0 ≤ KS) (heC : 0 ≤ eC) (hC0 : 0 ≤ C0) (hKX : 0 ≤ KX)
    (hlam : 1 ≤ lam) {s u z1 z2 e E1 E2 E3 F G : ℂ} (hs : s ≠ 0) (hu : u = (L : ℂ) / s)
    (hub : ‖u‖ ≤ 4 * L) (hz1 : ‖z1‖ ≤ KZ) (hz2 : ‖z2‖ ≤ KZ) (hF : ‖F‖ ≤ Kf) (hG : ‖G‖ ≤ Kf)
    (hE1 : ‖E1‖ ≤ KS / θ ^ 2 / L ^ 2) (hE2 : ‖E2‖ ≤ KS / θ ^ 2 / L ^ 2) (he : ‖e‖ ≤ eC)
    (hE3 : ‖E3‖ ≤ 2 * C0 * KX * lam / L) :
    ‖(u + z1) * (F / ((θ : ℂ) * L) + E1) + (e + E3) * (-u + z2) * (G / ((θ : ℂ) * L) + E2) -
        (F - e * G) / (θ * s)‖ ≤
      (KZ * (Kf / θ + KS / θ ^ 2) + 4 * (KS / θ ^ 2) +
        eC * (4 * (KS / θ ^ 2) + KZ * (Kf / θ + KS / θ ^ 2)) +
        2 * C0 * KX * (4 + KZ) * (Kf / θ + KS / θ ^ 2)) * lam / L := by
  set A := Kf / θ + KS / θ ^ 2 with hA
  have hL0 : 0 < L := by linarith
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
  have hθ' : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ.ne'
  have hA0 : 0 ≤ A := by positivity
  have hθL : ‖((θ : ℂ) * L)‖ = θ * L := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hθ, abs_of_pos hL0]
  have hLL : L ≤ L ^ 2 := le_self_pow₀ hL1 two_ne_zero
  have hFE : ∀ X E : ℂ, ‖X‖ ≤ Kf → ‖E‖ ≤ KS / θ ^ 2 / L ^ 2 →
      ‖X / ((θ : ℂ) * L) + E‖ ≤ A / L := by
    intro X E hX hE
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, hθL]
    have h1 : ‖X‖ / (θ * L) ≤ Kf / θ / L := by
      rw [div_div]; exact div_le_div_of_nonneg_right hX (by positivity)
    have h2 : KS / θ ^ 2 / L ^ 2 ≤ KS / θ ^ 2 / L :=
      div_le_div_of_nonneg_left (by positivity) hL0 hLL
    calc ‖X‖ / (θ * L) + ‖E‖ ≤ Kf / θ / L + KS / θ ^ 2 / L := add_le_add h1 (hE.trans h2)
      _ = A / L := by rw [hA]; ring
  have keyF : u * (F / ((θ : ℂ) * L)) = F / (θ * s) := by rw [hu]; field_simp
  have keyG : u * (G / ((θ : ℂ) * L)) = G / (θ * s) := by rw [hu]; field_simp
  have hid : (u + z1) * (F / ((θ : ℂ) * L) + E1) +
      (e + E3) * (-u + z2) * (G / ((θ : ℂ) * L) + E2) - (F - e * G) / (θ * s) =
      z1 * (F / ((θ : ℂ) * L) + E1) + u * E1 +
        e * (-(u * E2) + z2 * (G / ((θ : ℂ) * L) + E2)) +
        E3 * (-u + z2) * (G / ((θ : ℂ) * L) + E2) := by
    rw [sub_div]
    linear_combination keyF - e * keyG
  rw [hid]
  have hT1 : ‖z1 * (F / ((θ : ℂ) * L) + E1)‖ ≤ KZ * A / L := by
    rw [norm_mul, mul_div_assoc]; exact mul_le_mul hz1 (hFE F E1 hF hE1) (norm_nonneg _) hKZ
  have huE : ∀ E : ℂ, ‖E‖ ≤ KS / θ ^ 2 / L ^ 2 → ‖u * E‖ ≤ 4 * (KS / θ ^ 2) / L := by
    intro E hE
    rw [norm_mul]
    calc ‖u‖ * ‖E‖ ≤ (4 * L) * (KS / θ ^ 2 / L ^ 2) :=
          mul_le_mul hub hE (norm_nonneg _) (by positivity)
      _ = 4 * (KS / θ ^ 2) / L := by field_simp
  have hT2 := huE E1 hE1
  have hT3 : ‖e * (-(u * E2) + z2 * (G / ((θ : ℂ) * L) + E2))‖ ≤
      eC * (4 * (KS / θ ^ 2) + KZ * A) / L := by
    rw [norm_mul]
    have hz := mul_le_mul hz2 (hFE G E2 hG hE2) (norm_nonneg _) hKZ
    have hin : ‖-(u * E2) + z2 * (G / ((θ : ℂ) * L) + E2)‖ ≤
        (4 * (KS / θ ^ 2) + KZ * A) / L := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, add_div]
      have h3 : KZ * (A / L) = KZ * A / L := by ring
      exact add_le_add (huE E2 hE2) ((norm_mul _ _).le.trans (hz.trans_eq h3))
    calc ‖e‖ * ‖-(u * E2) + z2 * (G / ((θ : ℂ) * L) + E2)‖
        ≤ eC * ((4 * (KS / θ ^ 2) + KZ * A) / L) :=
          mul_le_mul he hin (norm_nonneg _) heC
      _ = _ := by ring
  have hT4 : ‖E3 * (-u + z2) * (G / ((θ : ℂ) * L) + E2)‖ ≤
      2 * C0 * KX * (4 + KZ) * A * lam / L := by
    rw [norm_mul, norm_mul]
    have hw : ‖-u + z2‖ ≤ (4 + KZ) * L := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg]
      have : KZ ≤ KZ * L := le_mul_of_one_le_right hKZ hL1
      linarith
    have hX0 : 0 ≤ 2 * C0 * KX * lam / L := by
      have : 0 ≤ lam := by linarith
      positivity
    calc ‖E3‖ * ‖-u + z2‖ * ‖G / ((θ : ℂ) * L) + E2‖
        ≤ (2 * C0 * KX * lam / L) * ((4 + KZ) * L) * (A / L) := by
          apply mul_le_mul (mul_le_mul hE3 hw (norm_nonneg _) hX0) (hFE G E2 hG hE2)
            (norm_nonneg _) (by positivity)
      _ = 2 * C0 * KX * (4 + KZ) * A * lam / L := by field_simp
  have hsum := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hT1 hT2)) hT3)) hT4)
  refine hsum.trans ?_
  have hc1 : 0 ≤ KZ * A + 4 * (KS / θ ^ 2) + eC * (4 * (KS / θ ^ 2) + KZ * A) := by positivity
  have hmono : (KZ * A + 4 * (KS / θ ^ 2) + eC * (4 * (KS / θ ^ 2) + KZ * A)) / L ≤
      (KZ * A + 4 * (KS / θ ^ 2) + eC * (4 * (KS / θ ^ 2) + KZ * A)) * lam / L :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right hc1 hlam) hL0.le
  have hfin : KZ * A / L + 4 * (KS / θ ^ 2) / L + eC * (4 * (KS / θ ^ 2) + KZ * A) / L =
      (KZ * A + 4 * (KS / θ ^ 2) + eC * (4 * (KS / θ ^ 2) + KZ * A)) / L := by ring
  have hend : (KZ * A + 4 * (KS / θ ^ 2) + eC * (4 * (KS / θ ^ 2) + KZ * A)) * lam / L +
      2 * C0 * KX * (4 + KZ) * A * lam / L =
      (KZ * A + 4 * (KS / θ ^ 2) + eC * (4 * (KS / θ ^ 2) + KZ * A) +
        2 * C0 * KX * (4 + KZ) * A) * lam / L := by ring
  rw [hfin, ← hend]
  exact add_le_add hmono (le_refl _)


/-- **The region |a+b| ≥ 1/4** (lines 1765-1785; the paper has 1/2): for ‖a‖, ‖b‖ ≤ 2C+1
    with ‖a+b‖ ≥ 1/4, ‖𝓜_κ(a/L,b/L,t) − 𝓜*(a,b)‖ ≤ K(log(|t|+2)+1)/L. -/
theorem norm_MkExt_sub_Mstar_far_smm (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ}
    (hP : AdmissibleP P) {C : ℝ} (hC : 1 ≤ C) :
    ∃ K : ℝ, ∀ q : ℕ, 3 ≤ q → 8 * (2 * C + 1) ≤ Lq q → ∀ κ : ℕ, κ ≤ 1 → ∀ t : ℝ, |t| ≤ q →
      ∀ a b : ℂ, ‖a‖ ≤ 2 * C + 1 → ‖b‖ ≤ 2 * C + 1 → 1 / 4 ≤ ‖a + b‖ →
        ‖MkExt θ P q κ (a / Lq q) (b / Lq q) t - Mstar θ P a b‖ ≤
          K * (Real.log (|t| + 2) + 1) / Lq q := by
  set C0 := 2 * C + 1 with hC0
  have hC0pos : 0 < C0 := by linarith
  obtain ⟨KS, hKS⟩ := lemSsum_a hZ hθ hP.1 (θ * C0)
  obtain ⟨KX, hKX⟩ := XK_sub_exp_le_sxa C0
  obtain ⟨KZ, hKZ0, hKZ⟩ := exists_norm_zetaRegS5_ball_smx
  set Kf := (C0 * |θ| * Pabs P + Pabs P.derivative) ^ 2 with hKf
  set KS' := max KS 0 with hKS'
  set KX' := max KX 0 with hKX'
  set eC := Real.exp (2 * C0) with heC
  refine ⟨KZ * (Kf / θ + KS' / θ ^ 2) + 4 * (KS' / θ ^ 2) +
      eC * (4 * (KS' / θ ^ 2) + KZ * (Kf / θ + KS' / θ ^ 2)) +
      2 * C0 * KX' * (4 + KZ) * (Kf / θ + KS' / θ ^ 2),
    fun q hq hL κ hκ t ht a b ha hb hab => ?_⟩
  set L := Lq q with hLdef
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
  have hab0 : a + b ≠ 0 := by intro h; rw [h, norm_zero] at hab; linarith
  have hnα : ‖a / (L : ℂ)‖ ≤ C0 / L := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0]; gcongr
  have hnβ : ‖b / (L : ℂ)‖ ≤ C0 / L := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0]; gcongr
  have hαβ : a / (L : ℂ) + b / (L : ℂ) = (a + b) / L := by ring
  have hαβ0 : a / (L : ℂ) + b / (L : ℂ) ≠ 0 := by rw [hαβ]; exact div_ne_zero hab0 hL'
  have hq2 : 2 ≤ q := by omega
  rw [MkExt_eq_Mk hZ hθ hP.1 hq2 hL hκ hnα hnβ hαβ0 t, Mstar_eq_div_smd hθ.ne' hP hab0]
  unfold Mk
  have hly : Real.log (ylen θ q) = θ * L := log_ylen_eq_smx θ (by omega)
  have hC1 : ∀ ζ : ℂ, ‖ζ‖ ≤ C0 / L → ‖ζ‖ ≤ θ * C0 / Real.log (ylen θ q) := by
    intro ζ hζ; rw [hly]; rwa [mul_div_mul_left _ _ hθ.ne']
  have hsq : Real.log (ylen θ q) ^ 2 = θ ^ 2 * L ^ 2 := by rw [hly]; ring
  have hE1b : ‖Ssum θ P q (b / (L : ℂ)) (a / (L : ℂ)) - fMstar θ P a b / ((θ : ℂ) * L)‖ ≤
      KS' / θ ^ 2 / L ^ 2 := by
    have h := hKS q hq2 _ _ (hC1 _ hnβ) (hC1 _ hnα)
    rw [SsumMain_scaled_smx hθ.ne' P (by omega) hL0.ne', fMstar_comm_smx] at h
    refine h.trans ?_
    rw [hsq, div_div]
    exact div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  have hE2b : ‖Ssum θ P q (-(a / (L : ℂ))) (-(b / (L : ℂ))) -
      fMstar θ P (-a) (-b) / ((θ : ℂ) * L)‖ ≤ KS' / θ ^ 2 / L ^ 2 := by
    have hnα' : ‖(-a) / (L : ℂ)‖ ≤ C0 / L := by rwa [neg_div, norm_neg]
    have hnβ' : ‖(-b) / (L : ℂ)‖ ≤ C0 / L := by rwa [neg_div, norm_neg]
    have h := hKS q hq2 _ _ (hC1 _ hnα') (hC1 _ hnβ')
    rw [SsumMain_scaled_smx hθ.ne' P (by omega) hL0.ne', neg_div, neg_div] at h
    refine h.trans ?_
    rw [hsq, div_div]
    exact div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  have hlog1 : 1 ≤ Real.log (|t| + 2) + 1 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ |t| + 2 by linarith [abs_nonneg t]); linarith
  have hE3b : ‖XK κ q (a / (L : ℂ)) (b / (L : ℂ)) t - cexp (-(a + b))‖ ≤
      2 * C0 * KX' * (Real.log (|t| + 2) + 1) / L := by
    have h := hKX q hq hL κ hκ t ht _ _ hnα hnβ
    have hexp : cexp (-(a / (L : ℂ) + b / (L : ℂ)) * (L : ℂ)) = cexp (-(a + b)) := by
      rw [hαβ]; congr 1; field_simp
    rw [hexp] at h
    refine h.trans ?_
    have h1 : KX * (‖a / (L : ℂ)‖ + ‖b / (L : ℂ)‖) ≤ KX' * (C0 / L + C0 / L) :=
      mul_le_mul (le_max_left _ _) (add_le_add hnα hnβ) (by positivity) (le_max_right _ _)
    calc KX * (‖a / (L : ℂ)‖ + ‖b / (L : ℂ)‖) * (Real.log (|t| + 2) + 1)
        ≤ KX' * (C0 / L + C0 / L) * (Real.log (|t| + 2) + 1) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = 2 * C0 * KX' * (Real.log (|t| + 2) + 1) / L := by ring
  have hsum2 : ‖a + b‖ ≤ 2 * C0 := (norm_add_le _ _).trans (by linarith)
  have hsmall : ‖a / (L : ℂ) + b / (L : ℂ)‖ ≤ 1 := by
    rw [hαβ, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0, div_le_one hL0]
    linarith
  have hub : ‖(L : ℂ) / (a + b)‖ ≤ 4 * L := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0,
      div_le_iff₀ (by linarith)]
    have : L * (1 / 4) ≤ L * ‖a + b‖ := mul_le_mul_of_nonneg_left hab hL0.le
    linarith
  have heb : ‖cexp (-(a + b))‖ ≤ eC := by
    rw [Complex.norm_exp, heC]
    apply Real.exp_le_exp.mpr
    have := (abs_le.mp ((Complex.abs_re_le_norm (a + b)).trans hsum2)).1
    simp only [neg_re]
    linarith
  have hz1eq : riemannZeta (1 + a / (L : ℂ) + b / (L : ℂ)) =
      (L : ℂ) / (a + b) + zetaRegS5 (a / (L : ℂ) + b / (L : ℂ)) := by
    rw [add_assoc, riemannZeta_one_add_smx hαβ0, hαβ, one_div, inv_div]
  have hz2eq : riemannZeta (1 - a / (L : ℂ) - b / (L : ℂ)) =
      -((L : ℂ) / (a + b)) + zetaRegS5 (-(a / (L : ℂ) + b / (L : ℂ))) := by
    have : (1 : ℂ) - a / (L : ℂ) - b / (L : ℂ) = 1 + -(a / (L : ℂ) + b / (L : ℂ)) := by ring
    rw [this, riemannZeta_one_add_smx (neg_ne_zero.mpr hαβ0), hαβ, one_div, inv_neg, inv_div]
  have hS1 : Ssum θ P q (b / (L : ℂ)) (a / (L : ℂ)) = fMstar θ P a b / ((θ : ℂ) * L) +
      (Ssum θ P q (b / (L : ℂ)) (a / (L : ℂ)) - fMstar θ P a b / ((θ : ℂ) * L)) := by ring
  have hS2 : Ssum θ P q (-(a / (L : ℂ))) (-(b / (L : ℂ))) =
      fMstar θ P (-a) (-b) / ((θ : ℂ) * L) + (Ssum θ P q (-(a / (L : ℂ))) (-(b / (L : ℂ))) -
        fMstar θ P (-a) (-b) / ((θ : ℂ) * L)) := by ring
  have hX : XK κ q (a / (L : ℂ)) (b / (L : ℂ)) t = cexp (-(a + b)) +
      (XK κ q (a / (L : ℂ)) (b / (L : ℂ)) t - cexp (-(a + b))) := by ring
  have hshape : riemannZeta (1 + a / (L : ℂ) + b / (L : ℂ)) * Ssum θ P q (b / (L : ℂ)) (a / (L : ℂ)) +
      XK κ q (a / (L : ℂ)) (b / (L : ℂ)) t * riemannZeta (1 - a / (L : ℂ) - b / (L : ℂ)) *
        Ssum θ P q (-(a / (L : ℂ))) (-(b / (L : ℂ))) =
      ((L : ℂ) / (a + b) + zetaRegS5 (a / (L : ℂ) + b / (L : ℂ))) *
          (fMstar θ P a b / ((θ : ℂ) * L) +
            (Ssum θ P q (b / (L : ℂ)) (a / (L : ℂ)) - fMstar θ P a b / ((θ : ℂ) * L))) +
        (cexp (-(a + b)) + (XK κ q (a / (L : ℂ)) (b / (L : ℂ)) t - cexp (-(a + b)))) *
          (-((L : ℂ) / (a + b)) + zetaRegS5 (-(a / (L : ℂ) + b / (L : ℂ)))) *
          (fMstar θ P (-a) (-b) / ((θ : ℂ) * L) + (Ssum θ P q (-(a / (L : ℂ))) (-(b / (L : ℂ))) -
            fMstar θ P (-a) (-b) / ((θ : ℂ) * L))) := by
    rw [← hS1, ← hS2, ← hX, ← hz1eq, ← hz2eq]
  rw [hshape]
  exact core_bound_smm hθ hL1 hKZ0 (by rw [hKf]; positivity) (le_max_right _ _)
    (Real.exp_pos _).le hC0pos.le (le_max_right _ _) hlog1 hab0 rfl hub (hKZ _ hsmall)
    (hKZ _ (by rwa [norm_neg])) (norm_fMstar_le_smx θ P ha hb)
    (norm_fMstar_le_smx θ P (by rwa [norm_neg]) (by rwa [norm_neg])) hE1b hE2b heb hE3b


/-- **Lemma lem:Mstar** (lines 1752-1790): under `ZetaRHBounds`, for θ > 0, admissible P and
    C ≥ 1 there is K such that for q ≥ 3 with L ≥ 8(2C+1), κ ≤ 1, |t| ≤ q and ‖a‖, ‖b‖ ≤ C,
    ‖𝓜_κ(a/L,b/L,t) − 𝓜*(a,b)‖ ≤ K log(|t|+2)/L, and ‖∂_a∂_b(𝓜_κ(a/L,b/L,t) − 𝓜*(a,b))‖
    ≤ K log(|t|+2)/L (𝓜_κ = `MkExt`, the holomorphic extension). -/
theorem lemMstar (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ}
    (hP : AdmissibleP P) {C : ℝ} (hC : 1 ≤ C) :
    ∃ K : ℝ, ∀ q : ℕ, 3 ≤ q → 8 * (2 * C + 1) ≤ Lq q → ∀ κ : ℕ, κ ≤ 1 → ∀ t : ℝ, |t| ≤ q →
      ∀ a b : ℂ, ‖a‖ ≤ C → ‖b‖ ≤ C →
        ‖MkExt θ P q κ (a / Lq q) (b / Lq q) t - Mstar θ P a b‖ ≤
            K * Real.log (|t| + 2) / Lq q ∧
          ‖deriv (fun a' => deriv (fun b' =>
              MkExt θ P q κ (a' / Lq q) (b' / Lq q) t - Mstar θ P a' b') b) a‖ ≤
            K * Real.log (|t| + 2) / Lq q := by
  obtain ⟨K1, hK1⟩ := norm_MkExt_sub_Mstar_far_smm hZ hθ hP hC
  set K1' := max K1 0 with hK1'
  refine ⟨12 * K1', fun q hq hL κ hκ t ht a b ha hb => ?_⟩
  set L := Lq q with hLdef
  have hL0 : 0 < L := by linarith
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
  have hq2 : 2 ≤ q := by omega
  set B := K1' * (Real.log (|t| + 2) + 1) / L with hB
  have hlog : (1 : ℝ) / 2 ≤ Real.log (|t| + 2) := by
    have h2 : Real.log 2 ≤ Real.log (|t| + 2) :=
      Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
    linarith [Real.log_two_gt_d9]
  have hBle : B ≤ 3 * K1' * Real.log (|t| + 2) / L := by
    rw [hB]
    apply div_le_div_of_nonneg_right _ hL0.le
    have : 0 ≤ K1' := le_max_right _ _
    nlinarith
  set F : ℂ → ℂ → ℂ := fun a' b' => MkExt θ P q κ (a' / L) (b' / L) t - Mstar θ P a' b' with hF
  set R₀ := L / 8 with hR₀
  have hscale : ∀ x : ℂ, ‖x‖ < R₀ → ‖x / (L : ℂ)‖ < 1 / 8 := by
    intro x hx
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0, div_lt_iff₀ hL0]
    linarith
  have hd₁ : ∀ b' : ℂ, ‖b'‖ < R₀ → DifferentiableOn ℂ (fun a' => F a' b') (Metric.ball 0 R₀) := by
    intro b' hb'
    have h1 : DifferentiableOn ℂ (fun a' : ℂ => MkExt θ P q κ (a' / L) (b' / L) t)
        (Metric.ball 0 R₀) :=
      DifferentiableOn.comp (g := fun α => MkExt θ P q κ α (b' / L) t)
        (f := fun a' : ℂ => a' / (L : ℂ))
        (differentiableOn_MkExt_fst hθ P hq2 hκ t (hscale b' hb'))
        ((differentiable_id.div_const (L : ℂ)).differentiableOn) fun x hx => by
          rw [Metric.mem_ball, dist_zero_right] at hx ⊢; exact hscale x hx
    have h2 : Differentiable ℂ (fun a' : ℂ => Mstar θ P a' b') :=
      Differentiable.comp (g := fun p : ℂ × ℂ => Mstar θ P p.1 p.2) (f := fun a' : ℂ => (a', b'))
        (differentiable_Mstar_smd θ P) (differentiable_id.prodMk (differentiable_const b'))
    exact h1.sub h2.differentiableOn
  have hd₂ : ∀ a' : ℂ, ‖a'‖ < R₀ → DifferentiableOn ℂ (fun b' => F a' b') (Metric.ball 0 R₀) := by
    intro a' ha'
    have h1 : DifferentiableOn ℂ (fun b' : ℂ => MkExt θ P q κ (a' / L) (b' / L) t)
        (Metric.ball 0 R₀) :=
      DifferentiableOn.comp (g := fun β => MkExt θ P q κ (a' / L) β t)
        (f := fun b' : ℂ => b' / (L : ℂ))
        (differentiableOn_MkExt_snd hθ P hq2 hκ t (hscale a' ha'))
        ((differentiable_id.div_const (L : ℂ)).differentiableOn) fun x hx => by
          rw [Metric.mem_ball, dist_zero_right] at hx ⊢; exact hscale x hx
    have h2 : Differentiable ℂ (fun b' : ℂ => Mstar θ P a' b') :=
      Differentiable.comp (g := fun p : ℂ × ℂ => Mstar θ P p.1 p.2) (f := fun b' : ℂ => (a', b'))
        (differentiable_Mstar_smd θ P) ((differentiable_const a').prodMk differentiable_id)
    exact h1.sub h2.differentiableOn
  have hcont : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) {p | ‖p.1‖ < R₀ ∧ ‖p.2‖ < R₀} := by
    have h1 : ContinuousOn (fun p : ℂ × ℂ => MkExt θ P q κ (p.1 / L) (p.2 / L) t)
        {p | ‖p.1‖ < R₀ ∧ ‖p.2‖ < R₀} :=
      ContinuousOn.comp (g := fun p : ℂ × ℂ => MkExt θ P q κ p.1 p.2 t)
        (f := fun p : ℂ × ℂ => (p.1 / (L : ℂ), p.2 / (L : ℂ)))
        (continuousOn_MkExt hθ P hq2 hκ t)
        ((continuous_fst.div_const _).prodMk (continuous_snd.div_const _)).continuousOn
        fun p hp => ⟨hscale p.1 hp.1, hscale p.2 hp.2⟩
    have h2 : ContinuousOn (fun p : ℂ × ℂ => Mstar θ P p.1 p.2) {p | ‖p.1‖ < R₀ ∧ ‖p.2‖ < R₀} :=
      (differentiable_Mstar_smd θ P).continuous.continuousOn
    exact h1.sub h2
  have hfar : ∀ a' b' : ℂ, ‖a'‖ ≤ C + 2 * (1 / 2) → ‖b'‖ ≤ C + 2 * (1 / 2) →
      1 / 4 ≤ ‖a' + b'‖ → ‖F a' b'‖ ≤ B := by
    intro a' b' ha' hb' hab'
    exact (hK1 q hq hL κ hκ t ht a' b' (by linarith) (by linarith) hab').trans
      (by rw [hB]; gcongr; exact le_max_left _ _)
  have hnear : ∀ a' b' : ℂ, ‖a'‖ ≤ C + 1 / 2 → ‖b'‖ ≤ C + 1 / 2 → ‖F a' b'‖ ≤ B :=
    fun a' b' ha' hb' => norm_le_of_sum_ge_smc (r := 1 / 2) (δ := 1 / 4) (by norm_num)
      (by norm_num) (by linarith) hd₁ hfar ha' hb'
  have hK0 : 0 ≤ 3 * K1' * Real.log (|t| + 2) / L := by
    have : 0 ≤ K1' := le_max_right _ _
    have : 0 ≤ Real.log (|t| + 2) := by linarith
    positivity
  constructor
  · calc ‖F a b‖ ≤ B := hnear a b (by linarith) (by linarith)
      _ ≤ 3 * K1' * Real.log (|t| + 2) / L := hBle
      _ ≤ 12 * K1' * Real.log (|t| + 2) / L := by
          apply div_le_div_of_nonneg_right _ hL0.le
          have : 0 ≤ K1' * Real.log (|t| + 2) := by
            have : 0 ≤ K1' := le_max_right _ _
            have : 0 ≤ Real.log (|t| + 2) := by linarith
            positivity
          nlinarith
  · have h := norm_deriv_deriv_le_smc (F := F) (r := 1 / 2) (R := 3 / 4) (by norm_num)
      (by norm_num) (by linarith) hcont hd₁ hd₂ hnear ha hb
    refine h.trans ?_
    calc B / (1 / 2) ^ 2 = 4 * B := by ring
      _ ≤ 4 * (3 * K1' * Real.log (|t| + 2) / L) := by linarith
      _ = 12 * K1' * Real.log (|t| + 2) / L := by ring

end ZetaGap.Paper1
