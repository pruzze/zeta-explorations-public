Status: 2026-12-12 09:10 CET, by Claude (Opus subagent) for Fredrik. Milestone M5c of the Lean formalization of paper 1, the continuation of M5b (PAPER1-M5b.md, "What is left"). Worked in the git worktree `wt-m5a` (branch `lean-m5a`, equal to main at 5ebb5b8 when the session started), in parallel with the M6c prover in the main tree. Not committed; not yet reviewed by anyone. No statement of an existing file was changed; no S4 file and not `ZetaRH.lean` was touched. The new definitions and theorem statements are candidates until a separate hostile statement review. (Update 17 December 2026: committed in 7ab9f7f; reviewed in the statement reviews of group D, no FAIL; see the last section.)

# Paper 1 in Lean 4, milestone M5c (partial): Lemma lem:Ssum(b), the trivial bound for S, and the analytic core of the diagonal of Theorem thm:twisted

Paper: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition); line numbers refer to it and were checked in this session with `sed -n` (Section 5 runs from line 1448 to line 1866; lem:Ssum is at 1563-1647, thm:twisted at 1649-1730, lem:Mstar at 1752-1790, lem:trivial at 1792-1814, thm:cont at 1816-1866). Previous records: `PAPER1-M1.md` ... `PAPER1-M5b.md`. Code: seven new files under `lean/ZetaGap/ZetaGap/Paper1/` (2,302 lines) and the umbrella `ZetaGap/Paper1.lean` (seven import lines and an M5c header paragraph after the M5b one; `git diff --stat`: 21 insertions, 0 deletions).

| File | Lines | Theorems | Definitions | Content |
| --- | --- | --- | --- | --- |
| `S5ZetaInv.lean` | 220 | 12 | 3 | the holomorphic function 1/ζ (`zetaInv`), its bound from `ZetaRHBounds`; E_d(s) = ∏_{p∣d}(1 − p^{−s}); Σ_{(m,d)=1} μ(m)m^{−s} = E_d(s)^{−1}ζ(s)^{−1} |
| `S5SsumDecomp.lean` | 133 | 4 | 3 | S(ξ,η) (line 1559) and S = Σ_{d≤y} J_{1+ξ+η}(d)U_d(ξ)U_d(η) |
| `S5SsumMellin.lean` | 300 | 14 | 3 | P̂ on vertical lines; U_d(ξ) as one Mellin integral on Re z = 1 |
| `S5SsumBound.lean` | 599 | 18 | 1 | the shift to Re z = δ, the bound for U_d, the trivial bound, **Lemma lem:Ssum(b)** |
| `S5SsumTrivial.lean` | 231 | 6 | 1 | the trivial bound \|S(ξ,η)\| ≪ L³ of line 1805 |
| `S5Remaining.lean` | 267 | 4 | 1 | the two remaining integrals of thm:twisted on Re u = −1/4 are ≪ q^{−1/4}y^ε (lines 1719-1725) |
| `S5DShift.lean` | 552 | 13 | 3 | Z(s) = (s−1)ζ(s) entire; the shift of D_κ, D*_κ; the cancellation of the residues at the poles of ζ; D_κ + 𝒳_κD*_κ = 𝓜_κ + O(q^{−1/4}y^ε) (lines 1709-1724) |
| total | 2,302 | 71 | 15 | |

Of the task list (lem:Ssum, lem:trivial, thm:twisted, lem:Mstar, thm:cont), Lemma lem:Ssum(b) is complete (in the paper's range, all q ≥ 2); Lemma lem:Ssum(a) is not started; of Theorem thm:twisted the analytic core of the diagonal (lines 1709-1725) is complete, the rest is not started; of Lemma lem:trivial the S-bound of line 1805 is complete; lem:Mstar and thm:cont are not started. See "What is left".

## Summary: paper results and their Lean statements

"Exact" means the Lean statement is the paper's statement under the paper's standing assumptions; "stronger" means fewer hypotheses or more uniformity; "weaker" is explained in the row.

| Paper (lines) | Lean | Relation |
| --- | --- | --- |
| S(ξ,η) := Σ_{h,k≤y} b(h)b(k)(h,k)^{1+ξ+η}/(h^{1+ξ}k^{1+η}) (1559) | `Ssum θ P q ξ η` (sums over h, k ∈ [1, ⌊y⌋], y = q^θ) | exact (definition) |
| **Lemma lem:Ssum(b)** (1571-1573) | **`lemSsum_b hZ hθ hP0 C hε`**: ∃ K, ∀ q ≥ 2, ∀ ξ η, Re ξ, Re η ≥ −1/4 − C/L → ‖S(ξ,η)‖ ≤ K y^ε (1 + \|Im ξ\| + \|Im η\|)^ε | exact, and stronger: every q ≥ 2 (the paper's q is prime), every real C, θ > 0 only; K depends on ε, P, C, θ |
| (its main case) | `norm_Ssum_le_of_re`: the same for Re ξ, Re η ≥ −3/8 | the case L ≥ 8C |
| "\|S(ξ,η)\| ≪ L³ trivially" (1805, for \|α\|, \|β\| ≤ 3/L, lines 1803-1804) | **`norm_Ssum_le_L3 hθ P C`**: ∃ K, ∀ q ≥ 2, \|Re ξ\|, \|Re η\| ≤ C/L → ‖S(ξ,η)‖ ≤ K L³ | exact, stronger (hypothesis on the real parts only; any C; no RH) |
| the remaining integrals on Re u = −1/4 are ≪ q^{−1/4}y^ε (1719-1725) | **`remaining_integral_bound hZ hθ hP0 C₀ hε`**: ∃ K, ∀ q ≥ 2 with L ≥ 8C₀, κ ≤ 1, ‖α‖, ‖β‖ ≤ C₀/L, t real: the integrand `Dker` of D_κ is integrable on Re u = −1/4 and ‖(2πi)^{−1}∫_{(−1/4)} Dker‖ ≤ K q^{−1/4} y^ε | exact (one statement for both integrals: D*_κ is `Dker` at (−β,−α)); uniform in t (\|t\| ≤ q not needed); see Finding 1 for the ζ bound |
| moving D_κ to Re u = −1/4, residues at 0 and u₀ = −(α+β)/2 (1709-1712) | **`DK_shift`**: for α+β ≠ 0, D_κ = ζ(1+α+β)S(β,α) + Φ(u₀)/u₀ + (2πi)^{−1}∫_{(−1/4)} Dker | exact (Φ(u₀)/u₀ = −(α+β)^{−1}g(u₀)G(u₀)(q/π)^{u₀}S((β−α)/2,(α−β)/2), the paper's residue) |
| "𝒳_κ g_κ(u₁;−β,−α,t) = (q/π)^{−α−β} g_κ(u₀;α,β,t)" (1716-1717) | **`XK_mul_gK_neg`** | exact (‖α‖, ‖β‖ ≤ 1/8) |
| the residues at u₀ in D_κ and 𝒳_κ times that at u₁ in D*_κ cancel; "the residues at u = 0 give 𝓜_κ" (1709-1710 and 1717-1719) | **`DK_add_XK_DKstar`**: for α+β ≠ 0, D_κ + 𝒳_κD*_κ = 𝓜_κ + R_κ, R_κ the sum of the two integrals on Re u = −1/4 | exact |
| (consequence) | **`DK_add_XK_DKstar_sub_Mk_le`**: ∃ K, for q ≥ 3 with L ≥ 8C₀, κ ≤ 1, ‖α‖, ‖β‖ ≤ C₀/L, α+β ≠ 0, \|t\| ≤ q: ‖D_κ + 𝒳_κD*_κ − 𝓜_κ‖ ≤ K q^{−1/4} y^ε | the paper's "≪ q^{−1/4}y^ε" for the remaining integrals, with 𝒳_κ ≪ 1 (M5a's `exists_norm_XK_le`) |
| 𝓜_κ(α,β,t) := ζ(1+α+β)S(β,α) + 𝒳_κζ(1−α−β)S(−α,−β), α+β ≠ 0 (1643-1647) | `Mk θ P q κ α β t` | exact for α+β ≠ 0; at α+β = 0 the Lean expression uses the junk `riemannZeta 1` (docstring says so); the holomorphic extension is not formalised |
| D_κ := (2πi)^{−1}∫_{(1)} g_κ(u;α,β,t)G(u)(q/π)^uζ(1+α+β+2u)S(β+u,α+u)du/u (1700-1702); D*_κ (1703-1705) | `lineInt (Dker θ P q κ α β t) 1`; `lineInt (Dker θ P q κ (-β) (-α) t) 1` | exact (D*_κ: g_κ(u;−β,−α,t), ζ(1−α−β+2u), S(−α+u,−β+u), as the paper says) |

Supporting results:

* `S5ZetaInv.lean`: `zetaInv` (1/ζ with value 0 at s = 1); `differentiableAt_zetaInv_one` (unconditional, from `riemannZeta_residue_one` and Mathlib's removable-singularity theorem); `differentiableAt_zetaInv` (Re s > 1/2, under `ZetaRHBounds`); **`exists_norm_zetaInv_le`** (‖zetaInv s‖ ≤ C(\|Im s\|+3)^ε on Re s ≥ 1/2+ε, 0 < ε ≤ 1/16, from the fields `zeta_pm` and `inv_bounded_low`); `Efac d s` = ∏_{p∣d}(1 − p^{−s}), `norm_Efac_inv_le` (≤ 4^{ω(d)} on Re s ≥ 1/2), `two_pow_card_primeFactors_le_card_divisors` (2^{ω(d)} ≤ τ(d)); **`LSeries_muCop`** (Σ_{(m,d)=1} μ(m)m^{−s} = E_d(s)^{−1}·zetaInv(s), Re s > 1, from Mathlib's `LSeries.mul_mu_eq_one` for the trivial character mod d and `LFunctionTrivChar_eq_mul_riemannZeta`).
* `S5SsumDecomp.lean`: `Jfun c d` = Σ_{ab=d} μ(a)b^c, `sum_divisors_Jfun` (Σ_{d∣n} J_c(d) = n^c, Möbius inversion), `norm_Jfun_le` (\|J_c(d)\| ≤ τ(d)d^{Re c}, Re c ≥ 0), `Ud θ P q ξ d` = Σ_{h≤y, d∣h} b(h)h^{−1−ξ}, **`Ssum_eq_sum_Ud`**.
* `S5SsumMellin.lean`: `KPhat`, `norm_Phat_le_KPhat` (\|P̂(x+iv)\| ≤ K(1+v²)^{−1} on x ≥ δ), `integrable_Phat_vline`, `differentiableAt_Phat`, `integrable_cpow_mul_Phat`; `muDvd`, `moebius_mul_eq_muCop` (μ(dm) = μ(d)μ(m)1_{(m,d)=1}), `LSeries_muDvd` (Σ_{d∣h}μ(h)h^{−s} = μ(d)d^{−s}Σ_{(m,d)=1}μ(m)m^{−s}); `PsiD` (the integrand Ψ_d(z) = y^zP̂(z)μ(d)d^{−(1+ξ+z)}E_d(1+ξ+z)^{−1}zetaInv(1+ξ+z)); **`Ud_eq_lineInt`** (U_d(ξ) = (2πi)^{−1}∫_{(1)}Ψ_d, d ≥ 1, Re ξ ≥ −1/2, with the sum/integral interchange by `integral_tsum_of_summable_integral_norm`).
* `S5SsumBound.lean`: `differentiableOn_PsiD` (Re z > 0, Re ξ ≥ −1/2, under `ZetaRHBounds`), `norm_PsiD_le`, **`lineInt_PsiD_shift`** (Re z = 1 → Re z = δ, M3b's `lineIntegral_shift`), **`norm_Ud_le`** (\|U_d(ξ)\| ≤ A(1+\|Im ξ\|)^δ y^δ 4^{ω(d)} d^{−(1+Re ξ+δ)}), `card_mul_four_pow_le` (τ·16^ω ≤ τ⁵), `Pabs`, `abs_bcoef_le_Pabs`, `rpow_mul_rpow_neg_le`, **`norm_Ssum_le_trivial`** (Re ξ, Re η ≥ −R ⇒ \|S\| ≤ y^{2+2R}(Σ\|p_i\|)²), `lemSsum_b_nonneg`.
* `S5SsumTrivial.lean`: `Hsum`, `Hsum_le` (H_N ≤ 1 + log N), `sum_dvd_inv_le`, `sum_gcd_div_le` (Σ_{h,k≤N}(h,k)/(hk) ≤ H_N³ via (h,k) = Σ_{d∣(h,k)}φ(d)).
* `S5Remaining.lean`: `Dker`, `exists_norm_zeta_strip_le` (\|ζ(s)\| ≤ C(1+\|Im s\|) on 1/4 ≤ Re s ≤ 3/4, no RH), `continuous_Ssum_comp`, `continuous_Dker_line`.
* `S5DShift.lean`: `Zfun` (Z(s) = (s−1)ζ(s), Z(1) = 1), **`differentiable_Zfun`** (Z entire), `exists_norm_Zfun_strip_le`, `differentiable_Ssum_comp`, `DPhi` (Φ(u) = g_κG(q/π)^uS(β+u,α+u)Z(1+α+β+2u)/2), `differentiableOn_DPhi`, `exists_DPhi_majorant`, `lineInt_eq_mul_sub`, `integrable_DPhi_div`.

## Hypotheses carried, theorem by theorem

* `ZetaRHBounds` (Lemma lem:zetaRH, the RH input; ZetaRH.lean, M5b): `differentiableAt_zetaInv`, `exists_norm_zetaInv_le`, `differentiableOn_PsiD`, `lineInt_PsiD_shift`, `norm_Ud_le`, `norm_Ssum_le_of_re`, `lemSsum_b_nonneg`, **`lemSsum_b`**, **`remaining_integral_bound`**, `exists_DPhi_majorant`, **`DK_shift`**, **`DK_add_XK_DKstar`**, **`DK_add_XK_DKstar_sub_Mk_le`**. Only the fields `zeta_pm` and `inv_bounded_low` are used (through `exists_norm_zetaInv_le`) and the nonvanishing `ZetaRHBounds.riemannZeta_ne_zero`. In `DK_shift`/`DK_add_XK_DKstar` the hypothesis enters only through the majorant of S on the strip (any polynomial bound would do; `lemSsum_b` is used for convenience).
* No other hypothesis: no literature input is carried as an assumption. The convexity bound of line 1722 is not assumed (Finding 1). `norm_Ssum_le_L3`, `norm_Ssum_le_trivial`, `Ssum_eq_sum_Ud`, `Ud_eq_lineInt`, `LSeries_muCop`, `differentiable_Zfun`, `exists_norm_zeta_strip_le`, `XK_mul_gK_neg` and the other supporting results are unconditional.

## Verbatim: the main statements

```lean
noncomputable def Ssum (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) (ξ η : ℂ) : ℂ :=
  ∑ h ∈ Finset.Icc 1 ⌊ylen θ q⌋₊, ∑ k ∈ Finset.Icc 1 ⌊ylen θ q⌋₊,
    (bcoef θ P q h : ℂ) * (bcoef θ P q k : ℂ) * ((Nat.gcd h k : ℕ) : ℂ) ^ (1 + ξ + η) /
      ((h : ℂ) ^ (1 + ξ) * (k : ℂ) ^ (1 + η))

theorem lemSsum_b (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ q : ℕ, 2 ≤ q → ∀ ξ η : ℂ, -1 / 4 - C / Lq q ≤ ξ.re → -1 / 4 - C / Lq q ≤ η.re →
      ‖Ssum θ P q ξ η‖ ≤ K * ylen θ q ^ ε * (1 + |ξ.im| + |η.im|) ^ ε

theorem norm_Ssum_le_L3 {θ : ℝ} (hθ : 0 < θ) (P : Polynomial ℝ) (C : ℝ) :
    ∃ K : ℝ, ∀ q : ℕ, 2 ≤ q → ∀ ξ η : ℂ, |ξ.re| ≤ C / Lq q → |η.re| ≤ C / Lq q →
      ‖Ssum θ P q ξ η‖ ≤ K * Lq q ^ 3

noncomputable def Dker (θ : ℝ) (P : Polynomial ℝ) (q κ : ℕ) (α β : ℂ) (t : ℝ) (u : ℂ) : ℂ :=
  gK κ α β t u * Gfun u * ((q : ℂ) / Real.pi) ^ u * riemannZeta (1 + α + β + 2 * u) *
    Ssum θ P q (β + u) (α + u) / u

noncomputable def Mk (θ : ℝ) (P : Polynomial ℝ) (q κ : ℕ) (α β : ℂ) (t : ℝ) : ℂ :=
  riemannZeta (1 + α + β) * Ssum θ P q β α +
    XK κ q α β t * riemannZeta (1 - α - β) * Ssum θ P q (-α) (-β)

theorem DK_add_XK_DKstar (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) {C₀ : ℝ} {q : ℕ} (hq : 2 ≤ q) (hL8 : 8 * C₀ ≤ Lq q) {κ : ℕ}
    (hκ : κ ≤ 1) {α β : ℂ} (hα : ‖α‖ ≤ C₀ / Lq q) (hβ : ‖β‖ ≤ C₀ / Lq q) (hαβ : α + β ≠ 0)
    (t : ℝ) :
    lineInt (Dker θ P q κ α β t) 1 + XK κ q α β t * lineInt (Dker θ P q κ (-β) (-α) t) 1 =
      Mk θ P q κ α β t +
        (lineInt (Dker θ P q κ α β t) (-1 / 4) +
          XK κ q α β t * lineInt (Dker θ P q κ (-β) (-α) t) (-1 / 4))
```

`remaining_integral_bound` and `DK_add_XK_DKstar_sub_Mk_le` are as in the summary table (verbatim in `S5Remaining.lean` and `S5DShift.lean`).

## Proofs in brief

* **Lemma lem:Ssum(b)** (deviation from the paper's proof, Deviation 1). With J_c = (n ↦ n^c) * μ, (h,k)^c = Σ_{d∣(h,k)}J_c(d), so S = Σ_{d≤y}J_c(d)U_d(ξ)U_d(η), c = 1+ξ+η. By M5b's `bcoef_eq_lineInt`, b(h) = μ(h)(2πi)^{−1}∫_{(1)}(y/h)^zP̂(z)dz; summing over d ∣ h (absolutely convergent on Re z = 1, Σ_h h^{−2−Re ξ} < ∞) gives U_d(ξ) = (2πi)^{−1}∫_{(1)}y^zP̂(z)Σ_{d∣h}μ(h)h^{−1−ξ−z}dz, and Σ_{d∣h}μ(h)h^{−s} = μ(d)d^{−s}E_d(s)^{−1}ζ(s)^{−1} on Re s > 1. For Re ξ ≥ −3/8 the integrand is holomorphic on Re z > 0 (1/ζ is holomorphic on Re s > 1/2 under RH; its value at s = 1 is the genuine 0) and ≪ y d^{−1−Re ξ}(1+\|v\|)^{−(2−δ)} on δ ≤ Re z ≤ 1, so the line moves to Re z = δ, where \|Ψ_d\| ≤ y^δd^{−δ}·d^{−1−Re ξ}K_P4^{ω(d)}C_z(1+\|Im ξ\|)^δ·6(1+\|v\|)^{−(2−δ)}. With \|J_c(d)\| ≤ τ(d)d^{Re c}, τ(d)16^{ω(d)} ≤ τ(d)⁵ ≤ C d^δ: \|S\| ≤ K y^{2δ}(1+\|Im ξ\|)^δ(1+\|Im η\|)^δ Σ_d d^{−1−δ}; δ = min(ε/2, 1/16). For q with L < 8C (finitely many) the trivial bound \|S\| ≤ y^{2+2R}(Σ\|p_i\|)², R = 1/4 + C/L ≤ 1/4 + C/log 2, y ≤ e^{8Cθ}.
* **\|S\| ≪ L³**: \|g^{1+ξ+η}h^{−1−ξ}k^{−1−η}\| ≤ (g/hk)y^{2(\|Re ξ\|+\|Re η\|)} ≤ (g/hk)e^{4Cθ} for g, h, k ∈ [1, y]; Σ_{h,k≤N}(h,k)/(hk) = Σ_dφ(d)(Σ_{d∣h≤N}1/h)² ≤ H_N³ ≤ (1 + θL)³.
* **Remaining integrals**: on Re u = −1/4, lem:stirling(a) (M5a, c₁ = c₂ = −1/4) gives \|g_κ\| ≤ C(1+\|v\|); \|G(u)\| = e^{1/16}e^{−v²}; \|(q/π)^u\| = π^{1/4}q^{−1/4}; \|ζ(1/2+α+β+2iv)\| ≤ 2C(1+\|v\|) (`exists_norm_zeta_strip_le`); \|S(β+u,α+u)\| ≤ K y^ε·2(1+\|v\|) (`lemSsum_b` with ε' = min(ε,1)); \|1/u\| ≤ 4; (1+\|v\|)³e^{−v²} ≤ e^{9/2}e^{−v²/2}; M5a's `norm_lineInt_le_of_gauss`.
* **Shift of D_κ**: Z(s) = (s−1)ζ(s) is entire (removable singularity at 1, Z(1) = 1). On the two lines, Dker(u) = Φ(u)/(u(u−u₀)) = u₀^{−1}(Φ(u)/(u−u₀) − Φ(u)/u), Φ(u) = g_κG(q/π)^uS(β+u,α+u)Z(1+α+β+2u)/2 holomorphic on Re u > −3/8 with a Gaussian majorant on −1/4 ≤ Re u ≤ 1; M5a's `lineInt_shift_simple_pole` for each term (poles 0 and u₀, Re u₀ ∈ [−1/8,1/8]). Residues: −Φ(0)/u₀ = ζ(1+α+β)S(β,α) (g_κ(0) = 1, G(0) = 1, Z(1+α+β) = (α+β)ζ(1+α+β)), and Φ(u₀)/u₀. For D*_κ, u₁ = −u₀; `XK_mul_gK_neg`, G even and (q/π)^{−α−β}(q/π)^{u₁} = (q/π)^{u₀} give 𝒳_κΦ*(u₁) = Φ(u₀), so Φ(u₀)/u₀ + 𝒳_κΦ*(u₁)/u₁ = 0.

## Deviations

1. **lem:Ssum(b) is proved without the double Mellin integral and the Euler product A** (lines 1577-1592). The statement is the paper's. The proof uses the decomposition over common divisors and single Mellin integrals (above); the RH input is the same (1/ζ ≪ (\|Im\|+3)^ε on Re s ≥ 1/2+ε). The double Dirichlet series F(z,w) and the factor A(ξ,η,z,w) (lines 1580-1586) are therefore not formalised; they are needed only for lem:Ssum(a).
2. **lem:Ssum(b) for all q ≥ 2 and every real C**: for the finitely many q with L < 8C the paper's range Re ξ ≥ −1/4 − C/L is not contained in Re ξ ≥ −3/8 and the contour argument does not apply; the trivial bound is used there. The constant depends on θ (y = q^θ, through (log y)^{−j} ≤ (θ log 2)^{−j} in P̂), which is a standing parameter.
3. **1/ζ as `zetaInv`**: Mathlib's `(riemannZeta 1)⁻¹` is the inverse of a junk value; `zetaInv` is 1/ζ off s = 1 and 0 at s = 1, and is proved holomorphic at s = 1. The integrand Ψ_d uses `zetaInv`; on Re z = 1, where it is compared with the Dirichlet series, s = 1+ξ+z has Re s > 1, so `zetaInv s = (riemannZeta s)⁻¹` there.
4. **The pole of ζ in D_κ through Z(s) = (s−1)ζ(s)**: the paper speaks of "the poles of ζ at u₀"; in Lean `Dker` at u₀ is a junk value, so the shift is made for Φ(u)/(u−u₀) and Φ(u)/u with Φ holomorphic (built from `Zfun`), and `Dker` is used only on the lines Re u ∈ {1, −1/4}, where it equals u₀^{−1}(Φ/(u−u₀) − Φ/u). `DK_shift` and `DK_add_XK_DKstar` assume α+β ≠ 0 (as the paper: "Let α+β ≠ 0").
5. **𝓜_κ** (`Mk`) is the defining formula; it is the paper's 𝓜_κ for α+β ≠ 0 only. The holomorphic extension to α+β = 0 is not formalised (see "What is left").
6. **The remaining integrals** are bounded uniformly in real t (the paper has \|t\| ≤ q; not needed for this bound); `DK_add_XK_DKstar_sub_Mk_le` assumes \|t\| ≤ q and q ≥ 3 because the bound 𝒳_κ ≪ 1 (M5a's `exists_norm_XK_le`) does.
7. **Uniformity**: the constant K of `remaining_integral_bound` and `DK_add_XK_DKstar_sub_Mk_le` depends on θ, P, C₀, ε (the paper's ≪_{ε,C₀,P}); the majorant constants inside `DK_shift` depend on all parameters (they serve only for the line shifts and do not enter the statement).

## Junk-value audit

* `riemannZeta 1`: never evaluated in a statement except in `Mk` at α+β = 0, which no theorem uses (all `Mk` theorems assume α+β ≠ 0); `Zfun` and `zetaInv` replace (s−1)ζ(s) and 1/ζ at s = 1 by their genuine values 1 and 0; `Dker` at the single point u₀ (off both lines) is never used.
* `x⁻¹ = 0` at 0: `Efac_ne_zero` (Re s ≥ 1/2) before every inverse of E_d; 1/u and 1/(u−p) only on lines where u ≠ 0, u ≠ p (distance ≥ 1/8); u₀ ≠ 0 from α+β ≠ 0.
* cpow at 0: every base is a positive natural number or q/π, y/h, y with q ≥ 2; h = 0 occurs only in `muDvd d 0 = μ(0) = 0` factors (`muDvd_zero`) and in `bcoef 0 = 0` (`bcoef_zero`).
* tsums: `Ud_eq_lineInt` proves integrability of each term and summability of the integrals of the norms (Σ_h y h^{−2−Re ξ}∫\|P̂\|) before `integral_tsum_of_summable_integral_norm`; `LSeries_muDvd` is an identity of tsums that holds unconditionally (reindexing by an injective map); `LSeries_muCop` is used only on Re s > 1 (absolutely convergent). `lemSsum_b_nonneg` sums Σ_d d^{−1−δ} with summability proved.
* Integrals: every line integral that is bounded or shifted has its integrand's integrability proved (majorants (1+\|v\|)^{−(2−δ)} or Ke^{−v²/2}); `remaining_integral_bound` states integrability together with the bound, so the bound is not satisfied by a junk 0.
* Parenthesisation checked with `set_option pp.parens true` on `Ssum`, `Dker`, `PsiD`, `Ssum_eq_sum_Ud`, `Ud_eq_lineInt`, `lemSsum_b`, `norm_Ssum_le_L3`, `remaining_integral_bound`, `exists_norm_zetaInv_le`, `LSeries_muCop` (scratch file in the session scratchpad): −1/4 − C/L is ((−1)/4) − (C/L); the bound of `lemSsum_b` is (K·y^ε)·((1+\|Im ξ\|)+\|Im η\|)^ε; the S-summand is ((b(h)b(k))·g^{(1+ξ)+η})/(h^{1+ξ}k^{1+η}).

## Verification output

Build (`lake build` in `lean/ZetaGap`, PATH with `~/.elan/bin`, toolchain and Mathlib pin unchanged), 09:08 CET:

```
Build completed successfully (8905 jobs).
```

Warnings in the seven files: style lints only (flexible `simp` in `S5Remaining.lean` and `S5DShift.lean`), besides the pre-existing lints of other files.

Greps: `grep -nE "sorry|admit|native_decide|^axiom"` over the seven files — no output (exit 1).

Axioms: `#print axioms` on each of the 71 theorems of the seven files and on `theorem11_of_moments` (scratch file importing `ZetaGap.Paper1`, names generated by `perl -ne 'print … if /^(@\[[^\]]*\]\s*)?(protected\s+|private\s+)?(?:theorem|lemma)\s+([^\s(`:{\[]+)/'`, run with `lake env lean`), summarised with `sort | uniq -c`:

```
  72 [propext, Classical.choice, Quot.sound]
```

Among them, verbatim:

```
'ZetaGap.Paper1.lemSsum_b' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.norm_Ssum_le_L3' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.remaining_integral_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.DK_add_XK_DKstar' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.DK_add_XK_DKstar_sub_Mk_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.theorem11_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Name clashes: the 86 declaration names of the seven files were grepped (as `theorem|lemma|def|structure|abbrev|instance <name>`) over `ZetaGap/` of this worktree and, read-only, over the main tree's `lean/ZetaGap/ZetaGap/` at 09:05 CET. Nine names that clashed with the main tree's new M6c file `S4Mollsum.lean` (`continuous_Phat_line`, `norm_Phat_le`, `integrable_Phat_line`, `moebius_mul_eq`, `integrable_one_add_abs_rpow`, `tendsto_one_add_abs_rpow_atTop/atBot`), with `S4Nonprincipal.lean` (`abs_add_three_rpow_le`) or with M6a's `S4Coef.lean` (`abs_bcoef_le`) were renamed here (suffixes `_vline`, `_KPhat`, `_muCop`, `_neg`, `_mul`, `_Pabs`); `two_pow_card_primeFactors_le` (also in `ZetaGap.PartII`, a different namespace) was renamed `two_pow_card_primeFactors_le_card_divisors`. The only remaining textual match, `Efac`, is a `private` definition in namespace `Zeta23` (`Upstream/ZetaReflect.lean`), no clash. Merge note: the M6c prover is still writing S4 files; a fresh clash check is needed at merge time. M6c's `S4Mollsum.lean` (thm:mollsum) proves a statement of the same type as `norm_Ud_le` here (a mollifier-type sum as a Mellin integral of P̂ against 1/L, line moved to a small positive abscissa); the two were written independently and could later share P̂ lemmas.

Files changed outside the new files: `ZetaGap/Paper1.lean` only. Not changed: toolchain, Mathlib pin, lakefile, manifest, every other `Paper1/*.lean` file (in particular no S4 file and not `ZetaRH.lean`), the vendored `Upstream/`.

## Findings about the paper

No error found in the statements formalised (lem:Ssum(b), the trivial bound of line 1805, the residues and their cancellation, lines 1709-1719, and the bound of the remaining integrals, lines 1719-1725). The residues "∓(α+β)^{−1}g(u_j)G(u_j)(q/π)^{u_j}S((β−α)/2,(α−β)/2)" (lines 1712-1714) are correct with the upper sign for D_κ, including the factor 1/2 of the residue of ζ(1+α+β+2u) cancelling the 2 of 2/(α+β) (checked in `DK_shift`); "𝒳_κg_κ(u₁;−β,−α,t) = (q/π)^{−α−β}g_κ(u₀;α,β,t)" (lines 1716-1717) holds as written (`XK_mul_gK_neg`).

1. Remark (not an error), line 1722: "ζ(1/2+α+β+2iv) ≪ (1+\|v\|)^{1/2}" follows from the convexity bound (which gives (1+\|v\|)^{1/4+ε} on the critical line), and is more than is needed: the Gaussian factor \|G(u)\| = e^{1/16−v²} absorbs any polynomial growth, and the linear bound \|ζ(s)\| ≤ (5/2 + δ^{−1})\|Im s\| for Re s ≥ δ, \|Im s\| ≥ 1 (proved in the vendored `Upstream/RvM/ZetaGrowth.lean` from PNT+'s Euler–Maclaurin formula) suffices. Hence no hypothesis for the convexity bound is carried. (The convexity bound proper is also not an RH input, as the task noted.)
2. Remark (not an error), lines 1571-1573 and 1588-1592: for the finitely many q with L < 8C the range Re ξ ≥ −1/4 − C/L allows Re ξ < −3/8 and even Re(1+ξ+z) ≤ 1/2 on Re z = ε, where the contour argument of the proof does not apply; the claim holds there by the trivial bound (S is a finite sum, bounded on the range uniformly in Im ξ, Im η). The only consumer, thm:twisted, has L ≥ 8C₀.
3. Remark (not an error), line 1591: "move both lines to Re z = Re w = ε: no pole is crossed" — the integrand has the factor 1/ζ(1+ξ+z), which at z = −ξ (inside the strip when −1 < Re ξ < −ε) is the zero of 1/ζ at s = 1, not a pole; the statement is right, and in Lean this point needs the holomorphic 1/ζ (`zetaInv`).
4. Remark (not an error), line 1805: "|S(ξ,η)| ≪ L³ trivially" is used with \|α\|, \|β\| ≤ 3/L; the bound needs only the real parts (and holds with the constant (Σ\|p_i\|)²e^{12θ}(1/log 2 + θ)³ for C = 3).

## What is left

1. **Lemma lem:Ssum(a)** (lines 1564-1570; proof 1593-1646). Not started. Needs: the double Dirichlet series F(z,w) and its Euler product F = ζ(1+z+w)A/(ζ(1+ξ+z)ζ(1+η+w)) with A holomorphic and bounded (lines 1580-1586) — via this session's decomposition F = (ζ(1+ξ+z)ζ(1+η+w))^{−1}Σ_d μ²(d)J_c(d)d^{−(2+ξ+η+z+w)}/(E_d(1+ξ+z)E_d(1+η+w)), the d-sum is a single Euler product over p of 1 + (W−XY)/((1−X)(1−Y)), so only Mathlib's single-variable `EulerProduct` is needed; the shifts to Re = −1/4+ε with the residue at z = 0 written as a circle (or small square) integral, which needs a line-shift lemma across an isolated singularity (PNT+'s `RectanglePullToNhdOfPole` gives the square version); the double residue at (0,0) and the evaluation (2πi)^{−1}∮(ξ+z)P̂(z)e^{zu}dz = ξP(u/log y) + (log y)^{−1}P'(u/log y). Tools available from this session: `Ssum`, `Ssum_eq_sum_Ud`, `zetaInv`, `Zfun`, `Efac`, `LSeries_muCop`, `KPhat`.
2. **Theorem thm:twisted** (1649-1730). Done: the analytic core of the diagonal (D_κ + 𝒳_κD*_κ = 𝓜_κ + O(q^{−1/4}y^ε) for α+β ≠ 0). Remaining: (i) Φ_κ and the insertion of prop:afe and the mollifiers, with the interchanges (lines 1661-1668; M5a's `afe`, `exists_norm_VK_le` at B = 3); (ii) lem:orth with a = mh, b = nk (M5a's `orth_nat`); (iii) the off-diagonal bound via lem:G (lines 1670-1685; M5b's `lemG_second`, with the count of factorisations a = mh by τ(a)); (iv) the diagonal (lines 1687-1708): the parametrisation m = k'l, n = h'l, the restored terms q ∣ l, and the identification of the l-sum with D_κ (ζ(1+α+β+2u) = Σ_l l^{−1−α−β−2u} on Re u = 1, then the definition of S); (v) the holomorphy in (α,β) of D_κ, D*_κ and the remaining integrals, the holomorphic extension of 𝓜_κ to α+β = 0, and the passage to α+β = 0 by continuity (lines 1724-1730; a two-variable holomorphy statement; in Lean 𝓜_κ must be stated as a holomorphic function on the polydisc equal to `Mk` off α+β = 0).
3. **Lemma lem:trivial** (1792-1814): from thm:twisted (\|t\| ≤ q) with `norm_Ssum_le_L3` and Cauchy's formula on circles of radius 1/L; for \|t\| > q, the partial-summation bounds L^{(j)}(1/2+it,χ) ≪ (q(1+\|t\|))^{1/2}(log q(1+\|t\|))^j (j ≤ 1), which need the partial-summation continuation of Mathlib's `LFunction` to Re s > 0 (not in the tree).
4. **Lemma lem:Mstar** (1752-1790) from thm:twisted and lem:Ssum(a); **Theorem thm:cont** (1816-1866) from both, lem:stirling(c) and the weight lemmas.

Estimate for the remainder: lem:Ssum(a) 1,500-2,500 lines; thm:twisted (i)-(iv) 1,500-2,500, (v) 500-1,000; lem:trivial 600-1,000; lem:Mstar and thm:cont 800-1,200.

## Where the time went

`S5ZetaInv.lean`: two rounds (a `Tendsto` goal not closed by `fun_prop`, a deprecated product lemma). `S5SsumDecomp.lean`: four rounds (the order of `Finset.sum_comm` on triple sums, a stuck `Finset.sum_filter` rewrite). `S5SsumMellin.lean`: `Ud_eq_lineInt` built after two rounds (norms of products). `S5SsumBound.lean`: the shift, the bound for U_d, the main case, the trivial bound and the final lemma built at the first or second attempt each. `S5SsumTrivial.lean`: three rounds (a `simp_all` timeout replaced by explicit case splits). `S5Remaining.lean` and `S5DShift.lean`: four to six short rounds each (explicit composition targets for `ContinuousAt.comp`, the Gamma identity after generalising the Gamma values to atoms, a `rw … at *` that rewrote its own hypothesis). Name clashes with the concurrent M6c files were found by the final grep and fixed by renaming. The decision to stop at this point: the next items (lem:Ssum(a), thm:twisted (i)-(v)) are each larger than what remains of this session, and nothing unfinished may enter the tree.

## After the statement reviews (17 December 2026)

The two hostile statement reviews of group D (`PAPER1-D-HOSTILE-OPUS.md`, 12 December 2026; `PAPER1-D-HOSTILE-FABLE.md`, 16 December 2026; compared in `REVIEW-COMPARISON-OPUS-FABLE.md`) found no FAIL. Changes (documentation only; no Lean statement changed):

* Line numbers (Opus; Fable's spot check had accepted them): "\|S(ξ,η)\| ≪ L³ trivially" is TeX line 1805 (the 𝓜_κ bound is 1803-1805), cited as 1803; `XK_mul_gK_neg`'s identity is 1716-1717 (cited 1712-1713); the residues at u = 0 are 1709-1710 and their cancellation 1717-1719 (cited 1713-1716); the remaining integrals are 1719-1725 (cited 1716-1724); "move both lines" is 1591 (cited 1590). Also corrected here (same drift, found while applying): the residue formula is 1712-1714 (cited 1711), the identity in Findings is 1716-1717 (cited 1713), and the ranges in the status paragraph and Findings. The same drift was corrected in S5Remaining.lean (header, `remaining_integral_bound`) and S5SsumTrivial.lean (header, `norm_Ssum_le_L3`).
* Finding 1: "(1+\|v\|)^0.5 is the convexity bound" now reads "follows from the convexity bound" (convexity gives 1/4+ε on the critical line) (Opus).
* Not applied (optional): `lemSsum_b` and `norm_Ssum_le_L3` give ∃ K without 0 ≤ K (Fable; `lemSsum_b_nonneg` exists); `lemG_second`'s constant is uniform in c ∈ [0, c₀] (Fable); the "real and even" clause of lem:stirling(c) deferred by M5a (Fable).
