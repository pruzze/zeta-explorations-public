Status: 2026-12-12 09:44 CET, by Claude (Opus subagent, with four Opus helper subagents) for Fredrik. Milestone M5d of the Lean formalization of paper 1, the continuation of M5c (PAPER1-M5c.md, "What is left"). Worked in the git worktree `wt-m5a` (branch `lean-m5a` at 345ae76), in parallel with the M6d prover in the main tree. Not committed; not yet reviewed by anyone. No statement of an existing file was changed; no S4 file, not `ZetaRH.lean` and not `S4Lindelof.lean` was touched. The new definitions and theorem statements are candidates until a separate hostile statement review. (Update 17 December 2026: committed in 389e842; reviewed in the statement reviews of group E, no FAIL; see the last section.)

# Paper 1 in Lean 4, milestone M5d (partial): Theorem thm:twisted, and Lemma lem:trivial for |t| ≤ q

Paper: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition); line numbers refer to it and were checked in this session with `grep -n` and `sed -n` (Section 5: lines 1448-1866; thm:twisted 1649-1730, lem:Mstar 1752-1790, lem:trivial 1792-1814, thm:cont 1816-1866; the consumer thm:moments 2070-2113). Previous records: `PAPER1-M1.md` ... `PAPER1-M5c.md`. Code: ten new files under `lean/ZetaGap/ZetaGap/Paper1/` (3,000 lines) and the umbrella `ZetaGap/Paper1.lean` (ten import lines and an M5d header paragraph after the M5c one; `git diff --stat`: 18 insertions, 0 deletions).

| File | Lines | Theorems | Definitions | Content | Author |
| --- | --- | --- | --- | --- | --- |
| `S5TwistDefs.lean` | 229 | 7 | 9 | Φ_κ, the terms of the expansion, the character-sum coefficients, the diagonal/off-diagonal parts, 𝓜_κ^ext; the majorant and summability of the terms | main prover |
| `S5TwistExpand.lean` | 247 | 8 | 0 | Φ_κ = Σ(α,β) + 𝒳_κΣ(−β,−α) (prop:afe, mollifiers, lem:orth, interchanges); the split diagonal/rest | main prover |
| `S5TwistRest.lean` | 244 | 4 | 0 | the restored diagonal terms q ∣ l | main prover |
| `S5TwistDiag.lean` | 358 | 17 | 1 | the diagonal is D_κ | helper (`_twd`) |
| `S5TwistOff.lean` | 494 | 9 | 1 | the off-diagonal part by lem:G | helper (`_two`) |
| `S5Twisted.lean` | 252 | 7 | 0 | **Theorem thm:twisted**; 𝓜_κ^ext = 𝓜_κ for α+β ≠ 0 | main prover |
| `S5TwistHolo.lean` | 513 | 22 | 0 | holomorphy of 𝓜_κ^ext (jointly in (α,β)) and of Φ_κ; a parametric-integral holomorphy lemma | helper (`_twh`) |
| `S5TrivialPrep.lean` | 197 | 7 | 0 | parity split, Φ_κ(0,0,t) and ∂_α∂_βΦ_κ(0,0,t) as sums of \|LM\|², \|L'M\|²; \|ζ(1+s)\| ≤ M/\|s\|; \|𝓜_κ\| ≪ L⁴ off α+β = 0 | main prover |
| `S5TorusCauchy.lean` | 224 | 8 | 0 | Cauchy estimates in two variables (separately holomorphic, jointly continuous) | helper (`_twc`) |
| `S5Trivial.lean` | 242 | 3 | 0 | \|𝓜_κ^ext\| ≪ L⁴ on \|α\|,\|β\| ≤ 1/L; **Lemma lem:trivial for \|t\| ≤ q** | main prover |
| total | 3,000 | 92 | 11 | | |

(Theorem counts include private lemmas; 78 public theorems.) The helpers worked on fixed statements written by the main prover; their files were read, compiled, integrated and checked by the main prover.

Of the task list: Theorem thm:twisted (i)-(v) is complete (statement on the whole polydisc including α+β = 0, with 𝓜_κ in an explicit holomorphic extension); Lemma lem:trivial is complete for |t| ≤ q and q with L ≥ 24, the range |t| > q is not formalised; Lemma lem:Ssum(a), Lemma lem:Mstar and Theorem thm:cont are not started. See "What is left".

## Summary: paper results and their Lean statements

"Exact" means the Lean statement is the paper's statement under the paper's standing assumptions (q prime, 0 < θ < 1/2, P(0) = 0, κ ∈ {0,1}); "stronger"/"weaker" as explained in the row.

| Paper (lines) | Lean | Relation |
| --- | --- | --- |
| Φ_κ(α,β,t) (1634-1639; display 1636-1638) | `PhiK θ P q κ α β t` = Σ over `(nonprincipal q).filter (χ(−1) = (−1)^κ)` of L(1/2+α+it,χ)L(1/2+β−it,χ⁻¹)M(1/2+it,χ)M(1/2−it,χ⁻¹) | exact (definition) |
| "Φ_κ(0,0,t) and ∂_α∂_βΦ_κ(0,0,t) are the sums of \|LM(1/2+it,χ)\|² and \|L'M\|² over the characters of parity κ" (1640-1642) | `PhiK_zero_zero`, `deriv_deriv_PhiK_zero` (∂_α∂_β as `deriv (fun α => deriv (fun β => PhiK …) 0) 0`) | exact |
| 𝓜_κ "extends holomorphically to α+β = 0" (1652-1653, 1724-1730) | `MkExt θ P q κ α β t` := (D_κ − R_κ) + 𝒳_κ(D*_κ − R*_κ) (D on Re u = 1, R on Re u = −1/4); **`MkExt_eq_Mk`** (= M5c's `Mk`, the paper's formula, for α+β ≠ 0, ‖α‖,‖β‖ ≤ C₀/L, L ≥ 8C₀, under ZetaRHBounds); **`differentiableOn_MkExt`** (jointly holomorphic on ‖α‖,‖β‖ < 1/8, any q ≥ 2), `continuousOn_MkExt`, `differentiableOn_MkExt_fst/_snd` | exact; the extension is unique (continuity, α+β ≠ 0 dense) |
| **Theorem thm:twisted** (1649-1659) | **`thm_twisted hZ hθ hθ2 hP0 hC₀ hε`**: ∃ K, ∀ q prime with L ≥ 8C₀, κ ≤ 1, \|t\| ≤ q, ‖α‖,‖β‖ ≤ C₀/L: ‖Φ_κ − (q−1)/2 · 𝓜_κ^ext‖ ≤ K(y q^{1/2+ε}(1+\|t\|)^{1/2+ε} + q^{3/4+ε}) | exact (K depends on θ, P, C₀, ε as the paper's ≪_{ε,C₀,P}, θ standing) |
| "the remainder Φ_κ − (q−1)/2 𝓜_κ is holomorphic there" (1730) | `differentiable_PhiK` (Φ_κ entire in (α,β)) with `differentiableOn_MkExt` | exact (as two statements) |
| Insert prop:afe and the mollifiers, lem:orth with a = mh, b = nk, interchanges by lem:stirling with B = 3 (1661-1669) | `PhiK_eq_twistSum`, `sum_afe_mul_M_eq`, `sum_char_eq_orthCoef`, `summable_twTerm` | exact |
| Off-diagonal ≪ y q^{1/2+ε}(1+\|t\|)^{1/2+ε}, including the term −1_{κ=0} (1670-1685) | **`offSum_bound`** (θ ≤ 1/2, C₀ ≥ 1) | exact |
| Diagonal = D_κ (1687-1705) | **`diagFull_eq_lineInt`**: Σ_{h,k≤y} Σ_{mh=nk} (terms) = (2πi)^{−1}∫_{(1)} g_κG(q/π)^uζ(1+α+β+2u)S(β+u,α+u)du/u | exact, stronger (any q ≥ 1, ‖α‖,‖β‖ ≤ 1/8, no RH) |
| Restored terms q ∣ l are ≪ y/q (1690-1698) | **`diagRest_bound`**: ≤ K y²/q | weaker (Deviation 2), sufficient |
| **Lemma lem:trivial**, \|t\| ≤ q (1792-1807) | **`lemTrivial_small_t hZ hθ hθ2 hP0 hε`**: ∃ K, ∀ q prime with L ≥ 24, \|t\| ≤ q: Σ_{χ≠χ₀}‖L(1/2+it,χ)M(1/2+it,χ)‖² ≤ K(qL⁸ + (yq^{1/2+ε}(1+\|t\|)^{1/2+ε} + q^{3/4+ε})L²), and the same for ‖L'M‖² | exact for L ≥ 24 (Deviation 4); the proof gives qL⁴ resp. qL⁶ |
| Lemma lem:trivial, \|t\| > q | not formalised | |
| \|𝓜_κ\| ≪ L⁴ for \|α\|,\|β\| ≤ 3/L, \|α+β\| ≥ 1/(2L) (1803-1805) | `norm_Mk_le_L4` (no RH) | exact |
| the same bound on \|α\|,\|β\| ≤ 1/L by Cauchy's formula in α (1806-1808) | `norm_MkExt_le_L4` (maximum principle) | exact |
| "the derivatives at α = β = 0, by Cauchy's formula on circles of radius 1/L, cost L²" (1809-1810) | `norm_deriv_deriv_le_of_torus_twc` (‖∂_a∂_b f(c₁,c₂)‖ ≤ M/r² for f separately holomorphic and jointly continuous) | exact |

Supporting results:

* `S5TwistDefs.lean`: `twTerm` (b(h)b(k)h^{−1/2−it}k^{−1/2+it}m^{−s₁}n^{−s₂}𝒱_κ(mn/q)), `orthCoef` (the character sum: lem:orth's value if (ab,q) = 1, else 0), `offCoef` (orthCoef minus (q−1)/2·1_{a=b, q∤a}), `twistSum`, `diagFull`, `diagRest`, `offSum`; `norm_twTerm_le` (the majorant with C_V of lem:stirling at B = 3), `summable_twTerm`, `twTerm_zero_fst/_snd`.
* `S5TwistExpand.lean`: `kappa_eq_of_parity`, `M_mul_M_eq`, `norm_orthCoef_le` (‖c‖ ≤ q), `twTerm_mul_orthCoef_eq`, **`twistSum_eq_diag_off`** (Σ = (q−1)/2(diagFull − diagRest) + offSum, for ⌊y⌋ < q).
* `S5TwistRest.lean`: `rpow_div_Lq_eq_exp` (q^{C₀/L} = e^{C₀}), `rpow_qm_le`, `norm_twTerm_q_mul_le`.
* `S5TwistDiag.lean` (helper): the reindexing l ↦ (k'l, h'l) of the diagonal, the pointwise cpow identity (`twTerm_kernel_eq_twd`), the interchange Σ_l/∫ and ζ = Σ l^{−s} on Re s ≥ 11/4, the identification with `Ssum`.
* `S5TwistOff.lean` (helper): `norm_offCoef_le_two` (‖c'‖ ≤ (q−1)1_{GCond} + 1, q odd prime), `norm_twTerm_le_two` (‖term‖ ≤ P_abs²C_V((mh)(nk))^{−1/2+δ}(1+(mh)(nk)/W)^{−3}, W = y²q(1+\|t\|)), `rearrange_two` (Σ_{h,k≤N}Σ_{(m,n)}F(mh,nk) ≤ Σ τ(a)τ(b)F(a,b)), `tau_offMaj_two`; lem:G at moduli q and 1 (GCond 1 a b always holds).
* `S5Twisted.lean`: `floor_ylen_lt` (⌊y⌋ < q for θ < 1), `ylen_sq_le`, **`twistSum_sub_le`** (‖Σ − (q−1)/2 D_κ‖ ≤ K y q^{1/2+ε}(1+\|t\|)^{1/2+ε}, no RH), `q_mul_rem_le`, `three_le_of_Lq`.
* `S5TwistHolo.lean` (helper): `differentiableOn_integral_twh` (p ↦ ∫F(p,v)dv holomorphic on an open U ⊆ ℂ² if F(·,v) is holomorphic with an integrable majorant; via `hasFDerivAt_integral_of_dominated_of_fderiv_le`, the fderiv assembled from the two partials, each bounded by a Cauchy estimate), `differentiableAt_Dker_twh`, `exists_norm_Dker_line_le_twh` (Gaussian majorant on Re u ∈ {1, −1/4} uniform in ‖α‖,‖β‖ ≤ 1/8; ζ bounded through Z(s) = (s−1)ζ(s) where \|s−1\| ≥ 1/4), `differentiableOn_lineInt_Dker_twh`, `differentiableAt_XK_twh`.
* `S5TorusCauchy.lean` (helper): `norm_le_of_torus_twc`, `norm_deriv_deriv_le_of_torus_twc`, `differentiableOn_deriv_snd_twc`, `norm_deriv_fst/snd_le_of_torus_twc`.
* `S5TrivialPrep.lean`: `sum_nonprincipal_parity`, `conj_half_add`, `hasDerivAt_LFunction_add`, `exists_norm_zeta_one_add_le`.
* `S5Trivial.lean`: `norm_PhiK_le_L4` (‖Φ_κ‖ ≤ K(qL⁴ + E_t) on ‖α‖,‖β‖ ≤ 1/L).

## Hypotheses carried, theorem by theorem

* `ZetaRHBounds` (Lemma lem:zetaRH, the RH input; M5b): **`thm_twisted`**, **`MkExt_eq_Mk`**, `norm_MkExt_le_L4`, `norm_PhiK_le_L4`, **`lemTrivial_small_t`**. It enters only through M5c's `remaining_integral_bound` and `DK_add_XK_DKstar` (Lemma lem:Ssum(b) on Re u = −1/4).
* No other hypothesis. No new hypothesis structure was introduced; no literature input is assumed. Everything else in the ten files is unconditional, in particular `PhiK_eq_twistSum`, `diagFull_eq_lineInt`, `offSum_bound`, `diagRest_bound`, `twistSum_sub_le`, `differentiableOn_MkExt`, `differentiable_PhiK`, `norm_Mk_le_L4`, the torus Cauchy estimates.

## Verbatim: the main statements

```lean
noncomputable def PhiK (θ : ℝ) (P : Polynomial ℝ) (q : ℕ) [NeZero q] (κ : ℕ) (α β : ℂ)
    (t : ℝ) : ℂ :=
  ∑ χ ∈ (nonprincipal q).filter (fun χ => χ (-1) = (-1) ^ κ),
    LFunction χ (1 / 2 + α + t * I) * LFunction χ⁻¹ (1 / 2 + β - t * I) *
      M θ P q χ (1 / 2 + t * I) * M θ P q χ⁻¹ (1 / 2 - t * I)

noncomputable def MkExt (θ : ℝ) (P : Polynomial ℝ) (q κ : ℕ) (α β : ℂ) (t : ℝ) : ℂ :=
  (lineInt (Dker θ P q κ α β t) 1 - lineInt (Dker θ P q κ α β t) (-1 / 4)) +
    XK κ q α β t * (lineInt (Dker θ P q κ (-β) (-α) t) 1 -
      lineInt (Dker θ P q κ (-β) (-α) t) (-1 / 4))

theorem MkExt_eq_Mk (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) {P : Polynomial ℝ}
    (hP0 : P.eval 0 = 0) {C₀ : ℝ} {q : ℕ} (hq : 2 ≤ q) (hL8 : 8 * C₀ ≤ Lq q) {κ : ℕ}
    (hκ : κ ≤ 1) {α β : ℂ} (hα : ‖α‖ ≤ C₀ / Lq q) (hβ : ‖β‖ ≤ C₀ / Lq q) (hαβ : α + β ≠ 0)
    (t : ℝ) : MkExt θ P q κ α β t = Mk θ P q κ α β t

theorem differentiableOn_MkExt {θ : ℝ} (hθ : 0 < θ) (P : Polynomial ℝ) {q : ℕ} (hq : 2 ≤ q)
    {κ : ℕ} (hκ : κ ≤ 1) (t : ℝ) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ => MkExt θ P q κ p.1 p.2 t)
      {p | ‖p.1‖ < 1 / 8 ∧ ‖p.2‖ < 1 / 8}

theorem thm_twisted (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 1 / 2)
    {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ (q : ℕ) [NeZero q], q.Prime → 8 * C₀ ≤ Lq q → ∀ κ : ℕ, κ ≤ 1 →
      ∀ t : ℝ, |t| ≤ q → ∀ α β : ℂ, ‖α‖ ≤ C₀ / Lq q → ‖β‖ ≤ C₀ / Lq q →
        ‖PhiK θ P q κ α β t - ((q : ℂ) - 1) / 2 * MkExt θ P q κ α β t‖ ≤
          K * (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) +
            (q : ℝ) ^ (3 / 4 + ε))

theorem lemTrivial_small_t (hZ : ZetaRHBounds) {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ < 1 / 2)
    {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ (q : ℕ) [NeZero q], q.Prime → 24 ≤ Lq q → ∀ t : ℝ, |t| ≤ q →
      (∑ χ ∈ nonprincipal q, ‖LFunction χ (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 ≤
        K * (q * Lq q ^ 8 + (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) +
          (q : ℝ) ^ (3 / 4 + ε)) * Lq q ^ 2)) ∧
      (∑ χ ∈ nonprincipal q,
          ‖deriv (LFunction χ) (1 / 2 + t * I) * M θ P q χ (1 / 2 + t * I)‖ ^ 2 ≤
        K * (q * Lq q ^ 8 + (ylen θ q * (q : ℝ) ^ (1 / 2 + ε) * (1 + |t|) ^ (1 / 2 + ε) +
          (q : ℝ) ^ (3 / 4 + ε)) * Lq q ^ 2))
```

`Dker`, `Mk`, `XK`, `lineInt`, `Ssum` are M5a/M5c's (PAPER1-M5c.md, verbatim section). `offSum_bound`, `diagFull_eq_lineInt`, `diagRest_bound` are as in the summary table (verbatim in their files).

## Proofs in brief

* **Expansion** (`PhiK_eq_twistSum`): for each χ of parity κ, `kappa χ = κ` and M5a's `afe_prod` give L(s₁,χ)L(s₂,χ̄) = Σ_p afeTerm(α,β) + 𝒳_κ Σ_p afeTerm(−β,−α); M(1/2+it,χ)M(1/2−it,χ̄) is a finite double sum over h, k; the finite sums over χ, h, k pass inside the tsum over p = (m,n) (`Summable.tsum_finsetSum`, `summable_afeTerm`), and Σ_χ χ(mh)χ̄(nk) = `orthCoef q κ (mh) (nk)` (lem:orth when coprime to q, otherwise every term has a factor χ(0) = 0). For the second sum, 1 − s₂ = s₁(−β), 1 − s₁ = s₂(−α), and the mollifier part is unchanged.
* **Split**: for 1 ≤ h ≤ ⌊y⌋ < q, q ∣ mh ⇔ q ∣ m; c(mh,nk) = (q−1)/2(1_{mh=nk} − 1_{mh=nk, q∣m}) + c'(mh,nk); all three families summable (bounded coefficients, ‖c‖ ≤ q).
* **Diagonal** (helper): mh = nk ⇔ (m,n) = (k'l, h'l), g = (h,k), h = gh', k = gk'; the l-th term is (2πi)^{−1}∫_{(1)}A_{h,k}(u)l^{−(1+α+β+2u)}du with A_{h,k} = b(h)b(k)g_κG(q/π)^u g^{1+α+β+2u}h^{−1−β−u}k^{−1−α−u}/u (cpow identities via exp∘log for positive naturals); Σ_l and ∫ interchanged (`integral_tsum_of_summable_integral_norm`, \|l^{−…}\| = l^{−(3+Re(α+β))}), Σ_l l^{−s} = ζ(s); the finite sum over h, k is S(β+u,α+u).
* **Off-diagonal** (helper): the paper's argument with lem:G (M5b's `lemG_second`) at B = 3, W = y²q(1+\|t\|), c = (C₀/L)log 2W ≤ 4C₀, the factorisation count τ(a) by a rearrangement inequality, the term −1_{κ=0} by lem:G at modulus 1; W^{1/2+ε/2} ≤ y q^{1/2+ε}(1+\|t\|)^{1/2+ε} for θ ≤ 1/2.
* **Restored terms**: q ∣ m and mh = nk force q ∣ n; with m = qm', n = qn', \|(qm')^{−s₁}\| ≤ q^{−1/2}e^{C₀}, 1+\|t\| ≤ 2q gives (1+qm'n'/(1+\|t\|))^{−3} ≤ 8(m'n')^{−3}; reindexing (m',n') ↦ (qm',qn') (`Function.Injective.tsum_eq`); (hk)^{−1/2} ≤ 1.
* **Assembly** (`thm_twisted`): Φ_κ − (q−1)/2 𝓜_κ^ext = (Σ − (q−1)/2D) + 𝒳_κ(Σ* − (q−1)/2D*) + (q−1)/2(R + 𝒳_κR*), an identity of definitions; `twistSum_sub_le` twice, M5a's `exists_norm_XK_le` (q ≥ 3 from L ≥ 8), M5c's `remaining_integral_bound` and (q/2)q^{−1/4}y^ε ≤ q^{3/4+ε}.
* **Holomorphy** (helper): each of the four line integrals is jointly holomorphic in (α,β) on the open polydisc of radius 1/8 by the parametric lemma with a Gaussian majorant uniform in (α,β); 𝒳_κ is holomorphic (Gamma at arguments with positive real part, nonzero denominators); the starred terms by composition with (α,β) ↦ (−β,−α).
* **lem:trivial, \|t\| ≤ q**: Σ_{χ≠χ₀}\|LM\|² = Φ_0(0,0,t) + Φ_1(0,0,t) (parity split, Schwarz reflection `LFunction_inv_conj`, `M_inv_conj` of M3c); ‖Φ_κ‖ ≤ K(qL⁴ + E_t) on ‖α‖,‖β‖ ≤ 1/L by thm_twisted with C₀ = 3 and \|𝓜_κ^ext\| ≪ L⁴ (where \|α+β\| ≥ 1/(2L) directly by \|ζ(1±s)\| ≤ M_Z/\|s\| ≤ 2M_ZL, \|S\| ≪ L³, \|𝒳_κ\| ≪ e^{12}; elsewhere the maximum principle in α on the circle of radius 1/L around α, on which \|α'+β\| > 1/(2L) and \|α'\| ≤ 2/L); the mixed derivative by the torus Cauchy estimate with r = 1/L applied to the entire function Φ_κ.

## Deviations

1. **𝓜_κ is stated through an explicit extension.** `MkExt` is defined as (D_κ − R_κ) + 𝒳_κ(D*_κ − R*_κ), not by the paper's formula; `MkExt_eq_Mk` is the paper's formula for α+β ≠ 0, and `differentiableOn_MkExt` the holomorphy, so `MkExt` is the (unique) holomorphic extension. Consequently the bound of thm:twisted is proved directly on the whole polydisc; the paper's continuity argument (lines 1728-1730) is not needed. `riemannZeta 1` never occurs.
2. **Restored terms ≪ y²/q instead of y/q** (lines 1690-1698): the factor (hk)^{−1/2} is bounded by 1 instead of summed. After the factor (q−1)/2 this is ≪ y² ≤ y q^{1/2} (θ ≤ 1/2), inside the error term of thm:twisted, so the theorem is unaffected.
3. **Proof of the restored-terms bound** does not use the parametrisation l = ql₁ of the paper: it bounds all terms with q ∣ m, q ∣ n.
4. **lem:trivial**: only |t| ≤ q, and only q with L ≥ 24. The paper's "for the finitely many q with L < 24 the sums are bounded on |t| ≤ q by continuity" is not formalised (the only consumer, thm:cont, is a statement as q → ∞). The range |t| > q (partial summation for L(1/2+it,χ) with \|Σ_{n≤u}χ(n)\| ≤ q) is not formalised; it needs the continuation of Mathlib's `LFunction` to Re s > 0 by partial summation, not in the tree. The bounds obtained are qL⁴ (for \|LM\|²) and qL⁶ (for \|L'M\|²) in place of the paper's qL⁸.
5. **"Cauchy's formula in α"** (line 1805) for the bound of 𝓜_κ near α+β = 0 is the maximum principle (`Complex.norm_le_of_forall_mem_frontier_norm_le`), which is what the bound needs.
6. **Holomorphy in two variables**: proved jointly (Fréchet differentiability on ℂ × ℂ) for 𝓜_κ^ext and Φ_κ; the torus Cauchy estimates are stated for separately holomorphic, jointly continuous functions (Osgood's lemma is not in Mathlib), which covers both.
7. **Uniformity and parameters**: `thm_twisted` assumes C₀ ≥ 1 (the paper's "fix C₀ ≥ 1"), q prime with L ≥ 8C₀ (hence q ≥ 3 odd, C₀/L ≤ 1/8), 0 < θ < 1/2, P(0) = 0; P(1) = 1 is not used. `[NeZero q]` is a binder of the statement (needed by Φ_κ; any instance, Subsingleton).

## Junk-value audit

* tsums: `summable_twTerm` (majorant K m^{−19/8}n^{−19/8}) before every interchange or split; the diagonal, rest and off-diagonal families are bounded by it; `offSum_bound` proves summability of every family it sums (rearrangement with the lem:G majorant); the reindexings use `Function.Injective.tsum_eq` with the support inside the range; `diagFull_eq_lineInt` proves summability of the l-series of the norms of the integrals.
* Integrals: integrability of every line integrand is proved (VKer by M5a, A_{h,k}, A_{h,k}ζ, Dker on Re u ∈ {1, −1/4} by Gaussian majorants); `differentiableOn_integral_twh` assumes and the applications prove an integrable majorant.
* cpow at 0: m = 0 or n = 0 gives 0^{−s₁} = 0 with s₁ ≠ 0 (Re s₁ ≥ 3/8), so those terms are genuinely 0 (`twTerm_zero_fst/_snd`); all other bases are positive naturals or q/π, πx > 0.
* riemannZeta 1: not used. On Re u = 1 the argument of ζ has real part ≥ 11/4; on Re u = −1/4 at most 3/4; `MkExt` avoids `Mk` at α+β = 0; `exists_norm_zeta_one_add_le` is stated for s ≠ 0.
* Division by 0: 1/L with L > 0 (q ≥ 2); 1/(2L) ≤ ‖α+β‖ excludes α+β = 0 before `MkExt_eq_Mk` is used; 1/u on lines with \|u\| ≥ 1/4.
* Character values: χ(0) = 0 for q > 1 (M5a's `char_zero_eq_zero`) is used only for the non-coprime case of the character sum.
* `deriv` in `deriv_deriv_PhiK_zero` is computed from `HasDerivAt` (LFunction differentiable for χ ≠ 1), not assumed; in the torus estimate the derivatives are of genuinely holomorphic functions.
* Parenthesisation checked with `set_option pp.parens true` on `thm_twisted`, `lemTrivial_small_t`, `twTerm`, `MkExt`, `orthCoef`, `offSum_bound` (scratch file in the session scratchpad): the error term is (K·((y·q^{1/2+ε})·(1+\|t\|)^{1/2+ε} + q^{3/4+ε})); in `lemTrivial_small_t` the factor L² multiplies the sum of both terms of E_t; `MkExt` is ((D − R) + 𝒳_κ·(D* − R*)); `orthCoef` is ((q−1)/2·(1_{a≡b} + (−1)^κ1_{q∣a+b}) − 1_{κ=0}) on coprime (a,b).

## Verification output

Build (`lake build` in `lean/ZetaGap`, PATH with `~/.elan/bin`, toolchain and Mathlib pin unchanged), 09:42 CET:

```
Build completed successfully (8923 jobs).
```

Warnings in the ten files: style lints only (long lines, a `show`, flexible `simp`, unused section variable / hypothesis names `hC₀` in `diagRest_bound`, `hθ` in one auxiliary lemma), besides the pre-existing lints of other files.

Greps: `grep -nE "sorry|admit|native_decide|^axiom"` over the ten files — no output (exit 1).

Axioms: `#print axioms` on each of the 78 public theorems of the ten files and on `theorem11_of_moments` (scratch file importing `ZetaGap.Paper1`, names by `perl -ne 'print … if /^(@\[[^\]]*\]\s*)?(?:protected\s+)?(?:theorem|lemma)\s+([^\s(`:{\[]+)/'`, run with `lake env lean`), summarised with `sort | uniq -c`:

```
  77 depends on axioms: [propext, Classical.choice, Quot.sound]
   1 depends on axioms: [propext, Quot.sound]
   1 depends on axioms: [propext]
```

Among them, verbatim:

```
'ZetaGap.Paper1.PhiK_eq_twistSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.diagFull_eq_lineInt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.offSum_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.MkExt_eq_Mk' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.thm_twisted' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.lemTrivial_small_t' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.theorem11_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Name clashes: the 103 declaration names of the ten files (including private ones) were grepped as `theorem|lemma|def|abbrev|structure <name>` over `ZetaGap/` of this worktree and, read-only, over the main tree's `lean/ZetaGap/ZetaGap/` at 09:43 CET: no match outside the ten files. Generic helper names carry the suffixes `_twd`, `_two`, `_twh`, `_twc`. The M6d prover is still writing S4 files in the main tree; a fresh check is needed at merge time.

Files changed outside the new files: `ZetaGap/Paper1.lean` only. Not changed: toolchain, Mathlib pin, lakefile, manifest, every other `Paper1/*.lean` file (in particular no S4 file, not `ZetaRH.lean`, not `S4Lindelof.lean`), the vendored `Upstream/`.

## Findings about the paper

No error found in the statements formalised (thm:twisted, its proof steps (i)-(v), lem:trivial for \|t\| ≤ q).

1. Remark (not an error), lines 1661-1670: the diagonal coefficient of lem:orth at a = b is (q−1)/2(1 + (−1)^κ1_{q∣2a}); the second indicator vanishes because q is odd, which follows from L ≥ 8C₀ ≥ 8 (q ≥ e⁸). The paper uses this silently.
2. Remark (not an error), lines 1690-1698: the restored terms are also handled by the cruder bound y²/q (Deviation 2), since y ≤ q^{1/2}; the paper's y/q is correct but more than needed.
3. Remark (not an error), lines 1724-1730: with 𝓜_κ^ext := D_κ + 𝒳_κD*_κ − (R_κ + 𝒳_κR*_κ) the identity and the bound hold on the whole polydisc by definition, so "by continuity" can be dropped; what must be shown is the holomorphy of the four integrals (proved) and the identity 𝓜_κ^ext = 𝓜_κ for α+β ≠ 0 (M5c's residue computation).
4. Remark (not an error), lines 1801-1810: the constant qL⁸ in lem:trivial is generous; the argument gives qL⁴ for \|LM\|² and qL⁶ for \|L'M\|². "Cauchy's formula in α on the circle |α'−α| = 1/L" is used as the maximum principle (Deviation 5).
5. Remark for the plan (not about correctness), lines 1803-1805: the condition \|α\|,\|β\| ≤ 3/L in "S ≪ L³ trivially" needs only the real parts (M5c's `norm_Ssum_le_L3`).

## Points for the hostile statement review

1. `PhiK`: the parity filter is `χ (-1) = (-1) ^ κ` on `nonprincipal q` (χ ≠ 1), as in M5a's `orth`; L at 1/2+α+it and χ⁻¹ at 1/2+β−it; M at 1/2+it and χ⁻¹ at 1/2−it (lines 1634-1639).
2. `MkExt`: check that the starred terms are `Dker` at (−β,−α) (g_κ(u;−β,−α,t), ζ(1−α−β+2u), S(−α+u,−β+u), as line 1703-1705 and M5c), that the lines are 1 and −1/4, and that `MkExt_eq_Mk` really ties it to the paper's 𝓜_κ (M5c's `Mk`).
3. `thm_twisted`: quantifier order (K before q), `[NeZero q]` binder, the range ‖α‖,‖β‖ ≤ C₀/L (norm, as the paper's \|α\|), \|t\| ≤ q, κ ≤ 1 (κ ∈ {0,1}), C₀ ≥ 1, the two error terms; θ < 1/2 is the standing assumption.
4. `orthCoef`: equal to the character sum also when (ab,q) ≠ 1 (`sum_char_eq_orthCoef`), so no case is lost.
5. `twTerm`: the exponents h^{−(1/2+it)}, k^{−(1/2−it)} (from M(1/2+it,χ), M(1/2−it,χ̄)) and m^{−s₁}, n^{−s₂}, 𝒱_κ at mn/q.
6. `lemTrivial_small_t`: the sum is over all χ ≠ χ₀ (both parities); ‖·‖² of the products LM and L'M at 1/2+it; L ≥ 24 restriction (Deviation 4).
7. `differentiableOn_MkExt`: the set is the open polydisc of radius 1/8 in ℂ × ℂ (max norm), for each fixed q ≥ 2, κ ≤ 1, t.
8. `norm_deriv_deriv_le_of_torus_twc`: hypotheses (continuity on the open polydisc of radius R, separate holomorphy, bound on the torus of radius r < R) and the conclusion M/r² for `deriv (fun a => deriv (fun b => f a b) c₂) c₁`.
9. The ∂_α∂_β of the paper is read as `deriv (fun α => deriv (fun β => PhiK … α β t) 0) 0` (`deriv_deriv_PhiK_zero`); thm:cont will consume it in this form.

## What is left

1. **Lemma lem:trivial, \|t\| > q** (lines 1808-1813): L^{(j)}(1/2+it,χ) ≪ (q(1+\|t\|))^{1/2}(log q(1+\|t\|))^j, j ≤ 1, by partial summation; needs L(s,χ) = Σ_{n≤N}χ(n)n^{−s} + s∫_N^∞A(u)u^{−s−1}du on Re s > 0 for Mathlib's `LFunction` (identity theorem from Re s > 1). And the finitely many q with L < 24 (continuity in t on \|t\| ≤ q). Estimate 500-800 lines.
2. **Lemma lem:Ssum(a)** (lines 1564-1570, proof 1593-1646). Not started; unchanged from PAPER1-M5c.md "What is left" item 1. Estimate 1,500-2,500 lines.
3. **Lemma lem:Mstar** (1752-1790): needs lem:Ssum(a); the tools from this session apply directly: `MkExt_eq_Mk` and `differentiableOn_MkExt_fst` (Cauchy in a on unit circles), `norm_deriv_deriv_le_of_torus_twc` for ∂_a∂_b, `exists_norm_zeta_one_add_le` (ζ(1±(α+β)) = ±(L/(a+b))(1+O(1/L)) needs the Laurent expansion, i.e. Z(1+s) = 1 + O(s), available from `differentiable_Zfun` and `Zfun_one`), and the Gamma quotient of 𝒳_κ through the trigamma bound. Estimate 500-800 lines.
4. **Theorem thm:cont** (1816-1866): needs lem:Mstar, lem:trivial (both ranges), lem:stirling(c), lem:weight(b),(c),(f) (M2/M3a). Its conclusion should be stated as Σ_χ M₁(χ), Σ_χ M₂(χ) (Defs/ContourStatement) for the Section 7 assembly (thm:moments, lines 2091-2093). Estimate 600-900 lines.

## Where the time went

Main prover: `S5TwistDefs.lean` two rounds; `S5TwistExpand.lean` four rounds (`split_ifs` splitting nested ifs, the renamed `Summable.tsum_sub`/`tsum_add`, a decidability-instance mismatch from `unfold nonprincipal`); `S5TwistRest.lean` four rounds (`gcongr` side goals on rpow inverses); the assembly first as a scratch file with the helpers' statements as hypotheses, then substituted (two rounds); `S5TrivialPrep.lean` and `S5Trivial.lean` two rounds each (the `conj` notation, `HasDerivAt.comp_const_add`, elaboration of slice compositions). Helpers, in parallel: diagonal (about 12 minutes), off-diagonal (about 10), holomorphy including the joint form (about 16), torus Cauchy (about 6). The decision to stop here: lem:Ssum(a) is larger than what remained of the session, lem:trivial for \|t\| > q needs an L-function continuation not in the tree, and lem:Mstar and thm:cont depend on lem:Ssum(a); nothing unfinished may enter the tree.

## After the statement reviews (17 December 2026)

The two hostile statement reviews of group E (`PAPER1-E-HOSTILE-OPUS.md`, 12 December 2026; `PAPER1-E-HOSTILE-FABLE.md`, 16 December 2026; compared in `REVIEW-COMPARISON-OPUS-FABLE.md`) found no FAIL. Changes (documentation only; no Lean statement changed):

* Line numbers (Opus; Fable had accepted them): the definition of Φ_κ is TeX lines 1634-1639 (display 1636-1638), cited as 1638-1642; the "so that" sentence on Φ_κ(0,0,t) is 1640-1642 (cited 1642-1644); \|𝓜_κ\| ≪ L⁴ is 1803-1805 (cited 1802-1803); Cauchy's formula in α is 1806-1808 (cited 1803-1806). Opus's proposed 1638-1640 for the "so that" clause was itself off and was not used. Also corrected here (same drift, found while applying): "the derivatives ... cost L²" is 1809-1810 (cited 1806-1807), and the ranges of Remarks 4 and 5 and review point 1. The same corrections were made in S5TwistDefs.lean (header, `PhiK`) and S5TrivialPrep.lean (header, `PhiK_zero_zero`, `deriv_deriv_PhiK_zero`, `norm_Mk_le_L4`).
* Fable's remark that the `Mk` docstring range 1643-1647 should be 1645-1647 was checked and not applied: line 1643 ("for α+β ≠ 0,") belongs to the definition and the display opens at 1644.
* Optional docstring note applied: `MkExt_eq_Mk` carries `ZetaRHBounds` (its proof goes through `DK_add_XK_DKstar`), although the identity itself does not need RH (both reviews); harmless, every consumer is under RH. Not applied (optional cleanup that would change a statement): dropping that hypothesis. Not applied (optional): a forward pointer to M5e's `lemTrivial` (Fable).
