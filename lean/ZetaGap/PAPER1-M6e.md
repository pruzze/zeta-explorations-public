Status: 2026-12-12 10:20 CET, by Claude (Opus subagent, the M6e prover) for the coordinator. Not committed (the coordinator commits); not yet reviewed by anyone. No statement or definition of a committed file was changed. The new statements are candidates until a separate hostile statement review. (Update 17 December 2026: committed in fd4ac4a; reviewed in the statement reviews of group C, no FAIL; see the last section.)

# Paper 1 in Lean 4, milestone M6e (partial): Section 4.5, the end

Paper: `after-grh/paper1-arxiv/cgg-family-arxiv.tex` (arXiv edition); line numbers refer to it and were checked with grep for this record ((eq:gen) 1169; 𝒢_f 1183-1185; prop:euler 1188-1209, proof 1211-1254, the bound |Z_p| ≥ ... at 1247; (eq:D1int), (eq:D2int) 1256-1268; the models Z₀^{(ν)} 1269-1274; (eq:H) 1276-1281; Q_ν^{(i)} 1282-1287; lem:scaling 1289-1295, proof 1297-1370, the convexity bound at 1328; prop:Q 1372-1419; thm:principal 1421-1432, proof 1434-1446; the consumer, Theorem 7.2, 2070-2113). Previous record: `PAPER1-M6d.md`.

Scope given by the coordinator, in order: prop:euler, (eq:D1int) and (eq:D2int), lem:scaling, the assembly of thm:principal. Done: prop:euler (all claims); the assembly of thm:principal, conditional on the conclusion of lem:scaling carried as an explicit hypothesis (`ScalingConclusion`); for lem:scaling, an unconditional replacement of the convexity bound (`zetaStrip_bound`), the models Z₀^{(ν)} with (eq:H), and the final rescaling step of its proof (the iterated circle integrals of the models equal L^{ν+1−i}Q_ν^{(i)} with the committed `Q1`, `Q2`). Not done: (eq:D1int), (eq:D2int) and the proof of lem:scaling.

Division of labour: S4EulerDefs, S4Euler, S4ScalingModel and S4Principal by the M6e prover; S4ZetaStrip, S4EulerLocal, S4EulerGf, S4EulerNu, S4ScalingRes by Opus helper subagents working in the session scratchpad on statements fixed in advance by the prover (verbatim; no helper changed a statement). The prover reviewed, built and integrated the helper files.

## Files

| File | Lines | Content |
| --- | --- | --- |
| `ZetaGap/Paper1/S4EulerDefs.lean` (new) | 189 | definitions: e_α, c_α, μe_{w'}, f^{(1)}, f^{(2)} (Mathlib arithmetic functions); local factors f^{(ν)}_p, the values f^{(ν)}(p); 𝒢_f; E_p, E_q; Z^{(ν)} and its local factors Z_p; A_p, A_q, A^{(ν)}; the region ℛ and its interior |
| `ZetaGap/Paper1/S4EulerGf.lean` (new, helper) | 603 | 𝒢_f = ∏_p E_p (`GfEu_hasProd`) |
| `ZetaGap/Paper1/S4EulerNu.lean` (new, helper) | 371 | f^{(ν)} multiplicative, their values at primes, local factors, absolute convergence for Re s ≥ 6/5; the Euler products of Z^{(1)}, Z^{(2)} |
| `ZetaGap/Paper1/S4EulerLocal.lean` (new, helper) | 718 | on ℛ: \|Z_p\| ≥ c, A_p = 1 + O(p^{−7/5}), A_q = 1 + O(q^{−4/5}); A_p = 1 at the point |
| `ZetaGap/Paper1/S4Euler.lean` (new) | 440 | prop:euler: A^{(ν)} absolutely convergent, bounded and holomorphic on ℛ, = 1 + O(q^{−4/5}) at the point; 𝒢_{f^{(ν)}} = Z^{(ν)}A^{(ν)} |
| `ZetaGap/Paper1/S4ZetaStrip.lean` (new, helper) | 190 | \|ζ(s)\| ≤ C(σ₀,δ)(\|t\|+3)^{1−σ₀} for σ ≥ σ₀, \|s−1\| ≥ δ (unconditional) |
| `ZetaGap/Paper1/S4ScalingModel.lean` (new) | 96 | Z₀^{(1)}, Z₀^{(2)}, H₁, H₂ and (eq:H) |
| `ZetaGap/Paper1/S4ScalingRes.lean` (new, helper) | 493 | the basic residue of z^k e^{cz}; the iterated residues of the models = L^{ν+1−i}Q_ν^{(i)} (`scalingRes1`, `scalingRes2`) |
| `ZetaGap/Paper1/S4Principal.lean` (new) | 382 | `ScalingConclusion` (the statement of lem:scaling) and thm:principal from it (`thmPrincipal`) |
| `ZetaGap/Paper1.lean` (umbrella) | +24 | import lines and an M6e header paragraph |

Total 3,482 new lines in nine files, 182 theorems (92 public).

Imports of committed files: `S4DnuDefs` (`Dser`, through it S4Anu, ZetaRH), `S4KLSum` (`exists_totient_inv_le`, in S4EulerGf), `S5Divisor` (divisor bounds, transitively, in S4EulerNu), `Upstream/RvM/ZetaGrowth` and `Upstream/FromPNTPlus/ZetaBounds` (in S4ZetaStrip: `riemannZeta0`, `Zeta0EqZeta`, `ZetaBnd_aux1b`, `norm_riemannZeta_le_of_re_pos`), `S4PrincipalTaylor`, `S4Reduction`, `S4PropQ`, `KernelNearOne`, `KernelBarnes`, `WeightTail` (in S4Principal), `S4Residue`, `Residues`. No S5 file, no `ZetaRH.lean`, no `S4Lindelof.lean` and no committed file was modified.

Names: every new public declaration of the Euler part carries the suffix `Eu` or a prefix (`eulEu_`, `nuEu_`, `gfEu_`); helper-internal lemmas are `private` (`eulLoc_*`, `zStrip_*`, S4EulerGf's) or prefixed. The name `Efac` of S5ZetaInv is not reused (the Euler factor of 𝒢_f is `EfacEu`).

## Statement table

| Paper (lines) | Lean name | Relation to the paper; hypotheses carried |
| --- | --- | --- |
| e_α, c_α = e_α * μ, μe_{w'} (1165, 1176) | `eAFEu`, `cAFEu`, `muEEu` | definitions (e_α(0) = 0) |
| f^{(1)} = c_α * e_β, f^{(2)} = c_α * e_β * e_γ * (μe_{w'}) (1176-1177) | `f1AFEu α β`, `f2AFEu w' α β γ` | definitions |
| f^{(ν)}_p (1179-1182) | `fp1Eu`, `fp2Eu` | definitions; p^{−α}u written p^{−(s+α)} |
| 𝒢_f(s,w) (1183-1185) | `GfEu f q s w` | definition; k, l ≥ 1 coprime squarefree (all such pairs, including multiples of q, as in the paper); the m-sum is M6d's `Dser f l (k*q) s` |
| E_p, E_q (1193-1196) | `EpEu p fp s w`, `EqEu q fq s w`, `EfacEu f q p s w` | definitions; `EfacEu` uses f_p = Σ_a f(p^a)(p^{−s})^a for p ≠ q and f(q) at q |
| "Where 𝒢_f converges absolutely, 𝒢_f = ∏_p E_p" (1192-1196) | `GfEu_hasProd` | the paper's identity, as `HasProd` over `Nat.Primes`, under f(1) = 1, f multiplicative on coprime arguments, q prime, Re(s−1−w) < 0 and Σ τ(n)\|f(n)\|n^{−σ} < ∞; these hypotheses are a sufficient condition for the absolute convergence of 𝒢_f (not equivalent to it), sufficient for every use; no other hypothesis (corrected 17 December 2026; the row read "**exact**") |
| Z^{(1)}, Z^{(2)} (1198-1203) | `Z1Eu`, `Z2Eu`, local factors `Zp1Eu`, `Zp2Eu` | definitions; ζ(1+w−x) written `riemannZeta (1 + w - (s - 1))` |
| "A^{(ν)} = ∏_p A_p" with A_p := E_p/Z_p (1204, 1219) | `Ap1Eu`, `Aq1Eu`, `Aloc1Eu`, `A1Eu` (and ν = 2) | definitions; A^{(ν)} = `∏'` over `Nat.Primes`, the factor at q being A_q = E_q/Z_q with f(q) = `fval1Eu`/`fval2Eu` |
| ℛ (1189-1191) | `InR1Eu s w α β`, `InR2Eu s w w' α β γ` | definition, the paper's; interior `InR1oEu`, `InR2oEu` (defined, not used by a theorem) |
| \|Z_p\| ≥ (1+2^{−4/5})^{−6}(1−2^{−4/5})^5 (1247) | `exists_norm_Zp1Eu_ge`, `exists_norm_Zp2Eu_ge`, `Zp1Eu_ne_zero`, `Zp2Eu_ne_zero` | ∃ c > 0 uniform in p and in ℛ (the proof gives (1/3)^7 resp. (1/3)^{11}, cruder than the paper's constant; the Lean statement does not give the paper's explicit constant) |
| "A_p = 1 + O(p^{−7/5}) uniformly on ℛ" (1248) | `exists_norm_Ap1Eu_sub_one_le`, `exists_norm_Ap2Eu_sub_one_le` | **exact**: ∃ C ≥ 0 absolute, ∀ primes p, ∀ points of ℛ |
| "A_q = 1 + O(q^{−4/5})" (1251-1253) | `exists_norm_Aq1Eu_sub_one_le`, `exists_norm_Aq2Eu_sub_one_le` | **stronger**: uniformly on ℛ (the paper uses it at the point) |
| "A_p = 1 for p ≠ q at the point s = 1, w = w' = α = β = γ = 0" (1206-1207, 1250-1251) | `Ap1Eu_point`, `Ap2Eu_point` | exact (every prime p; the formula for p ≠ q) |
| "A^{(ν)} = ∏_p A_p is an absolutely convergent Euler product" (1204-1205) | `hasProd_A1Eu`, `hasProd_A2Eu` | exact at every point of ℛ, q prime |
| "analytic ... on ℛ" | `differentiableOn_A1Eu`, `differentiableOn_A2Eu` | **form**: for every open U ⊆ ℂ and holomorphic maps z ↦ (s,w,α,β)(z) (resp. six maps) with image in ℛ, z ↦ A^{(ν)} is holomorphic on U. This gives holomorphy in each variable separately on the interior of ℛ and along any holomorphic curve (e.g. w = −w', rescalings). Joint analyticity in several variables is not stated (Deviation 1) |
| "bounded on ℛ" | `exists_norm_A1Eu_le`, `exists_norm_A2Eu_le` | exact: ∃ B ∀ prime q ∀ points of ℛ: ‖A^{(ν)}‖ ≤ B (B = exp(CΣ_p p^{−7/5} + C)) |
| "A^{(ν)} = 1 + O(q^{−4/5}) there" (1207) | `A1Eu_point`, `exists_norm_A1Eu_point_sub_one_le` (and ν = 2) | exact: A^{(ν)} at the point equals A_q at the point, and ‖A^{(ν)} − 1‖ ≤ C q^{−4/5} there |
| "𝒢_{f^{(ν)}} = Z^{(ν)}A^{(ν)}" (1197) | `GfEu_f1_eq`, `GfEu_f2_eq` | exact on a range where 𝒢 converges absolutely and the Euler product of Z^{(ν)} holds, containing the range of (eq:D1int), (eq:D2int): q prime, Re s ≥ 6/5, Re(s−1−w) < 0, \|Re α\|, \|Re β\|(, \|Re γ\|) ≤ 1/10 (and Re w' ≥ −1/10). This contains the range of (eq:D1int), (eq:D2int) (6/5 ≤ Re s ≤ 3/2, Re w = Re w' = 1, small shifts, lines 1256-1259) |
| f^{(ν)} multiplicative; local factors; f^{(ν)}(p); absolute convergence | `isMultiplicative_f1AFEu`, `hasSum_f1AFEu_local` (Re(s+α), Re(s+β) > 0), `f1AFEu_prime`, `summable_f1AFEu` (Re s ≥ 6/5, \|Re α\|, \|Re β\| ≤ 1/10) (and ν = 2: also Re(s+γ) > 0, Re w' ≥ −1/10) | supporting results, proved |
| Euler product of Z^{(ν)} | `hasProd_Zp1Eu`, `hasProd_Zp2Eu` | for all zeta arguments with real part > 1 (Mathlib's `riemannZeta_eulerProduct_hasProd` and `HasProd.inv₀`) |
| "the convexity bound for ζ on Re ≥ 0.85" (1328) | `zetaStrip_bound` | **replacement, unconditional**: ∀ 0 < σ₀ < 1, δ > 0 ∃ C ≥ 0 ∀ s with σ ≥ σ₀, \|s−1\| ≥ δ: \|ζ(s)\| ≤ C(\|t\|+3)^{1−σ₀} (Titchmarsh (2.1.4) with N = ⌊\|t\|⌋, from the vendored PNT+ `riemannZeta0`). Exponent 1−σ₀ instead of (1−σ₀)/2; sufficient for the use (Finding 1). No hypothesis carried |
| Z₀^{(1)}, Z₀^{(2)} (1269-1274) | `Z0m1`, `Z0m2` | definitions |
| (eq:H) (1275-1281) | `eqH1`, `eqH2` | **exact** for x ≠ 0, w ≠ 0, w ≠ x (and w + w' ≠ 0): ∂_β∂_α Z₀^{(1)}\|₀ = 1/x³ − 1/(x²w), ∂_γ∂_β∂_α Z₀^{(2)}\|₀ = −(x+w')(w−x)²/(x⁵w(w+w')) (as iterated one-variable `deriv`s) |
| the basic residue (2πi)⁻¹∮ z^k e^{cz} dz | `scRes_mono` | = `resExp c k` (c^{−1−k}/(−1−k)! for k ≤ −1, 0 for k ≥ 0), any radius r > 0 |
| "the iterated integral over the rescaled circles is the iterated residue with \|w'\|<\|w\|" (1360-1369), with the definition of Q_ν^{(i)} (1282-1287) | `scalingRes1`, `scalingRes2`, `perronKerS4` | **exact**, in the unscaled variables (q^x = e^{Lx}, y^w = e^{θLw}): for θ, L > 0 and radii r₁, r₂ > 0 (and 0 < r₃ < r₂ for ν = 2), (2πi)^{−2}∮_{\|x\|=r₁}x^ie^{Lx}∮_{\|w\|=r₂}K(w)H₁(x,w) = L^{2−i}Q₁^{(i)}(θ,P) and (2πi)^{−3}∮_x x^ie^{Lx}∮_w∮_{\|w'\|=r₃}K(w)K(w')H₂(x,w,w') = L^{3−i}Q₂^{(i)}(θ,P), with K(w) = Σ_j p_jj!(θL)^{−j}e^{θLw}w^{−j−1} (`perronKerS4`); innermost w' (resp. w), then w, then x. Q₁, Q₂ are the committed coefficient extractions of Residues.lean, so this connects them with the paper's contour integrals (M6d review point 9). No hypothesis on P |
| lem:scaling (1289-1295) | `ScalingConclusion θ P` | **a Prop, not proved**: ∀ i ∃ C₁ C₂ C₃ ∀ prime q with L ≥ 40 and 2 ≤ y = q^θ < q, ∀ r ∈ (0,1/2): ‖Res_{s=1}[(s−1)^i q^s 𝒟_ν] − qL^{ν+1−i}Q_ν^{(i)}(θ,P)‖ ≤ C₁qL^{ν−i} + C₂qy^{−1/20}L^{C₃}, ν = 1, 2 (Res = `resCirc` on \|s−1\| = r; 𝒟_ν = M6d's `calD θ P q D1c`, `calD θ P q (D2c θ P q)`; Q_ν^{(i)} = the committed `Q1`, `Q2`; L^{ν+1−i} as `zpow`). Weaker than the paper in that C₂, C₃ may depend on i (their dependence on θ, P is allowed by the paper's convention, lines 360-361; corrected 17 December 2026, the row said "the paper: C absolute"); RH is not part of the Prop |
| thm:principal (1421-1432) | `thmPrincipal` | **conditional**: hypotheses `ZetaRHBounds`, `ScalingConclusion θ P`, 0 < θ < 1, P admissible. Conclusion: ∃ C₁ ≥ 0, ∃ C₂ : ℝ → ℝ (≥ 0), ∀ A, ∃ q₀, ∀ ε ∈ (0,1/16], ∀ prime q ≥ q₀, σ admissible for T (0 < σ, 0 < T), T ≤ L^A: ‖Main₁ − (q−1)𝔪(w)(L²/2 − L log y ∫₀¹P)‖ ≤ C₁q𝔪(w)L log(T+e⁴) + C₂(ε)𝒦q^{1/2+ε} and ‖Main₂ − (q−1)𝔪(w)L³Q₂^{(0)}(θ,P)‖ ≤ C₁q𝔪(w)L² log(T+e⁴) + C₂(ε)𝒦q^{1/2+ε}. Quantifiers: C₁ before A (O_{θ,P}), q₀ after A (q₀(θ,P,A)), C₂ a function of ε chosen before A and q₀ (O_{ε,P}; may also depend on θ, which is fixed first) |
| "Res Ŵq^s𝒟_ν = Σ_{i≤4}Ŵ^{(i)}(1)i!^{−1}Res[...]... the sum is 𝔪qL^{ν+1}[Q_ν^{(0)} + O(log(T+e⁴)/L)]" (1435-1444) | `principal_combine`, `principal_nu`, `principal_pow_le`, `principal_eventually` | the arithmetic of the proof: ℓ^iL^{n−i} ≤ ℓL^{n−1} for ℓ = log(T+e⁴) ≤ L; the term y^{−1/20}L^C absorbed for q ≥ q₀(θ,P) (L^b ≤ q^{θ/20}); L ≥ 40, y ≥ 2 and L^A + e⁴ ≤ q for q ≥ q₀ |

Nothing is weaker than the paper except: the form of analyticity of A^{(ν)} (Deviation 1), the constants of `ScalingConclusion` (Deviation 3), C₂'s possible dependence on θ in `thmPrincipal`, y ≥ 2 (from `propReduction`), and (added 17 December 2026) the inherited `Admissible` of `thmPrincipal`, whose c₂ = 600 (the paper's c₂ is about 29.3) makes it stronger than the paper's admissibility (WeightTail.lean:300-303).

## Verification

Build (`lake build` in `lean/ZetaGap`, PATH with `~/.elan/bin`, toolchain and Mathlib pin unchanged):

```
Build completed successfully (8933 jobs).
```

The new files build without errors or warnings (`lake env lean` on each prints nothing); the `error:` text in the build log is the pre-existing docstring lint warning in `ZetaGap/Upstream/Analytic/Stirling.lean:61`, and the "ring failed, use ring_nf" information messages come from pre-existing files.

Greps (`grep -nE "sorry|admit|native_decide|^axiom"` over the new files and `ZetaGap/Paper1.lean`): no output, exit status 1.

Axioms: scratch file `ax_m6e.lean` in the session scratchpad (outside the tree) importing `ZetaGap.Paper1`, with `#print axioms` for every public theorem of the new files (names by `grep -oE "^(@\[[^]]*\] *)?(private )?(theorem|lemma) [^ ]+"`, private ones excluded since `#print axioms` cannot name them; they are covered by the public theorems that use them) and for `theorem11_of_moments`, run with `lake env lean`: 93 lines, all `[propext, Classical.choice, Quot.sound]` (full output: scratchpad `ax_m6e_out.txt`). Main names:

```
'ZetaGap.Paper1.GfEu_hasProd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.exists_norm_Ap2Eu_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.hasProd_A1Eu' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.exists_norm_A2Eu_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.differentiableOn_A2Eu' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.exists_norm_A2Eu_point_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.GfEu_f1_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.GfEu_f2_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.zetaStrip_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.eqH2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.scalingRes1' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.scalingRes2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.thmPrincipal' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZetaGap.Paper1.theorem11_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Parenthesisation: `#print` of `EpEu`, `EqEu`, `GfEu`, `Zp1Eu`, `InR1Eu`, `ScalingConclusion` and `#check` of `thmPrincipal`, `GfEu_f2_eq`, `eqH2`, `zetaStrip_bound` with `set_option pp.parens true` (scratch file `pp_m6e.lean`, output `pp_m6e_out.txt`): E_p = ((f_p·(1 − p^{(s−1)−w})) + (p^{(s−1)−w}·(p/(p−1)))); E_q = ((1 + (q^{(s−1)−w}/(q−1))) − (q^{(−1)−w}·f(q))); 𝒢_f's summand (((μ(l)·k^{(s−1)−w})/φ(k))·l^{(−1)−w})·D(s;l,kq); in `ScalingConclusion` ‖Res − ((q·L^{2−i})·Q₁(i))‖ ≤ ((C₁·q)·L^{1−i}) + (((C₂·q)·y^{−1/20})·L^{C₃}); in `thmPrincipal` the main terms ((q−1)·𝔪)·((L²/2) − ((L·log y)·∫P)) and (((q−1)·𝔪)·L³)·Q₂(0), the errors ((((C₁·q)·𝔪)·L)·log(T+e⁴)) + ((C₂(ε)·𝒦)·q^{1/2+ε}). As in the paper.

Trust boundary for Section 4.5 after M6e: `ZetaRHBounds` (lem:zetaRH) and, for thm:principal only, `ScalingConclusion θ P` (the unproved lem:scaling). prop:euler, `zetaStrip_bound` and (eq:H) carry no hypothesis. No new hypothesis structure for a literature input was introduced. The overall boundary `theorem11_of_moments : MomentsInput → Theorem11` is unchanged (the Theorem 7.2 assembly, M7, is not touched).

Files outside the new files: only the umbrella `ZetaGap/Paper1.lean`. Scratch files are in the session scratchpad.

## Deviations

1. **Analyticity of A^{(ν)} on ℛ** is stated as holomorphy along holomorphic parametrisations of open sets mapped into ℛ (`differentiableOn_A1Eu`), not as joint analyticity on an open subset of ℂ⁵ resp. ℂ⁶: Mathlib has the one-variable theorem for locally uniform limits (`TendstoLocallyUniformlyOn.differentiableOn`) but no several-variable version and no Osgood lemma. The uses in lem:scaling (Cauchy integrals in α, β, γ on circles, line shifts in w and w', Cauchy's estimate on a polydisc applied one variable at a time) need only this form. Since the bound ‖A_p − 1‖ ≤ Cp^{−7/5} holds on the closed region ℛ, the parametrised open set may be any open U whose image lies in ℛ.
2. **Local factors.** p^{−α}u is written p^{−(s+α)}; f_p in `EfacEu` is Σ_a f(p^a)(p^{−s})^a. A^{(ν)} is a `tprod` over `Nat.Primes` of a factor that is A_q at p = q, the paper's ∏_p A_p.
3. **`ScalingConclusion`** (lem:scaling as a hypothesis of `thmPrincipal`): the constants C₁, C₂, C₃ may all depend on θ, P and i (the paper: C₁ = O_{θ,P}; the second error O(qy^{−1/20}L^C) carries no subscript, but the paper does not say that its implied constant or its exponent C is absolute, and by the convention of lines 360-361 implied constants may depend on θ and P, so the dependence of C₂, C₃ on θ, P is not a weakening; the dependence on i is. Corrected 17 December 2026: this item said that the paper's C₂ and C₃ are absolute); the residue is `resCirc` for every r ∈ (0,1/2) (as in M6d); y ≥ 2 is required; RH is not part of the Prop (a proof would assume `ZetaRHBounds`). The consumer `thmPrincipal` uses only i ≤ 4.
4. **thm:principal**: θ < 1 instead of the standing θ < 1/2 (only y < q is used); C₂ is a function of ε fixed before A and q₀ and may depend on θ; σ admissible for T, as in M6d.
5. **The convexity bound** of line 1328 is replaced by `zetaStrip_bound` (Finding 1); it is not carried as a hypothesis.
6. **(eq:H)** is stated with iterated one-variable derivatives at 0 and the nondegeneracy x ≠ 0, w ≠ 0, w ≠ x (w + w' ≠ 0), where the paper's rational functions are defined.
7. **`perronKerS4`**: the name `perronKer` is taken by S5Perron (a different kernel); the helper's statement used `perronKer` and was renamed by the prover to `perronKerS4` (a renaming only).

## Paper findings

None that are errors.

1. Remark (not an error), line 1328: "the convexity bound for ζ on Re ≥ 0.85" can be replaced by the elementary bound |ζ(σ+it)| ≪_{σ₀} (|t|+3)^{1−σ₀} for σ ≥ σ₀ (`zetaStrip_bound`). In the bound (|w|+3)^{1/4}(|w'|+3)^{1/4} of lines 1328-1330 the w-dependent numerator factors are ζ(1+w−x) (real part ≥ 0.95 − 1/(4L)), ζ(1+w) (≥ 0.95) and ζ(1+w+w') (≥ 0.9) on the lines Re w = Re w' = −1/20; with exponent 1−σ₀ these contribute at most (0.05 + 1/(4L)) + 0.05 + 0.1 ≈ 0.21 in |w| (and 0.1 in |w'| from ζ(1+w+w'), using (|w|+|w'|+3)^a ≤ (|w|+3)^a(|w'|+3)^a), which together with the (|t|+3)^ε factors of lem:zetaRH for the denominator factors stays below 1/4 for small ε; and any total exponent below 1 suffices for absolute convergence against |w|^{−2}|w'|^{−2}.
2. Remark, lines 1183-1185 with 1256-1259: 𝒢_f sums over all coprime squarefree k, l, including multiples of q (the E_q factor accounts for them); the restriction kl ≤ y < q of 𝒟_ν is produced by the Perron integral for b(kl). Consistent; confirmed by `GfEu_hasProd`.
3. Checked: the three-case derivation of E_p and E_q (1211-1220) (by `GfEu_hasProd`, a full proof); the first-order cancellation E_p − Z_p = O(p^{−7/5}) (1222-1249) (by `exists_norm_Ap1Eu_sub_one_le`; a numerical check found sup_ℛ p^{7/5}|A_p − 1| ≈ 570 at p = 2, decreasing in p); A_p = 1 at the point (1250-1251); A_q = 1 + O(q^{−4/5}) (1251-1253); (eq:H) (1275-1281); the arithmetic of the proof of thm:principal (1435-1446), including that the y^{−1/20}L^C term is absorbed for q ≥ q₀(θ,P) and that log(T+e⁴) ≤ L for q ≥ q₀(A).

## What is left

* **(eq:D1int), (eq:D2int)** (lines 1256-1268): (eq:gen) (a₁ = ∂_α∂_β(c_α * e_β)|₀, a₂ = ∂_α∂_β∂_γ(c_α * e_β * e_γ * b)|₀) at the level of Dirichlet series, differentiation under 𝒢 (absolutely and locally uniformly convergent), the Perron formula for b in w and w' (M5b's `Phat`, `lineInt_cpow_mul_Phat` should serve), the interchange with the k,l-sum, and the analytic continuation in s to 0 < |s−1| ≤ 1/20 with Re w = Re w' = 1 (uses `GfEu_f1_eq`, `differentiableOn_A1Eu`, and under RH 1/ζ(s) near s = 1).
* **Lemma lem:scaling** (lines 1297-1370): the line shifts in w' and w to Re = −1/20 (bounds: `zetaStrip_bound`, `ZetaRHBounds`, `exists_norm_A2Eu_le`), the residue at w = −w', the Cauchy integrals in α, β, γ on circles of radius 1/(8L), Z^{(ν)} = Z₀^{(ν)}(1 + O(1/L)) on the circles (ζ(1+z) = 1/z + O(1) near 0), A^{(ν)} = 1 + O(1/L) + O(q^{−4/5}) by Cauchy's estimate (`exists_norm_A2Eu_le`, `exists_norm_A2Eu_point_sub_one_le`), (eq:H) (`eqH1`, `eqH2`), and the final rescaling (done: `scalingRes1`, `scalingRes2`). Its conclusion is `ScalingConclusion`; once proved under `ZetaRHBounds`, `thmPrincipal` becomes unconditional modulo `ZetaRHBounds`.
* The Theorem 7.2 assembly (M7) consuming `thmPrincipal`, `lam_eq_of_Q2`, `Q1_zero_admissible`.
* The hostile statement review of the new files.

## Points for the hostile statement review

1. **`ScalingConclusion` against lines 1289-1295**: the residue, the factor q (not (q−1)/q), the exponents L^{ν+1−i} and L^{ν−i} as `zpow` with i up to 4, Q_ν^{(i)} as the committed `Q1`, `Q2` (whose agreement with the paper's iterated residues for i ≥ 1 is now proved for every i by `scalingRes1`, `scalingRes2`, in the form "iterated residue of x^ie^{Lx}K(w)H_ν")), and the dependence of C₂, C₃. A wrong `ScalingConclusion` would make `thmPrincipal` vacuous or useless; it must be a true statement.
2. **`thmPrincipal` against lines 1421-1432 and its consumer (2085-2113)**: the main terms (q−1)𝔪(w)(L²/2 − L log y ∫P) and (q−1)𝔪(w)L³Q₂^{(0)}(θ,P), the quantifier order (C₁; ∀A ∃q₀; C₂(ε)), and whether the consumer (which fixes ε with 8ε < 1/2 − θ) can use this order.
3. **`GfEu`** against lines 1183-1185: the weight μ(l)k^{s−1−w}φ(k)^{−1}l^{−1−w}, the k, l range, the m-sum coprime to kq, and the hypotheses of `GfEu_hasProd` (Re(s−1−w) < 0 and Σ τ(n)|f(n)|n^{−σ} < ∞ as the rendering of "where 𝒢_f converges absolutely").
4. **`EpEu`, `EqEu`, `EfacEu`** against lines 1193-1196 (the pp output above).
5. **`Zp1Eu`, `Zp2Eu`, `Z1Eu`, `Z2Eu`** against lines 1198-1203: which factors are in the numerator and which in the denominator; ζ(1+w−x) as `riemannZeta (1 + w - (s - 1))`.
6. **`InR1Eu`, `InR2Eu`** against lines 1189-1191.
7. **The analyticity form** (Deviation 1): whether holomorphy along holomorphic parametrisations is enough for every use in lem:scaling, in particular Cauchy's estimate "on a polydisc of radius 1/10" (line 1352), which the formalisation would do one variable at a time.
8. **`GfEu_f1_eq`, `GfEu_f2_eq`**: the range (Re s ≥ 6/5, Re(s−1−w) < 0) and whether it covers the range used in (eq:D1int) (6/5 ≤ Re s ≤ 3/2, Re w = 1).
9. **`zetaStrip_bound`** (Finding 1): the claim that exponent 1−σ₀ suffices for lines 1328-1330.
10. **`eqH1`, `eqH2`**: the order of the iterated derivatives and the nondegeneracy hypotheses.

## After the statement reviews (17 December 2026)

The two hostile statement reviews of group C (`PAPER1-C-HOSTILE-OPUS.md`, 12 December 2026; `PAPER1-C-HOSTILE-FABLE.md`, 16 December 2026; compared in `REVIEW-COMPARISON-OPUS-FABLE.md`) found no FAIL. Changes (documentation only; no Lean statement changed):

* `GfEu_hasProd` was called "exact"; its τ-weighted summability hypothesis is a sufficient condition for the absolute convergence of 𝒢_f, not equivalent to it (both reviews). Row corrected.
* Deviation 3 said that the paper's constants C₂, C₃ in lem:scaling are absolute. Under the paper's convention (lines 360-361: implied constants depend at most on θ, P, A, T₀) they may depend on θ and P, so only the dependence on i is a deviation (Opus; Fable and this record had read them as absolute). Corrected here and in the docstring of `ScalingConclusion` (S4Principal.lean). The paper needs no change.
* The `Admissible` caveat (c₂ = 600, groups A and B) added to the sentence below the statement table, for `thmPrincipal`.
* Wording of the rows for \|Z_p\| (the Lean statement does not give the paper's explicit constant) and for `GfEu_f1_eq` (a range containing that of (eq:D1int), (eq:D2int)) (Fable).
* Fable's remark that the "stronger" label of `exists_norm_Aq1Eu_sub_one_le` (uniform on ℛ) is wrong was checked and not applied: prop:euler states A^{(ν)} = 1 + O(q^{−4/5}) at the point (lines 1207-1208); only the proof's justification mentions ℛ, so "stronger" is defensible.
* Docstring of `Ap1Eu_point`: it is the p ≠ q formula `Ap1Eu` evaluated at every prime p (Fable, optional).
* `MomentsInput.moments` supplies `RiemannHypothesisStrip`, not `ZetaRHBounds` (Opus): correct at the reviewed commit and superseded by M8 (`zetaRHBounds_of_GRH`); nothing to change.
* Not applied (optional cleanup that would change a statement): dropping `ZetaRHBounds` from `exists_zetaReg_local` (both reviews).
