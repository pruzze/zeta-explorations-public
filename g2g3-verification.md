# Hostile verification of the G2/G3 closures

**Date:** 17 August 2026.
**Scope:** adversarial re-derivation of every displayed computation in
`g3-diagonal-import.md` (claimed CLOSED, 0.85) and `g2-weight-import.md`
(claimed CLOSED, 0.9), against `latex/family-theorem.tex` (Version 1.9-draft)
and a fresh `pdftotext -layout` extraction of the pinned v1
`claude-2026-more-than-two-thirds.pdf`. All numerics independently recomputed
(mpmath, 30 digits). No tex file edited; `experiment-5.4/` untouched.

**Provenance check (both files).** SHA-256 of the repo PDF recomputed:
`6792988e6cd0e17690621ce898abd5d534f98407741bc7cb14bbe7d07c77d72f` — matches
both files' records. My fresh extraction (poppler 26.04.0) reproduces the
cited `src:` line numbers exactly: Lemma 5.1 at src:812, (5.10) at src:1077,
the "**D.**" paragraph at src:1089, (5.6) at src:941, the α-bound
`|α_n^±| ≤ πbL` at src:1114, μ_χ at src:1471, the §7.3 transfer sentence at
src:1479–1488, (2.14)–(2.15) at src:396–408, (5.12)–(5.13) at src:1189–1198.
Every quoted source passage was found verbatim where cited. The `tex:` line
references (A5 at 269, lem:trace Step 2 at 1120–1123, notation paragraph
1323–1347, lem:offdiag 1349–1354, (5.6) adoption 1655–1657, (R5) 1728–1740,
G2 paragraph 1824–1868, G3 paragraph 1870–1909, B.3 Step 0 at 2421–2434,
Step 6 at 2523–2534) all check out.

---

## G3 — `g3-diagonal-import.md`

### Part A (O_q of Lemma 5.1): the vacuity argument is airtight in scope

Re-read of the source's Lemma 5.1 (src:812–830): stated "For x ≥ 2" with no q
anywhere; (5.1) upper bounds and (5.2) asymptotics with absolute constants
(partial summation from ψ(x) ∼ x and Mertens), exactly as the file reports.
The §7.3 O_q(·) (src:1479–1480) consists precisely of the terms removed by
the coprimality restriction |Λ(n)χ(n)| = Λ(n)1_{(n,q)=1}, i.e. n = p^j, p|q.

- **Vacuity under A5, prime q:** n ≤ X, Λ(n) ≠ 0, (n,q) > 1, q prime forces
  n = q^j with j ≥ 1 (j = 0 gives n = 1, where Λ(1) = 0 and (1,q) = 1),
  hence n ≥ q > 2X > X — contradiction. Restricted and unrestricted sums
  coincide on [1,X]; the additional q-error is identically zero. Checked
  against A5 as actually stated (tex:269: λl < ℓ − log2, i.e. X < q/2) and
  B.3 Step 0 (tex:2421–2434). **Airtight.** Note the precise reading: the
  *transfer* error is zero; Lemma 5.1's own absolute O(log x), O((log x)²)
  remain, which the file states correctly.
- **Upper bounds (5.1):** nonnegative terms, restricted ≤ unrestricted,
  constants verbatim. Correct.
- **Prime q without A5:** removed masses ≤ 2(log q)²/q (plain) and
  ≤ 2L(log q)²/q (L-weighted). Correct as displayed.

**Correction A-1 (composite-q robustness note — beyond article scope).** The
paragraph "Robustness beyond the article's scope" claims the removed mass
≤ 2(log q)² is "relatively O((log q)²/L³) = O(1/log q) against the main term
(log X)³/6". This is wrong as written: the cubic main term belongs to the
*L-weighted* formula, whose removed mass carries an extra factor up to L
(weight log X − log n ≤ L), giving relative error O((log q)²/L²) = O(λ⁻²) =
**O(1)** with the file's own crude bound — which does *not* vanish. (The
displayed rate compares the unweighted removed mass against the weighted main
term.) Composite-q uniformity is salvageable, but only via the sharper
Mertens bound Σ_{p|q}(log p)²/(p−1) ≪ (loglog q)² (worst case q primorial),
which the file neither states nor proves. Since the article's scope is prime
q with A5, this does not reopen (G3); but the robustness claim as justified
is broken and should be repaired or dropped.

### Part B (O(τ⁻²) in μ_χ): confirmed, constants independently recomputed

- **Algebraic cancellation:** μ_χ(τ) − (1/2π)log(q|τ|/2π) =
  (1/2π)[Re ψ(1/4 + κ/2 + iτ/2) − log(|τ|/2)] — exact, q-free, two-valued in
  κ. Verified against the source's μ_χ definition (src:1471) and the tex's
  (tex:1080–1084); internal consistency (the source's own asymptotic claim)
  pins the 1/2π as multiplying the whole bracket. **Confirmed.**
- **Sup:** independently recomputed, sup_{|τ|≥1,κ} τ²|rem| =
  **0.0298048** attained at τ = 1, κ = 0 (κ = 1 branch: 0.013329; large-τ
  limit 0.006631 — no interior competitor on a 0.2%-ratio grid to 5000 plus
  0.001-step refinement on [1,3]). The file prints "0.02981…" — last digit
  misrounded (correct: 0.02980…); the working bound 0.0299·τ⁻² and the
  article's B.3 Step 6 "≤ τ⁻²" (33.6× margin) both **hold**.
- **Asymptote:** recomputed from Stirling, coefficient
  (1/2π)(2a² − 2a + 1/3) with a = 1/4 + κ/2; 2a² − 2a + 1/3 = −1/24 at both
  a = 1/4 and a = 3/4; τ²·rem → −1/(48π) = −0.0066315 numerically at
  τ = 10², 10³, 10⁴, both parities. **Confirmed, both parities.**
- **ψ(1/4) = −γ − 3log2 − π/2 = −4.22745…** recomputed exactly. Confirmed.
- **Exact integral:** ∫_T^{2T} log(qτ/2π)dτ = T(l + 2log2 − 1) = Tℓ₁,χ
  verified symbolically and numerically (including q = 10⁴³). Exact.
- **First (2.10)-analogue:** ∫_T^{2T}μ_χ = (T/2π)ℓ₁,χ + O(1/T) with
  |∫rem| ≤ 0.0299(1/T − 1/2T) — verified (numerical value ≈ 3.3·10⁻⁴/T,
  well inside). Holds at any T ≥ 1. **Confirmed.**

**Correction B-1 ("at any T ≥ 1").** The *second* (2.10)-analogue does not
hold at any T ≥ 1 as the file asserts. Recomputation:
∫_T^{2T}μ_χ² = (T/4π²)ℓ₁,χ² + T(1 − 2log²2)/4π² + O(l/T) + O(T⁻³)
(the constant 1 − 2log²2 = 0.03906 verified by quadrature). Folding the
cross term O(l/T) into (T/4π²)ℓ₁,χ²·O(ℓ₁,χ⁻²) requires l ≪ T²; at fixed
T with q → ∞ the claim fails. In the theorem's regime T = (log q)^{2+ε₀}
one has l/T² ≍ (log q)^{−3−2ε₀} → 0, so the closure is unaffected — but the
sentence "at any T ≥ 1 — the polylog window imposes no extra condition here
beyond T → ∞" should be weakened to T² ≫ ℓ₁,χ (or T ≥ T₀ with the polylog
window quoted).

### Part C (l vs ℓ₁,χ): identity exact, absorption verified

- m(λ₁) − m(λ) = ((2log2−1)/L)(1 − λλ₁/3): re-derived symbolically
  (1/λ₁ − 1/λ = (ℓ₁,χ − l)/L; λ₁ − λ = −(2log2−1)λλ₁/L) and confirmed
  numerically to ~10⁻³² at log q ∈ {10², 10³, 10⁶}. **Exact.** Positive for
  λλ₁ < 3 ⊇ λ ≤ 1. Sign analysis correct: m decreasing on (0,√3), ℓ₁,χ > l
  ⟹ λ₁ < λ ⟹ m(λ₁) > m(λ); writing m(λ) overstates H = 2 − m —
  **anti-conservative, as the file says.**
- Endgame numbers: at log q = 100, ε₀ = 0.05, λ = 1 − 1/loglog q: shift
  = 3.65·10⁻³ (file: "3.5·10⁻³" — right order; exact value depends on ε₀),
  margin 1/loglog q = 0.217, ratio ≈ 1/60 — "two orders below" is slightly
  generous (1.8 orders) but the absorption is real, and the shift is indeed
  below l/T ≍ (log q)^{−1−ε₀}? No — the file correctly places it *above*
  l/T and *below* (log q)^{−ε₀}; at the (log q)^{−1} scale as stated. The
  asymptotic form "≈ 0.26/log q" holds as λ → 1 (0.2575/L, L/log q → 1);
  at log q = 100 the actual is ≈ 0.37/log q — the "≈" is doing some work,
  but the comparison against the margin uses the exact value. Acceptable.
- The proposed repair (state the coefficient at λ₁) is exactly the source's
  own (5.13) device — verified at src:1189–1198, which prints
  λ₁ = L/ℓ₁ = λ(1 − (2log2−1)/ℓ₁) and evaluates the ratio at F(λ₁). The
  identity (TL/2π)(ℓ₁,χ² + L²/3) = L²m(λ₁)·(T/2π)ℓ₁,χ re-derived: exact.
  H C¹ near 1, H′(1) = 2/3, H(1) = 2/3: verified. **Confirmed.**

### Part D (exhaustiveness, F6-independence)

- The source's §7.3 sentence itself routes all prime-side q-dependence
  through the two channels (coefficients via |a_n| only — "enter Lemma 5.2
  and all other bounds only through |a_n|", src:1480–1483 — and μ_χ). Read
  of the §5.4 proofs concurs: D uses (5.9) (q-free Fourier inversion),
  Σa_n² ≪ L², window integrals; O₂ uses (5.1) + ∫Φ²; O₁ uses
  Montgomery–Vaughan (q-free) + α-bounds + (5.3). Prop 5.5/5.7 are μ/window
  facts. **No hidden q found**; the file's own caveat (a completeness claim
  over another's proofs) remains the right epistemic label. Note one
  *zero-side* ≪_q in §7.3(ii) (N_χ(t+1) − N_χ(t) ≪_q log(t+3)) — outside
  the prime-side/diagonal import that (G3) declares, and handled by the
  article's own zero-side apparatus; correctly out of scope.
- **F6-independence:** solid, and in fact stronger than claimed. Even
  ignoring every envelope estimate of B.6, one integration by parts gives
  |Φ(x)| ≤ ‖(φ²)′‖₁/|x| = 2/|x| (total variation of the 0→1→0 flat-top is
  2, envelope-free), whence ∫Φ²(|x| + T·1_{|x|>T})dx ≪ log(LT) ≪ log L in
  the polylog window — not merely the file's crude ≪ L². D's error stays
  O(L² log L); no dependence on the F6 repair. **Confirmed.**

### G3 proposed wording

Claims match what is established, with two qualifications: (i) "the source's
(2.8)–(2.10) hold with ℓ₁ → ℓ₁,χ uniformly in q" — (2.8) also contains
μ′(τ) ≪ |τ|⁻¹, monotonicity and the lower bound, which the file never
explicitly verifies; they *do* follow trivially from the same q-free
structure (the τ-dependent part of μ_χ is q-free, so every τ-statement
transfers with q-free constants), but a one-line remark to that effect
belongs in the record. (ii) "≪ (log q)² absolutely without it [A5]" is
correct for prime q (removed masses carry 1/q); it should not be read as
covering composite q, where the file's own justification is the broken
rate of Correction A-1. The editorial instructions (three open-count sites,
lem:diag Import-status trim) are consistent with the tex as it stands.

### G3 verdict: **CLOSED WITH CORRECTIONS**

The three declared obligations (a), (b), (c) of tex:1870–1909 are genuinely
discharged for the article's scope (prime q, χ ≠ χ₀, A5, T = (log q)^{2+ε₀});
every load-bearing computation re-derived and confirmed. Corrections to
record: **A-1** (composite-q robustness rate O((log q)²/L³) is wrong; needs
the Mertens refinement or deletion), **B-1** ("at any T ≥ 1" false for the
second-moment analogue; needs T² ≫ ℓ₁,χ), plus the 0.02980-vs-0.02981
rounding nit. None touches the closure itself.

---

## G2 — `g2-weight-import.md`

### §1–2 (normalisation and the derivation of (5.10)): confirmed

- The article's P_{X,χ} (tex:1086–1088) at χ = 1 is the source's P_X
  (src:1084, inside Prop 5.6's proof): same −1/2π, same a_n. The (5.6)
  adoption (tex:1655–1657) is as described. Window constants: source (2.14)
  gives **b := L⁻¹∫φ⁴ with 1 − 2w/L ≤ b ≤ a ≤ 1** (src:398) and (2.15)
  gives **∫Φ² = 2πg(0) = 2πbL** (src:~404) — both verified in the PDF, and
  the Plancherel step re-derived (Φ = \widehat{φ²} ⟹ ∫Φ² = 2π∫φ⁴; g(0) =
  ∫φ⁴ = bL). Confirmed.
- Expansion re-derived independently: with a_n real, the four products pair
  into conjugates and P_χ(τ)P_χ(τ′) = (1/2π²)Re Σ a_n a_m[χ̄(n)χ(m)
  n^{iτ}m^{−iτ′} + χ̄(n)χ̄(m)n^{iτ}m^{iτ′}] — outer constant **1/(2π²)**.
  Substitution τ = τ′ + x, range [T + x⁻, 2T − x⁺], empty for |x| ≥ T,
  Jacobian 1: all exact, and the χ = 1 specialisation coincides *verbatim*
  with the source's printed (5.10) at src:1077–1088 (same limits, same
  constant). **Confirmed by derivation and against the PDF.**
- Character average: avg over the q − 2 non-principal χ (q prime) gives
  [φ(q)1_{m≡n(q)} − 1]/(q−2) and [φ(q)1_{mn≡1(q)} − 1]/(q−2) — pure
  orthogonality, matches tex B.3 Step 1. On-class coefficient exactly 1;
  parity-resolved variants reach (q−1)/(q−3) = 1 + O(1/q). Class/frequency
  assignment (χχ̄ → ratio → m ≡ ±n; χχ → product → mn ≡ ±1) confirmed,
  consistent with the 15/8-corrected lem:offdiag.

### §3 (inner integrals): confirmed

|∫_a^b e^{iθτ}dτ| ≤ min(b − a, 2/|θ|) is elementary and correct;
b − a = T − |x| ≤ T. Same-sign: n, m ≥ 2 (a_1 = 0), θ = log(nm) ≥ log 4;
on mn ≡ ±1 classes mn ≥ q − 1 so the 2/log(nm) branch is active for
T ≥ 1, q ≥ 11. Both displayed bounds hold; they also cover the m = n,
m² ≡ ±1 same-sign diagonal that lem:offdiag treats separately.

### §4 (outer constant, both routes): confirmed — but the routes share inputs

- Route 1: (1/2π²)·∫Φ²·(inner bound)·(class coeff) = (bL/π)·(inner
  bound)·(1 + O(1/q)). Verified.
- Route 2 (source's O₁): |α_n^±| ≤ ∫_0^∞Φ² = πbL (src:1114; requires Φ²
  even — holds for the even window), per-pair
  (1/2π²)(1/|θ|)·2·(2πbL) = (bL/π)(2/|θ|). Verified. (The file's display
  has a copy typo — "(|α⁺ + α⁻| + |α⁺ + α⁻|)" repeats one combination; the
  source's two combinations are α_m^+ + α_n^− and α_n^+ + α_m^−. Arithmetic
  unaffected.)
- **Caveat on "independence":** the two routes are *not* genuinely
  independent. Both consume exactly the same two inputs — the Plancherel
  value ∫Φ² = 2πbL (route 2 via its halves) and the 2/|θ| oscillation
  bound — and route 2 is route 1 with the x-integral split at 0 and the
  modulus taken later. A normalisation error in ∫Φ² would corrupt both
  identically. The agreement is a consistency check, not independent
  confirmation. I verified the shared input directly (Plancherel with the
  2π convention, and the source's own (2.15)), so the constant stands, but
  the file's "same composite constant by both routes" should not be sold as
  two-witness evidence.
- 2πbL = 2π²·(bL/π): trivially exact; the article's constant is exactly
  2π² ≈ 19.74 times the derived per-pair bound. The tex's own notation
  paragraph (tex:1323–1347) and (G2) paragraph already record this as the
  audit's first confirmed finding — reconfirmed here from scratch.

### Downstream survival

lem:offdiag (tex:1349–1354) and (R5) (tex:1732) state the weights as upper
bounds ("weight at most 2πbL·…"); an over-large constant is safe in that
direction, and b enters only as an L-, q-, χ-independent factor pinned in
[1 − 2w/L, 1] (= 1 + O(1/L) at w = 1). Every downstream display survives.
**Confirmed.**

### G2 proposed wording

Two defects, both fixable in a line:

1. "the per-pair weight **is** (bL/π)·min(T, 2/|log(m/n)|), resp.
   (bL/π)·2/log(mn), uniformly in q and χ" — should read "is **at most**",
   and the derived bound carries the class-coefficient factor
   **(1 + O(1/q))**, which the wording drops. As stated it claims an
   identity the modulus-per-pair argument cannot deliver (the file's own
   weakest-step #3 concedes exactly this).
2. Consequently the optional edit "replace 2πbL by bL/π in the two displays
   of lem:offdiag and (R5)" is **unsound as an exact substitution**:
   parity-resolved class coefficients reach (q−1)/(q−3) > 1, so bL/π alone
   is false at finite q. Either keep 2πbL with the declared-overestimate
   note (the file's other option — fine), or write (bL/π)(1 + O(1/q)).

The rest of the wording (outer constant 1/(2π²), the two inner bounds, the
2π² relation, the audited source node for (R5)'s acyclic chain) claims
exactly what §§1–4 establish.

### G2 verdict: **CLOSED WITH CORRECTIONS**

The (5.10) import is genuinely derived, the constant identified, the F5
finding independently re-established, and nothing downstream changes.
Corrections to record: the two "routes" are one estimate arranged twice
(shared Plancherel + oscillation inputs — downgrade the independence claim);
the proposed wording's "is" → "is at most … (1 + O(1/q))"; the bL/π exact
substitution option must carry the O(1/q) factor; §4 display typo.

---

## Summary table

| Item | Claimed | Verified verdict | Corrections |
| --- | --- | --- | --- |
| G3 (a) vacuity | zero under A5 | Confirmed (airtight, incl. j = 0) | composite-q rate O((log q)²/L³) wrong (A-1) |
| G3 (b) μ_χ | ≤ 0.0299τ⁻², asympt. −1/(48π) | Confirmed (sup 0.029805 at τ=1, κ=0) | "any T ≥ 1" false for ∫μ² analogue (B-1); rounding nit |
| G3 (c) ℓ vs ℓ₁,χ | ((2log2−1)/L)(1−λλ₁/3) | Confirmed exact; absorption real | "0.26/log q" asymptotic only; ~1.8 orders, not 2 |
| G3 Part D | two q-channels; F6-independent | No hidden q found; F6-independence strengthened (∫Φ²\|x\| ≪ log L via TV) | — |
| G2 (5.10) | outer 1/(2π²) | Confirmed by derivation + PDF | — |
| G2 inner bounds | min(T, 2/\|θ\|), 2/log(mn) | Confirmed | — |
| G2 composite | (bL/π)(1+O(1/q)); 2πbL = 2π²× | Confirmed | routes not independent; wording "is" → "at most"; bL/π substitution needs O(1/q) |
| Citations | SHA-256 + src/tex lines | All match | — |

**Overall: both closures stand for the article's declared scope; neither is
reopened. Both files are CLOSED WITH CORRECTIONS as listed above; the
corrections are to over-claims in side remarks and proposed wording, not to
the load-bearing derivations.**
