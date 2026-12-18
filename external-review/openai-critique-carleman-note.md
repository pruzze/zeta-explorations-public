# Adversarial critique of `CARLEMAN-NOTE.pdf`

**Target:** *A Carleman window class for the height floor in Hua–Yang, arXiv:2608.16034* (14 pp, 25 Aug 2026)  
**Comparison source:** Hua–Yang, arXiv:2608.16034v2 (35 pp, 24 Aug 2026)  
**Review mode:** hostile pre-submission audit; all substantive claims checked against the two supplied PDFs, with independent elementary recalculation of the load-bearing estimates.

## Executive verdict

**Document as written: DEFECTIVE, but apparently repairable.**

I did **not** find a fatal defect in the proposed mathematical strengthening itself. The Fourier–Laplace replacement, the new height-floor interlock, the four-piece tail proof, and the variational passage preserving `C_MT` all survive independent recalculation. However, the note contains two categorical statements that are false as written and therefore fails a line-by-line sendability standard:

1. The status-section statement `C(C,R) ⊂ G_c^s` is false because `C(C,R)` does not impose compact support. The intended statement for the **Carleman window class** is true.
2. The claims “Nothing else changes” and “HY §§3–8 and §10 are imported verbatim” are false. HY §3 and HY §7 contain explicit uses of the old lower bound that must be rewritten under the new floor. HY §8 also repeats the standing `G_c^s, s=1+η/2` assumption, which the note's enumeration misses. These are repairable bookkeeping defects, not a discovered collapse of the theorem.

Recommended status before sending: **do not send the current PDF; patch the items below and re-run the audit.**

---

## 1. The “One point of care” paragraph — **SOUND-WITH-EDITS**

### What is correct

Let

`f(s) = (v^*_{λ}(s))^{1/2} = sqrt(cos(sqrt(2) λ s))`.

For `0<λ≤1`, the closest real zero of `cos(sqrt(2) λ s)` occurs at

`π/(2 sqrt(2) λ) ≥ π/(2 sqrt(2)) = 1.1107207...`.

On the complex `1/2`-neighbourhood of `[-1/2,1/2]`, one has `|Re z|<1` and `|Im z|<1/2`. Hence

`Re cos(sqrt(2) λ z) = cos(sqrt(2) λ Re z) cosh(sqrt(2) λ Im z) > 0`,

because `sqrt(2)|Re z| < sqrt(2) < π/2`. Thus the principal square root is holomorphic there. Moreover

`|cos(a(s+it))|^2 = cos^2(as) + sinh^2(at) ≤ cosh^2(a/2)`, `a=sqrt(2)λ`,

so

`|f(z)| ≤ sqrt(cosh(sqrt(2)/2)) = 1.122760810... < 1.13 < 2`.

Cauchy's estimate with radius `1/4` (equivalently Lemma 2.3 with `r=1/2`) therefore gives the stated local Carleman bound `f ∈ C(2,4)` on the real interval.

The multiplication argument is also valid. Since `supp ζ_n` is a compact subset of `(-1/2,1/2)`, define

- `ψ_n = f ζ_n` on `(-1/2,1/2)`, and
- `ψ_n = 0` outside that interval.

Because `ζ_n` vanishes on open neighbourhoods of both endpoints, this zero extension is `C^∞`. At every point in `supp ζ_n`, Leibniz is legitimate and uses only the local bounds for `f`; at every point outside `supp ζ_n`, `ψ_n` is locally identically zero and all its derivatives vanish. Boundary points of `supp ζ_n` belong to the support and are covered by the Leibniz estimate. With `ζ_n ∈ C(1,2n/c_0)` and `2n/c_0>4`, the algebra estimate gives

`ψ_n ∈ C(2, 2 max(4,2n/c_0)) = C(2,4n/c_0)`.

### Required edit

The note currently speaks as if the product `f ζ_n` were already a globally defined function and then says its derivatives vanish off `supp ζ_n`. Make the **zero extension explicit**. This removes the only genuine domain subtlety.

Suggested replacement idea:

> Define `ψ_n=fζ_n` on `(-1/2,1/2)` and extend it by zero to `R`. Since `supp ζ_n ⊂⊂ (-1/2,1/2)`, the extension is smooth. On `supp ζ_n` the pointwise Leibniz estimate applies using the local Carleman bounds for `f`; off `supp ζ_n` the extension is locally zero. Hence the global `C(2,4n/c_0)` estimate follows.

---

## 2. Containment and the closing status argument — **DEFECTIVE AS WRITTEN**

### Literal defect

Definition 2.1 defines `C(C,R)` as a class of global `C^∞(R)` functions satisfying derivative bounds; compact support is **not** part of `C(C,R)`. Therefore

`C(C,R) ⊂ G_c^s`

is false. Counterexample: `f≡1` belongs to `C(1,R)` for every `R>0` but is not compactly supported.

The correct statement is

`C_c((-1/2,1/2)) ∩ C(C,R) ⊂ G_c^s((-1/2,1/2))`,

or more cleanly: every member of the note's Carleman **window class** `C_c((-1/2,1/2))` is a member of `G_c^s((-1/2,1/2))` for every `s>1`.

### Uniform-in-m proof

Let `ε=s-1>0`. For `m≥1`,

`M_m = m! log^{2m}(m+2)`.

By Stirling's lower bound `m! ≥ (m/e)^m`,

`[log^{2m}(m+2)/(m!)^ε]^(1/m) ≤ e^ε log^2(m+2)/m^ε → 0`.

Hence the ratio `log^{2m}(m+2)/(m!)^ε` is ≤1 for all sufficiently large `m`. The finite initial segment can be absorbed into

`A_s = max(1, max_{m<m_0} log^{2m}(m+2)/(m!)^ε) < ∞`.

Thus, uniformly for every `m≥0`,

`M_m ≤ A_s (m!)^s`.

If `||f^(m)||_∞ ≤ C R^m M_m`, then

`||f^(m)||_∞ ≤ (C A_s) R^m (m!)^s`.

So the Gevrey constants are legitimate and independent of `m`. An alternative is to absorb the finite prefix into a larger exponential radius `R_s`; either way works.

### Is the conclusion from “smaller class” legitimate?

**Yes, but only for pure membership hypotheses.** If an HY lemma/theorem has hypothesis “`ψ∈G_c^s`” and the chosen Carleman window is compactly supported, the original result applies to that window because it is an element of `G_c^s`. A smaller admissible set cannot fail a universal statement proved for the larger set.

This does **not** automatically discharge a missed place where HY uses:

- the quantitative relation `s=1+η/2`,
- the old height bound `H≥(log Q)^{1+η}`, or
- a quantitative conclusion derived from those two facts.

The note itself partially recognizes this in its next sentence (“enumeration ... needed for the floor side”), but the preceding sentence “any consumer ... is still satisfied” is too broad unless restricted to *membership-only* consumers.

There is one further logical distinction: HY §11 needs not merely membership of one window but approximation of the optimizer by admissible windows. The smaller class could in principle fail that density property. Proposition 2.5 separately proves the needed approximation, so this particular issue is covered.

### Required edits

1. Replace every bare `C(C,R) ⊂ G_c^s` with the compact-support-qualified statement.
2. Replace “any consumer of HY (2.5.1)” with “any consumer whose only relevant hypothesis is membership `ψ∈G_c^s`”.
3. Tighten the earlier schematic inclusion `{analytic near interval} ⊂ C ⊂ G^s`, which mixes local and global classes. Lemma 2.3 itself is correctly local (“there”).

---

## 3. Fourier–Laplace estimate — **SOUND**

### 3.1 Integration by parts

For `ψ∈C_c^∞((-1/2,1/2))`, all boundary terms vanish, and for every integer `m≥0`,

`ψhat(z)=(-1)^m (iz)^(-m) ∫ ψ^(m)(s)e^{izs} ds`

whenever the `m≥1` expression is used. Since `|s|≤1/2` on the support,

`|e^{izs}|≤e^{|Im z|/2}`.

Thus

`|ψhat(z)| ≤ e^{|Im z|/2} min(||ψ||_1, C_0 R_0^m m! log^{2m}(m+2)/|z|^m)`.

With `φ(u)=ψ(u/L)`, the scaling is exact:

`φhat(w)=L ψhat(Lw)`.

For `w=r-iδ-τ`, `|Lw|≥L|r-τ|=:D'`, so the denominator can be weakened to `D'` exactly as claimed.

### 3.2 Choice of m

Set

`c_1=1/(3eR_0)`, `m=floor(c_1 Ω(D'))`, `Ω(D)=D/log^2(2+D)`.

For `m≥1`, using `m!≤m^m`,

`C_0 R_0^m m! log^{2m}(m+2)/(D')^m`

`≤ C_0 [R_0 m log^2(m+2)/D']^m`.

Because `R_0≥1`,

`m ≤ c_1 D'/log^2(2+D') ≤ D'/(3e log^2 2)`

and

`1/(3e log^2 2)=0.2552309525...<1`, 

so `m<D'` and therefore `log(m+2)≤log(D'+2)`. Hence

`R_0 m log^2(m+2)/D' ≤ R_0 c_1 = 1/(3e) < e^{-1}`.

Therefore the derivative branch is at most

`C_0 e^{-m} ≤ e C_0 exp[-c_1 Ω(D')]`,

since `m>c_1Ω(D')-1`.

### 3.3 The m=0/small-D' branch

`m=0` is equivalent to `c_1Ω(D')<1`. Then

`||ψ||_1 ≤ e ||ψ||_1 exp[-c_1Ω(D')]`.

Thus the two branches combine with the note's generous constant

`C_1=e(C_0+||ψ||_1)`.

There is no division-by-zero issue: when `D'=0`, the proof is necessarily in the `m=0` branch.

### 3.4 Ω properties

For

`Ω'(D)=h(D)/[(2+D)log^3(2+D)]`, `h(D)=(2+D)log(2+D)-2D`,

one has `h'(D)=log(2+D)-1`; the minimum is at `D=e-2` with

`h(e-2)=4-e>0`.

So Ω is strictly increasing. The scaling inequality `Ω(aD)≥aΩ(D)` for `0≤a≤1` follows because the denominator decreases under `D→aD`. The max/product inequalities used later are valid.

### 3.5 Lattice sum

The scaled centres have spacing `2π`. On each of at most two sides of `r`, the `j`-th centre is at scaled distance at least `D+2πj`, where `D=L dist(r,J)`. Squaring the single-transform bound gives

`2 Σ_{j≥0} exp[-2c_1 Ω(D+2πj)]`.

Since

`2Ω(D+2πj) ≥ Ω(D)+Ω(2πj)`, 

the sum is at most

`exp[-c_1Ω(D)] · 2Σ_{j≥0}exp[-c_1Ω(2πj)]`.

The series converges because `Ω(x)/log x→∞`. Independent numerical summation for `R_0=1` gives

`C_2 = 101.8468441004...`,

confirming the stated `101.85`.

### Verdict

No defect found in Lemmas 4.1–4.3. The constants are conservative but internally consistent.

---

## 4. Preservation of `C_MT` / HY §11 — **SOUND-WITH-EDITS**

### Independent reading of HY §11

HY's variational calculation is independent of the Gevrey order until the optimizer must be approximated by compactly supported admissible windows. The Euler equation and strict-convexity argument give

`v^*_{λ}(s)=cos(sqrt(2)λs)`

and

`c^*_{λ}=sqrt(2) tan(λ/sqrt(2)) / [1+(λ/sqrt(2))tan(λ/sqrt(2))]`.

HY then constructs `ζ_n`, sets `ψ_n=sqrt(v^*_{λ})ζ_n` and `v_n=v^*_{λ}ζ_n^2`, and uses `L^1∩L^2` convergence to pass the three functionals `a,b,J` to the optimum.

The Carleman construction supplies cutoffs with exactly the same support, plateau, parity and range. Section 1 above validates the only delicate class-membership step after making zero extension explicit.

### Functional convergence

The difference `v_n-v^*_{λ}` is supported in boundary strips of total length at most `4/n`, while `0≤v_n≤v^*_{λ}`. Hence

`||v_n-v^*_{λ}||_1 →0`, `||v_n-v^*_{λ}||_2→0`.

Then:

- `a` is `L^1`-continuous;
- `b(v)=||v||_2^2` is continuous under `L^2` convergence;
- because `|s-t|≤1`,
  `|J(f)-J(g)|≤||f-g||_1 (||f||_1+||g||_1)`.

The denominator `b(v^*)+λ^2J(v^*)` is positive, so `c_λ(v_n)→c^*_λ`.

### Order of limits

The new tail estimate is proved for each **fixed** Carleman window. The Carleman radius grows with `n`, but HY's order is: choose a fixed approximant, let `q→∞`, then move the approximation/`λ` parameters. No uniformity in `n` is required. This is the key reason the possibly large Carleman constants do not perturb the variational constant.

### Constant check

At `λ→1`,

`C_MT = 3/2 - (1/sqrt(2)) cot(1/sqrt(2))`

`= 0.6725007036794116...`,

and

`C_d=(1+C_MT)/2=0.8362503518397058...`.

These agree with HY.

### Required edit

Only the domain/zero-extension clarification from Section 1 is needed for the new class step. Mathematically, the variational passage preserving `C_MT` survives.

---

## 5. Modified Proposition 9.2 — **SOUND-WITH-EDITS**

The four pieces close. The portions called “unchanged” do not need Gevrey structure beyond the new transform decay or basic `C_c^∞` regularity.

### Common block bound and absolute convergence

Replacing HY Lemma 9.1 by Lemma 4.3 gives for a block of multiplicity `m`

`≪ m L^2 e^{L|δ|} exp[-c_1 Ω(L dist(γ,J))]`.

For fixed `q`, `|δ|<1/2`, and `exp[-cΩ(L|γ|)]` decays faster than every power in `|γ|`; combined with HY's unit-shell zero count this gives absolute trace-norm convergence. No Gevrey-specific closure property is used here.

### Piece 1: local near-line

HY's `δ_0=24 log Q/Q` gives

`e^{Lδ_0}=e^{24λ log Q}=Q^{24λ}`.

The local count is `≪(T+1)Q`, and the exterior margin gives

`Ω(L dist) ≥ Ω(λθH) ≥ λθ Ω(H)`.

Thus the normalized contribution is

`≪ (T+1) Q^{24λ+1} exp[-cΩ(H)]`.

Correct.

### Piece 2: local far-line

Goodness says, for `|δ|≥δ_0`,

`|γ|>q^{|δ|/24}`.

Therefore

`e^{L|δ|}=q^{λ|δ|}<|γ|^{24λ}≤(4T+1)^{24λ}`

in the local region, yielding the stated polynomial cost. Correct.

### The new interlock

At the proposed floor

`H_0=(log Q)(log log Q)^{2+η}`,

one has

`log(2+H_0)=(1+o(1))log log Q`,

so

`Ω(H_0)=(1+o(1))(log Q)(log log Q)^η`.

Thus, with the fixed constant `c=c_1λθ`,

`c Ω(H)/log Q →∞`.

This beats **any fixed** polynomial `Q^{K_B}`, which is exactly what Pieces 1 and 2 require. The generous bookkeeping constant `K_B=(1+24λ)(A_0+1)+B` is sufficient.

### Piece 3: remote near-line

HY's remote separation `dist(γ,J)≥c_θ|γ|` is independent of the window class. The note's shifted shell indexing leads to a sum bounded by

`Q^{24λ+1} e^{-(c_4/2)Ω(λQ)} Σ_{n≥1}(1+log(n+3))e^{-(c_4/2)Ω(n)}`.

The `n`-sum converges. Moreover

`Ω(λQ)/log Q ≥ λQ/[log^2(2+Q)log Q] →∞`,

so the `Q`-factor is beaten to arbitrary order. Correct.

Minor presentation point: the unit-shell count in the shifted shell is naturally `Q+log(4T+n+3)`. Under `T≤Q^{A_0}` this is `≪_{A_0}Q+log(n+3)`, so the note's displayed simplification is valid but should be stated rather than silently used.

### Piece 4: remote far-line

Goodness again gives `e^{L|δ|}<|γ|^{24λ}`. With the note's shifted separation shells,

`|γ|≤4T+1+n≤5Q^{A_0}(n+1)`,

so the extra polynomial factor is fixed and is killed by the same `e^{-cΩ(λQ)}` factor. The proof closes.

### Inaccuracy in the parenthetical about HY (9.2.8)

The note says that the `(T+1)^{24λ}` factor is “implicitly absorbed” in HY (9.2.8). That is not how HY's displayed (9.2.8) is organized: HY uses an **absolute-ordinate shell index**, starts the far-line sum at `n≥Q-1`, and obtains `(n+1)^{24λ}` with no `T` factor. The note changed the shell parameterization to distance beyond `4T`, which is why it now needs a `T` polynomial.

This is not a mathematical defect—the new bound is valid—but the parenthetical should be removed or rewritten.

### Siegel/real-zero coverage

A real zero has `γ=0`. If `|δ|≥δ_0` and the character were good, goodness would require `0=|γ|>q^{|δ|/24}≥Q`, impossible. Otherwise it lies in Piece 1. Correct and window-independent.

---

## 6. Accuracy against Hua–Yang — **DEFECTIVE AS WRITTEN**

### 6.1 Numbered references themselves

I checked the numbered HY references used in the note. The following references point to the claimed objects/results:

- HY Theorem 2.1; (2.4), (2.4a), (2.5): theorem conclusions and denominator.
- HY §2.2; (2.5.1), (2.6), (2.13), (2.14): Gevrey definition, fixed window, lattice size, and `p_k/Φ` notation.
- HY Proposition 2.3: fixed-data reduction.
- HY Lemma 3.4: `δ_0`, good/bad characters and exceptional-set bound.
- HY (4.6): the complex zero coordinate `z_ρ=γ-iδ` and zero-side matrix convention.
- HY (5.4), (5.8): retained-centre count and repeated-IBP polynomial envelope.
- HY §8: inertia/rank–trace certificate.
- HY (9.1), Lemma 9.1, (9.1.1), (9.1.3), (9.2), (9.3), (9.4): polarization, sampled-vector estimate, shell count, block bound, exterior matrix.
- HY Proposition 9.2 and (9.2.1)–(9.2.8): four-piece tail proof.
- HY §10: assembly.
- HY §11, Proposition 11.1, (11.2), (11.3), (11.4), (11.5): optimizer, optimum, fixed-bandwidth conclusion and final constants.
- HY Remark 2.2 and §12: old lower-floor wording and error table.

I found no wrong equation/result number among those explicit citations.

### 6.2 The claim “HY §§3–8 and §10 are imported verbatim” is false

There are concrete old-floor uses outside §9 and §12.

#### HY §3, equation (3.4) discussion

HY obtains the relative error

`O(log(T+2)/Q)+O(1/(TQ))`

and then uses the old floor to write

`≪ log Q/Q + (log Q)^(-1-η)`.

Under the proposed floor the correct second bound is

`1/H ≤ 1/[(log Q)(log log Q)^{2+η}] = o(1)`.

The denominator asymptotic still holds, but this line is **not verbatim**.

#### HY §7, proof of Proposition 7.2

HY again writes an `O((TQ)^-1)` relative error as

`≪ (log Q)^(-1-η)`.

Under the new floor, replace it by

`O(1/H) ≤ O(1/[(log Q)(log log Q)^{2+η}])=o(1)`.

Again: harmless mathematically, but another required edit.

### 6.3 Missed Gevrey standing assumption in HY §8

The note's status section adds the §5 title and standing assumption as two textual occurrences it had not listed. HY §8 also explicitly begins by fixing

`0≠ψ∈G_c^s((-1/2,1/2)), s=1+η/2`.

This is another occurrence the enumeration missed. By the corrected containment theorem, a Carleman window does satisfy the hypothesis, so the §8 mathematics is unaffected. But if the modified paper literally **replaces** the Gevrey definition in §2.2, leaving this line unchanged creates a notation/consistency problem. Edit the §8 standing assumption to the Carleman class (or retain the Gevrey definition as an auxiliary class and explicitly invoke containment).

HY Proposition 2.3 likewise explicitly quantifies over a Gevrey window. The note proves the analogous fixed-data statement from the four inputs, but its “only modifications” list should acknowledge the textual restatement.

### 6.4 Consequence for the scope claim

The central proof architecture does appear class-insensitive outside the tail and optimizer approximation:

- §§5–7 use compact support/Schwartz decay and the polynomial envelope (5.8), which follows from repeated integration by parts for every `C_c^∞` window;
- §8 uses the tight-frame identity, the finite sampled vector and matrix inertia, not Gevrey derivative growth;
- §10 only assembles the updated inputs.

But “imported verbatim” is stronger than “the argument survives,” and the former is demonstrably false.

### Required patch list

1. HY §3: replace the old `(log Q)^(-1-η)` comparison.
2. HY §7: replace the old `(log Q)^(-1-η)` comparison.
3. HY §8: update/clarify its repeated `G_c^s, s=1+η/2` standing assumption.
4. HY Proposition 2.3: restate the fixed-data hypothesis/range consistently with the Carleman modification.
5. Remove or narrow “Nothing else changes” / “§§3–8 imported verbatim.” Prefer “all other arguments remain valid after the following two floor-only little-oh substitutions and standing-assumption wording changes.”
6. Remove the inaccurate parenthetical about an implicit `(T+1)^{24λ}` in HY (9.2.8).

---

## 7. Two additional minor edits

These do not affect the theorem but are worth fixing before a line-by-line check.

1. **Proposition 3.1 support proof:** at `|x|=p+δ`, the interval `[x-p,x+p]` can touch `[-δ,δ]` at one endpoint, so “misses” is literally true only for `|x|>p+δ`. The claimed support inclusion is closed and does not require vanishing at the endpoint. Change `≥` to `>` in that explanatory sentence, or add atomlessness if you want the stronger endpoint claim.
2. **Section 6 sentence “every other row ... vanishes as soon as H→∞”:** under the ambient assumptions every other error still tends to zero, but several rows also use `q→∞`, fixed `λ<1`, or the upper bound `T≤Q^{A_0}`. Phrase this as “every other row remains `o(1)` under the new range” rather than attributing all of them solely to `H→∞`.

---

## 8. Least robust steps after this audit

Even after the fixes, these are the three places I would expect the authors/referee to probe hardest:

1. **Complete floor-consumer enumeration.** This audit already found missed old-floor lines in HY §3 and §7 and a missed Gevrey standing assumption in §8. The theorem survived those discoveries, but this is objectively the weakest bookkeeping claim in the note.
2. **The §11 class swap at the optimizer.** The zero-extension/local-algebra argument is sound, but it is the point where “smaller class” must coexist with density near the extremizer and with the fixed-window order of limits. State it with maximal precision.
3. **Remote far-line re-indexing in Proposition 5.1.** The note's shifted shells are valid, but they deviate unnecessarily from HY's cleaner absolute-ordinate shells and introduce a `T` polynomial that HY did not have. Reusing HY's absolute shell index would reduce moving parts and make the comparison easier to audit.

---

## Final assessment

- **Proposed strengthened theorem:** no fatal mathematical obstruction found in this pass; the core mechanism is credible.
- **Fourier–Laplace lemma:** sound, constants checked.
- **Modified Proposition 9.2:** sound modulo presentation edits.
- **Preservation of `C_MT`:** sound after explicit zero-extension wording.
- **Containment/status argument:** contains a literal false statement, easily repaired.
- **Claim of exhaustive/verbatim changes:** false; concrete missed edits identified.

**Submission recommendation: HOLD, PATCH, RECHECK.** The right conclusion is not “the strengthening is broken,” but neither is it safe to send the current note while it claims exhaustive verbatim compatibility that is demonstrably inaccurate.
