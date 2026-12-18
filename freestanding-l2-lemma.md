# A freestanding family second-moment lemma for step (R2)

*Draft, 2026-08-15. Purpose: make step (R2) of `latex/family-theorem.tex` §5
(the "reduction through the source paper's §5") logically independent of the
congruence off-diagonal lemma and of the rest of the Section-5 reduction, so
that the possible cycle flagged as `proof-audit.md` §C5 cannot arise.*

---

## 0. What cycle this breaks, and where the numbering lives

`proof-audit.md` §C5 flags:

> **Claim (to be tested, not an asserted defect):** R2's bound on the
> averaged kernel's prime part consumes Lemma 3.4's congruence bounds,
> while Lemma 3.4's weight hypothesis is certified by R5 out of the same
> §5 machinery. *(Quoted from proof-audit.md §C5, translated; the audit
> file is now in English.)*

and `latex/review-package.tex` §`sec:R` states it as:

> Note the circularity risk the reviewer should test: R2's kernel bound
> consumes Lemma~3.4, whose weight hypothesis R5 certifies from the same §5
> machinery.

**Numbering note (resolved, and it matters).** "Lemma 3.4" is the
*review-package* numbering: `latex/review-package.tex:289`,
`\section{Lemma 3.4 --- the congruence off-diagonal}`. In the article
`latex/family-theorem.tex` the same lemma is `\label{lem:offdiag}` and prints
as **Lemma 4.4** (§4 = `sec:prime`); in `family-theorem-draft.md` it is
**Lemma 4.4** as well. The article's Lemma **3.4** is a *different* statement
— `\label{lem:tail}`, the tail lemma. The cycle is via the **congruence
off-diagonal** lemma, not via the tail lemma. Throughout this file I write
**L-cong** for that lemma to avoid the collision.

The cycle, as actually written in the sources:

```
(R2)  needs  B̄(τ)² := avg_χ ν_χ(τ)² ≪ ℓ²
      ↓ justified in draft Appendix C.1 by
"the congruence terms ≪ ℓ²·q^{(λ−1)/2}-small by the counting of Lemma 4.4's
 proof applied with the trivial weight ... where the mn ≡ ±1 classes use the
 REPAIRED case-(iv) counting"
      ↓
L-cong (article Lemma 4.4 / review-package Lemma 3.4)
      ↓ but L-cong "*assumed* that each off-diagonal pair carries the weight
        min(T, 2/|log(m/n)|)" (article §5 opening sentence)
      ↓ that weight is certified by
(R5), which lives in the same §5 reduction as (R2).
```

**The lemma below removes the second arrow entirely.** It proves the (R2)
majorant from character orthogonality + a Chebyshev–Mertens diagonal bound +
the size relation `X < q/2`, and *never* mentions a congruence class other
than `m ≡ n (mod q)`, never mentions the weight `min(T, 2/|log(m/n)|)`, and
never mentions the classes `m ≡ −n` or `mn ≡ ±1` except to prove they are
**empty**. After the substitution, (R2)'s only remaining upstream dependency
is the Gevrey strip bound (article Lemma 3.3, `lem:gevrey`, proved in
Appendix A from Cauchy's formula alone), which is acyclic.

---

## 1. The exact object, copied from the sources

### 1.1 The density ν_χ — it is a *function*, not a measure

Source paper (`claude-2026-more-than-two-thirds.pdf`, §2.1, eqs. (2.3)–(2.6),
p. 6–7) defines for the ζ-case a real-analytic **function**

    μ(τ)   := (1/2π)·Re (Γ′/Γ)(1/4 + iτ/2) − (log π)/2π,
    Π_X(τ) := 1/(2π(1/4+τ²)) + (1/π)·Re((X^s − 1)/s),   s = 1/2 + iτ,
    P_X(τ) := −(1/π) Σ_{n≤X} (Λ(n)/√n) cos(τ log n),
    ν_X    := μ + Π_X + P_X.

Theorem E's proof (p. 22, §7.3) gives the Dirichlet analogue: for primitive
χ mod q, with κ = (1 − χ(−1))/2,

    ν_{X,χ} := μ_χ + P_{X,χ},        (no pole term: Π_X ≡ 0)
    μ_χ(τ)   := (1/2π)[ log(q/π) + Re (Γ′/Γ)(1/4 + κ/2 + iτ/2) ],
    P_{X,χ}(τ) := −(1/π) Re Σ_{n≤X} Λ(n) χ(n) n^{−1/2−iτ}.

The article `latex/family-theorem.tex` (Lemma `lem:trace`) writes the same
thing as `ν_{X,χ} = μ_{κ(χ)} + P_{X,χ}` with
`dP_{X,χ}(τ) = −(1/2π) Σ_n (Λ(n)/√n)(χ(n)n^{−iτ} + χ̄(n)n^{iτ})`, which is
algebraically identical (`z + z̄ = 2 Re z`).

**Choice / correction #1 [flagged].** The article writes `∫ S(τ) dν_{X,χ}(τ)`
and `dP_{X,χ}(τ) = …`, i.e. differential/measure notation, and adds the
phrase "*ŵ-weighted, supported on n ≤ X by the bandwidth of φ*". I read this
as loose notation for the source paper's (2.7), which is an ordinary integral
`∫ h_f(τ) h_g(τ)‾ ν_X(τ) dτ` against a **function**. Consequence, and this
settles the parent question (c):

> **ν_χ is not a zero-counting measure.** It is the *prime-and-archimedean
> density* on the analytic side of the explicit formula. `ν_χ(τ)²` is an
> honest pointwise square of a real-valued real-analytic function; no
> smoothing or mollification is needed to make `B̄(τ)² := avg_χ ν_χ(τ)²`
> meaningful. The zero-counting object lives on the *other* side of (2.7)
> and never enters (R2).

**Choice / correction #2 [flagged].** There is **no smoothing weight on the
prime sum**. `P_{X,χ}` carries a *sharp* cutoff `n ≤ X`, and this is exact,
not an approximation: since `supp φ ⊂ [−L/2, L/2]`, the convolution
`k = f ⋆ g̃` has `supp k ⊂ [−L, L]`, so every `n > X = e^L` has
`k(± log n) = 0` and simply does not occur in Weil's formula. The task
statement's premise that `S_χ` carries "the project's Gevrey weight" is
**not borne out by the sources**: the Gevrey object in this project is the
*window* `φ = ϱ_B((L/2 − |u|)/w)` (article §1, `sec:setup`), which enters the
kernel `K(τ,τ′) = Σ_k φ̂(τ−τ_k)φ̂(τ′−τ_k)` and the envelope `ψ`, **not** the
Dirichlet polynomial. The lemma below is therefore stated for the unweighted,
sharply truncated sum — which is the real object. (A smooth weight would only
make the lemma easier; see §5, Remark R3.)

### 1.2 Normalisation

`ν` is *unnormalised*: `B̄` is measured on the same scale as `ν` itself, the
scale on which the article writes the per-character bound
`|ν_χ| ≤ B ≈ ℓ + 4√X` (article (R2); source paper (2.9)). The matrix
normalisations `G̃ = G/L`, `Ĝ_χ = G_χ/(aL²)`, `a = L^{−1}∫φ²` do **not** touch
`ν` and play no role here.

### 1.3 Parameters (article §1, `sec:setup`)

    q prime → ∞;  all q−2 non-principal χ mod q are primitive;
    ε₀ > 0 fixed;  T := (log q)^{2+ε₀};
    ℓ := log(qT/2π);   λ = λ(q) := 1 − 1/log log q;   L := λℓ;   X := e^L.

So `X = (qT/2π)^λ` and `L = log X`. The "fixed λ < 1" regime uses the same
`T` with `λ` constant.

### 1.4 The object (R2) must bound

Article §5, (R2), verbatim:

> By Cauchy–Schwarz over the family this is ≤ B̄(τ)B̄(τ′) with
> B̄(τ)² := avg_χ ν_χ(τ)² ≪ (ℓ + log(2 + |τ|/T))² — bounded ≪ ℓ² on compact
> windows, with the archimedean growth at large |τ| absorbed by the
> stretched-exponential Gevrey envelope …

So the object is exactly the **diagonal** `τ′ = τ` of the averaged kernel.
This is the second design point of the lemma: because only the diagonal is
needed, the *same-sign* character sum `avg_χ χ(m)χ(n)` — whose class is
`mn ≡ 1 (mod q)`, the class that is **not** empty and that drives L-cong's
repaired case (iv) — can be avoided completely (§3.6).

---

## 2. Statement

Write, for `τ ∈ ℝ` and real `X ≥ 2`,

    a_n(τ) := Λ(n) n^{−1/2−iτ},
    S_χ(τ) := Σ_{n ≤ X} Λ(n) χ(n) n^{−1/2−iτ} = Σ_{n ≤ X} a_n(τ) χ(n),

so that `P_{X,χ}(τ) = −(1/π) Re S_χ(τ)`. Write
`avg_χ := (q−2)^{−1} Σ_{χ ≠ χ₀}` over the non-principal characters mod the
prime `q`, and `avg_χ^{κ}` for the average over the non-principal characters
of parity `κ ∈ {even, odd}`.

> ### Lemma F (freestanding family second moment)
>
> Let `q ≥ 5` be prime and let `2 ≤ X < q/2`. Then, **for every `τ ∈ ℝ`**:
>
> **(i) Exact identity (full family).**
> ```
> avg_χ |S_χ(τ)|²  =  (q−1)/(q−2) · Σ_{n ≤ X} Λ(n)²/n
>                     − 1/(q−2) · | Σ_{n ≤ X} Λ(n) n^{−1/2−iτ} |².
> ```
>
> **(ii) Exact identity (parity blocks).**
> ```
> avg_χ^{odd}  |S_χ(τ)|²  =  Σ_{n ≤ X} Λ(n)²/n                       (exactly),
> avg_χ^{even} |S_χ(τ)|²  =  (q−1)/(q−3) · Σ_{n ≤ X} Λ(n)²/n
>                            − 2/(q−3) · | Σ_{n ≤ X} Λ(n) n^{−1/2−iτ} |².
> ```
>
> **(iii) Bound.** The subtracted terms in (i) and (ii) are `≤ 0`, hence for
> every `τ ∈ ℝ`, with `L = log X`,
> ```
> avg_χ |S_χ(τ)|²  ≤  (1 + 1/(q−2)) Σ_{n ≤ X} Λ(n)²/n  ≤  (1 + 1/(q−2)) · L(L+2),
> ```
> and the same with `1/(q−2)` replaced by `2/(q−3)` for each parity block.
> Sharply, `Σ_{n≤X} Λ(n)²/n = L²/2 + O(L)`. In particular
> `avg_χ |S_χ(τ)|² ≪ L² ≤ ℓ²`, **uniformly in `τ ∈ ℝ`** — the bound does not
> depend on `τ` at all.
>
> **(iv) Consequence for the (R2) majorant.** With
> `M(τ) := max_{κ∈{0,1}} |μ_κ(τ)|`,
> ```
> B̄(τ) := ( avg_χ ν_χ(τ)² )^{1/2}  ≤  M(τ) + (1/π)( avg_χ |S_χ(τ)|² )^{1/2}
>                                   ≤  M(τ) + (1/π)(1 + 1/(q−2))^{1/2} √(L(L+2)),
> ```
> and, for all `τ ∈ ℝ` and `q ≥ q₁` absolute,
> ```
> M(τ)  ≤  (1/2π)( log(q(2+|τ|)/2π) + 5 ),
> B̄(τ) ≤  (1/2π)( ℓ + log(2 + |τ|/T) ) + (1/π) L + O(1)
>       ≪  ℓ + log(2 + |τ|/T),
> ```
> which is exactly the majorant asserted in (R2), with an explicit constant:
> on `|τ| ≤ 2T` one gets `B̄(τ) ≤ (3/2π + o(1)) ℓ ≤ 0.478 ℓ`, i.e.
> `B̄(τ)² ≤ 0.229 ℓ²`; using the sharp `L²/2` instead of `L(L+2)`,
> `B̄(τ) ≤ (1/2π + 1/(π√2) + o(1))ℓ ≤ 0.385 ℓ` and `B̄(τ)² ≤ 0.148 ℓ²`.

Everything in Lemma F is proved from: full character orthogonality mod a
prime; the elementary Chebyshev–Mertens bound `Σ_{n≤x} Λ(n)/n ≤ log x + 2`;
`|Re z| ≤ |z|`; Minkowski's inequality in the finite measure space of the
family; and Stirling for `Γ′/Γ`. **No lemma of the article's §4 or §5 is
used.**

---

## 3. Proof

### 3.1 Step 0 — coprimality is automatic, so there is no `(n,q)=1` error term

Every `n ≤ X` with `Λ(n) ≠ 0` is a prime power `p^j`. If `q | n` then `n` is
a power of `q`, hence `n ≥ q > 2X > X`, contradiction. Therefore

    { n ≤ X : Λ(n) ≠ 0 } ⊆ { n : (n,q) = 1 }                              (3.1)

and the sums `Σ_{n≤X} Λ(n)²/n` and `Σ_{n≤X, (n,q)=1} Λ(n)²/n` are *equal*.

> *Contrast with the sources.* Article Lemma `lem:diag` pays
> `O((log q)²/q)` for "dropping the prime powers `n = q^j`". That cost is a
> feature of the `X ≥ q` bookkeeping and is **not incurred here**: under
> `X < q/2` the term is identically absent. Recorded so that a reviewer
> comparing constants does not look for a missing error term.

### 3.2 Step 1 — orthogonality, with the exact principal-character correction

For `(a,q) = 1`, full orthogonality of the character group of `(ℤ/qℤ)^×`
gives `Σ_{χ mod q} χ(a) = φ(q)·1_{a ≡ 1}`. Removing the principal character
(`χ₀(a) = 1` for all units `a`) and specialising `a = m n̄`:

    avg_χ χ(m) χ̄(n) = [ φ(q)·1_{m ≡ n (q)} − 1 ] / (q−2),     (mn,q) = 1,   (3.2)

with `φ(q) = q−1` for prime `q`. This is article Lemma `lem:chars`, first
display; it is *pure finite group theory* and has no analytic content. (Lean:
`sum_nonprincipal_characters`, `sum_nonprincipal_char_pairs`.)

Expanding `|S_χ(τ)|² = Σ_{m,n ≤ X} a_m(τ) \overline{a_n(τ)} χ(m)χ̄(n)` — a
*finite* double sum, so the exchange of the two finite sums is unconditional
— and applying (3.2), legitimate for every pair by (3.1):

```
avg_χ |S_χ(τ)|²
   = (q−1)/(q−2) · Σ_{m ≡ n (q), m,n ≤ X} a_m(τ) \overline{a_n(τ)}
     − 1/(q−2) · | Σ_{n ≤ X} a_n(τ) |².                                    (3.3)
```

Note for later that the first sum is, tautologically, a sum of squares:

```
Σ_{m ≡ n (q)} a_m \overline{a_n} = Σ_{c mod q} | Σ_{n ≤ X, n ≡ c (q)} a_n |² ≥ 0. (3.4)
```

(This is the repository's "M(d)-engine", `family_mean_square` in Lean:
`M(q) = φ(q) Σ|a|² − |Σ a|²`, here specialised to the modulus itself.)

### 3.3 Step 2 — `X < q/2` collapses the congruence class to the diagonal

Let `m, n ≤ X` with `m ≡ n (mod q)`. Then `|m − n| ≤ X − 1 < q`, and a
multiple of `q` of absolute value `< q` is `0`. Hence **`m = n`**. So each
residue class in (3.4) contains at most one admissible `n`, and

    Σ_{m ≡ n (q), m,n ≤ X} a_m(τ) \overline{a_n(τ)} = Σ_{n ≤ X} |a_n(τ)|²
                                                    = Σ_{n ≤ X} Λ(n)²/n,   (3.5)

which is **independent of τ** — every oscillating factor `(n/m)^{iτ}` has
been annihilated. Substituting (3.5) into (3.3) proves **(i)**.

For **(ii)**: with `q` odd prime, the `(q−1)/2` even characters (including
`χ₀`) and `(q−1)/2` odd characters satisfy

    Σ_{χ even} χ(m)χ̄(n) = ½[ Σ_χ χ(mn̄) + Σ_χ χ(−mn̄) ]
                        = (q−1)/2 · ( 1_{m ≡ n} + 1_{m ≡ −n} ),
    Σ_{χ odd}  χ(m)χ̄(n) = (q−1)/2 · ( 1_{m ≡ n} − 1_{m ≡ −n} ).

(Article Lemma `lem:chars`, parity-resolved display; Lean
`sum_even_characters`, `sum_odd_characters`.) **Here is where `X < q/2` — as
opposed to merely `X < q` — is needed:** for `m, n ≤ X` we have
`2 ≤ m + n ≤ 2X < q`, so `m + n` is a positive integer `< q`, hence never a
multiple of `q`; therefore

    the class `m ≡ −n (mod q)` is **empty** on `[1,X] × [1,X]`.            (3.6)

The odd block contains no principal character, so its average is over exactly
`(q−1)/2` characters and carries **no** `−1` correction:
`avg^{odd}_χ |S_χ|² = (2/(q−1))·((q−1)/2)·Σ_{n≤X}Λ(n)²/n`, the first identity
of (ii). The even block has `(q−1)/2 − 1 = (q−3)/2` non-principal members and
carries the correction `−1` per pair, giving the second identity. ∎(i),(ii)

> **Answer to the parent's "verify this inequality".** The chain asserted in
> the task, `X < q^λ < q/2`, is **false in its first inequality**:
> `X = (qT/2π)^λ = q^λ · (T/2π)^λ > q^λ` whenever `T > 2π`. The correct
> statement is the *outer* one, `X < q/2`, and it is verified directly in
> §4 below. I have stated Lemma F with the hypothesis `X < q/2` and used it
> only through (3.5) (needs `X < q`) and (3.6) (needs `X < q/2`).

### 3.4 Step 3 — the diagonal bound

For `n ≤ X`, `Λ(n) ≤ log n ≤ log X = L`, hence

    Σ_{n ≤ X} Λ(n)²/n  ≤  L · Σ_{n ≤ X} Λ(n)/n  ≤  L (L + 2),             (3.7)

using Mertens' elementary estimate `Σ_{n≤x} Λ(n)/n = log x + O(1)` with the
classical explicit constant (Rosser–Schoenfeld; the true value is
`log x − γ + o(1)`, and numerically `Σ_{n≤x}Λ(n)/n − log x → −0.5776 ≈ −γ`
from below for `x ≥ 2`, see §4.3, so `+2` is a safe cushion). The sharp form
`Σ_{n≤X} Λ(n)²/n = L²/2 + O(L)` follows by partial summation from
`Σ_{p≤x} log p / p = log x + O(1)`, the prime-power terms `p^j, j ≥ 2`
contributing `Σ_p (log p)²/(p²−p) = O(1)`.

### 3.5 Step 4 — the principal-character correction has a *sign*

This is the point that makes the lemma short. In (i) and in the even block of
(ii), the correction term is

    − (q−2)^{−1} · | Σ_{n ≤ X} Λ(n) n^{−1/2−iτ} |²   ≤ 0,

a **negative** multiple of a modulus squared. For the upper bound it is
simply **dropped** — no estimate of it is required, and in particular the
Montgomery–Vaughan mean-value bounds that (R1) invokes for the
`−(q−2)^{−1}`-weighted bilinear sums (`𝒪₁ ≪ L²X/(q−2)`, `𝒪₂ ≪ XL/(q−2)`) are
**not** needed here. (For orientation only: it is `O(X log²X / q) = o(1)`
under `X < q/2`, so (i) is an asymptotic *equality* with the diagonal, not
merely an inequality.) Combining with (3.7) proves **(iii)**. ∎(iii)

> This is a genuine simplification relative to (R1)/C.1, and a reviewer
> should note that Lemma F's upper bound is therefore *insensitive* to the
> correctness of the `𝒪₁, 𝒪₂` accounting.

### 3.6 Step 5 — `|Re z| ≤ |z|`: why the `mn ≡ ±1` class never appears

`P_{X,χ}(τ) = −(1/π) Re S_χ(τ)`, so **pointwise in τ and χ**

    P_{X,χ}(τ)²  =  (1/π²) ( Re S_χ(τ) )²  ≤  (1/π²) | S_χ(τ) |².        (3.8)

**This inequality is the crux of the freestanding character of the lemma.**
Had we instead expanded exactly,

    (Re S)² = ¼ ( S² + 2|S|² + S̄² ),

the term `avg_χ S_χ(τ)²` would require the *same-sign* orthogonality
`avg_χ χ(m)χ(n) = [φ(q)1_{mn ≡ 1 (q)} − 1]/(q−2)`, whose class
`mn ≡ 1 (mod q)` is **non-empty** for `X² > q` (which holds: `X² ≫ q`), and
whose treatment is precisely L-cong's repaired case (iv) — the arrow we are
trying to delete. Passing through `|Re z| ≤ |z|` costs a factor `≤ 2` in a
quantity that only has to be `≪ ℓ²`, and buys complete independence from the
`mn ≡ ±1` counting.

Averaging (3.8) over the family and applying (iii):

    avg_χ P_{X,χ}(τ)²  ≤  (1/π²)(1 + 1/(q−2)) · L(L+2),   uniformly in τ ∈ ℝ. (3.9)

### 3.7 Step 6 — archimedean part and cross terms

**Archimedean part (deterministic within a parity block).** `μ_κ` does not
depend on `χ` except through `κ = κ(χ)`, so it is deterministic on each of
the two parity blocks and takes at most two values overall:

    avg_χ μ_{κ(χ)}(τ)² ≤ M(τ)² ,   M(τ) := max_{κ ∈ {0,1}} |μ_κ(τ)|.

From draft Appendix B.3 (`family-theorem-draft.md`), proved there from the
Binet/Stirling remainder with explicit constants and *uniformly in `q, κ`*,

    | μ_κ(τ) − (1/2π) log(q|τ|/2π) |  ≤  1/τ²      (|τ| ≥ 1),             (3.10)

and for `|τ| ≤ 1`, `Re ψ(1/4 + κ/2 + iτ/2) ≥ ψ(1/4) = −γ − 3log 2 − π/2 >
−4.23` with `Re ψ` increasing in `|τ|` (B.2), so
`|μ_κ(τ)| ≤ (1/2π)(log(q/π) + 4.23 + ψ(3/4)^+)`. Both regimes are contained
in

    M(τ) ≤ (1/2π)( log( q(2 + |τ|)/2π ) + 5 )   for all τ ∈ ℝ, q ≥ 3.     (3.11)

On the window scale, writing `|τ| = uT`: `log(q|τ|/2π) = ℓ + log u`, so
`M(τ) ≤ (1/2π)(ℓ + log(2 + |τ|/T)) + O(1)`. In particular `M(τ) ≍ ℓ/2π` for
`τ ∈ I = (T, 2T]` — the parent's "deterministic, `≍ ℓ²`" for `M²`, confirmed:
`M(τ)² = ℓ²/4π² · (1 + O(1/ℓ))` on `I`.

**Cross terms.** Rather than an explicit Cauchy–Schwarz on the cross term, use
**Minkowski's inequality in `L²(family)`**, i.e. in the finite probability
space `{χ ≠ χ₀}` with the uniform measure — this is cleaner and gives the same
thing:

    B̄(τ) = ‖ ν_·(τ) ‖_{L²(avg)} = ‖ μ_{κ(·)}(τ) + P_{X,·}(τ) ‖_{L²(avg)}
          ≤ ‖ μ_{κ(·)}(τ) ‖_{L²(avg)} + ‖ P_{X,·}(τ) ‖_{L²(avg)}
          ≤ M(τ) + (1/π)( avg_χ |S_χ(τ)|² )^{1/2}.                        (3.12)

(Equivalently: expand `avg ν² = avg μ² + 2 avg[μP] + avg P²` and bound the
middle by `2(avg μ²)^{1/2}(avg P²)^{1/2}` — Cauchy–Schwarz over the family,
exactly the "Cauchy–Schwarz from the two pure parts" the task asks for. The
two routes give the identical final bound; Minkowski is one line.)

Combining (3.12), (3.11), (3.9) and `L = λℓ ≤ ℓ` proves **(iv)**. The numeric
constants: `1/2π = 0.15916`, `1/π = 0.31831`, so
`B̄ ≤ (0.15916 + 0.31831 + o(1))ℓ = 0.4775ℓ`, `B̄² ≤ 0.2280 ℓ²`; with the sharp
diagonal `L²/2` the prime term is `L/(π√2) = 0.22508 ℓ` and
`B̄ ≤ 0.38424 ℓ`, `B̄² ≤ 0.14764 ℓ²`. ∎

---

## 4. Verifying the hypothesis `X < q/2`

### 4.1 Fixed `λ < 1`

`X = (qT/2π)^λ` with `T = (log q)^{2+ε₀}`. Then

    X / (q/2) = 2 q^{λ−1} (T/2π)^λ = 2 q^{−(1−λ)} · ((log q)^{2+ε₀}/2π)^λ → 0,

since `q^{−(1−λ)}` beats every power of `log q` for fixed `λ < 1`. So
`X < q/2` for all `q ≥ q₀(λ, ε₀)`. ✔

### 4.2 The endgame `λ(q) = 1 − 1/log log q`

Here the margin is *not* a power of `q` and must be checked. Writing
`ℓ = log q + log T − log 2π`,

    X < q/2  ⟺  λ ℓ < log q − log 2
             ⟺  ℓ − ℓ/log log q < log q − log 2
             ⟺  ℓ / log log q  >  (2+ε₀) log log q − log π.               (4.1)

Since `ℓ > log q`, a **sufficient** condition is

    log q  >  (2 + ε₀) (log log q)² .                                      (4.2)

which holds for all `q ≥ q₀(ε₀)`. ✔ Numerically (script in
`/private/tmp/.../scratchpad`, reproduced below), (4.1) holds for

| ε₀ | smallest tested `log q` where (4.1) holds and keeps holding |
|---|---|
| 0.1 | all `log q ≥ 3` |
| 1.0 | all `log q ≥ 3` |
| 2.0 | `log q ≥ 33` (it **fails** for `log q ∈ [8, 32]`) |

so `q₀` genuinely depends on `ε₀`, and the ε₀ = 2 row shows the hypothesis is
not vacuously true at moderate `q`. Sample values at `ε₀ = 1`:

```
log q =  20 :  log X = 18.087 < log(q/2) = 19.307   ✔
log q =  50 :  log X = 44.587 < log(q/2) = 49.307   ✔
log q = 200 :  log X =173.656 < log(q/2) =199.307   ✔
```

**Statement to carry into the article:** *there is `q₀ = q₀(ε₀)` such that
`X < q/2` for all primes `q ≥ q₀`, both for fixed `λ < 1` and for
`λ = λ(q)`; the endgame case is (4.2).* This matches `referee-notes.md`
line 134 ("omverifierad inkl. endgame X < q/2").

### 4.3 Numerical corroboration of Lemma F itself

Independent check (`q = 101`, all 99 non-principal characters constructed from
a primitive root, `τ ∈ {0, 1.7, 33.3}`, `X ∈ {45, 60, 100}`): the exact
identity (i) holds to `≤ 1.8·10⁻¹⁴` (machine precision), and
`avg_χ|S_χ(τ)|²` is below `((q−1)/(q−2))Σ Λ²/n` in every case, with the gap
equal to the dropped negative term. Diagonal-sum check:
`Σ_{n≤X}Λ(n)²/n ÷ (L²/2) = 0.881, 0.941, 0.965, 0.977, 0.984` at
`X = 10², 10³, 10⁴, 10⁵, 10⁶` (→ 1, as claimed), and
`Σ_{n≤X}Λ(n)/n − log X = −0.6195, −0.5790, −0.5757, −0.5767, −0.5776`
(→ `−γ`, confirming the `+2` cushion in (3.7) is generous).

---

## 5. Answers to the four flagged questions, and remarks

**(a) Normalisation / smoothing.** `ν` unnormalised (same scale as the
article's `B ≈ ℓ + 4√X`); `P_{X,χ}` carries the constant `−1/π` and a
**sharp** cutoff `n ≤ X` which is exact by band-limitation, not an
approximation. **No Gevrey weight sits on the Dirichlet polynomial** — the
Gevrey object is the window `φ`, entering only `K`, `Φ`, `ψ`. See §1.1,
correction #2.

**(b) Archimedean part and cross terms.** `μ_κ` is deterministic per parity
block, `M(τ)² ≍ ℓ²/4π²` on `I`, with explicit growth `log(2+|τ|/T)` off it
(§3.7, (3.11), from draft Appendix B.3 which is analytic and `q`-uniform).
Cross terms: Minkowski in `L²(family)` (equivalently Cauchy–Schwarz between
the two pure parts), (3.12).

**(c) Does `ν_χ(τ)²` make sense pointwise?** Yes — `ν_χ` is a real-valued
real-analytic *function*, not a counting measure (§1.1, correction #1). No
smoothed surrogate is needed and none is introduced. The article's
`dν_{X,χ}(τ)` notation in `lem:trace` is a slip that should be normalised to
`ν_{X,χ}(τ) dτ`; **this is a recommended editorial fix to the article**, since
a reader who takes the `d` seriously will (rightly) object that `(dν)²` is
meaningless.

**(d) τ-uniformity.** (R2) needs the majorant on **all of `ℝ²`**: `ℰ₁` is the
integral of `(K² − K_∞²)ν(τ)ν(τ′)` over `ℝ²` (the lattice-tail piece), and
`ℰ₂` is the `I′`-truncation error, both unbounded regions — which is exactly
why the article inserts the parenthesis "*a flat `≪ ℓ²` pointwise claim would
be false on the unbounded region*". Lemma F is **completely τ-uniform for the
prime part** (the bound in (iii) contains no `τ` whatsoever, because the
diagonal collapse (3.5) removes every oscillating factor), so the *entire*
`τ`-dependence of `B̄` is localised in the explicit archimedean function
`M(τ)`, with the explicit growth (3.11). This is strictly stronger and more
transparent than the article's `≪ (ℓ + log(2+|τ|/T))²`, which conflated the
two parts.

**Remark R1 (which average).** Lemma F is stated for the full non-principal
average *and* for each parity block, because (R3)/(R6) work per parity while
(R2)'s Cauchy–Schwarz is over the full family. Either suffices for (R2).

**Remark R2 (only the diagonal is needed).** Lemma F bounds `avg_χ ν_χ(τ)²`,
not `avg_χ ν_χ(τ)ν_χ(τ′)`. That is legitimate *only because* (R2) applies
Cauchy–Schwarz over the family first. If a later revision of (R2) wants the
sharp off-diagonal kernel (as (R1) does), Lemma F does **not** supply it and
the `mn ≡ ±1` classes return. The scope boundary must be stated in the
article.

**Remark R3 (robustness).** If a smooth weight `W(n/X)` were later put on the
prime sum, Lemma F survives verbatim with `Λ(n)²/n` replaced by
`Λ(n)²W(n/X)²/n ≤ ‖W‖_∞² Λ(n)²/n`; nothing in §3 uses the sharpness of the
cutoff except (3.1), which only needs `supp` ⊂ `[1, X]`.

---

## 6. What the lemma replaces in (R2), and what remains (R2)'s own content

### 6.1 Replaced

The single sentence of (R2)

> `B̄(τ)² := avg_χ ν_χ(τ)² ≪ (ℓ + log(2 + |τ|/T))²`

together with its justification in `family-theorem-draft.md` Appendix C.1

> "That kernel is ≪ ℓ² pointwise: the diagonal contributes `Σ_{n≤X}Λ(n)²/n ≪
> ℓ²`, the congruence terms `≪ ℓ²·q^{(λ−1)/2}`-small by the counting of
> Lemma 4.4's proof applied with the trivial weight, and the `−1/(q−2)`-term
> `≪ X/q`"

and the corresponding sentence in C.1′

> "the prime part of the kernel is `≪ ℓ²` by the diagonal `ΣΛ²/n ≪ ℓ²` plus
> congruence classes `o(1)` — where the `mn ≡ ±1` classes use the REPAIRED
> case-(iv) counting (cycling + CS; see Lemma 4.4's updated proof)".

**Replacement text (suggested, for `latex/family-theorem.tex` §5 (R2) and
`family-theorem-draft.md` C.1/C.1′):** cite Lemma F. Three phrases must be
deleted, not softened: "*by the counting of Lemma 4.4's proof*", "*the
congruence terms*", "*the `mn ≡ ±1` classes use the REPAIRED case-(iv)
counting*". Under `X < q/2` there are no congruence terms to count and no
`mn ≡ ±1` class enters the diagonal at all.

### 6.2 What remains (R2)'s own content

1. **Bilinearity + the interchange.** `ℰ₁`, `ℰ₂` are bilinear in `(ν, ν′)`,
   and the family average (a finite sum of `q−2` terms, each absolutely
   convergent) commutes with the `ℰᵢ`-functionals. This is Appendix C.1 and
   is untouched by Lemma F.
2. **The Cauchy–Schwarz step itself:**
   `|avg_χ ν_χ(τ)ν_χ(τ′)| ≤ B̄(τ)B̄(τ′)`. One line, but it is (R2)'s, and it
   is what licenses reducing to the diagonal (Remark R2).
3. **The Lemma-5.4 port with a `τ`-dependent majorant.** The source paper's
   Lemma 5.4 is stated with a *constant* pointwise bound `B`. (R2) substitutes
   the *function* `B̄(τ)B̄(τ′)`. That the paper's proof survives this
   substitution — i.e. that the envelope integrals
   `∫ ψ(r)(ℓ + log(2 + |r|/T)) dr` and their two-dimensional analogues
   converge with the claimed size — is R2's remaining analytic content and is
   **not** established by Lemma F. Lemma F only guarantees that the majorant
   has the asserted shape. (This is the item C.1′ itself marks "*fix after
   review*".)
4. **The final accounting:** `ℰ₁ + ℰ₂ ≪ L³ℓ²·(log-factors)` against the main
   term `≍ L²Tℓ`, ratio `≍ Lℓ/T ≍ ℓ²/T = (log q)^{−ε₀} = o(1)`.
5. **The Gevrey envelope input** (article Lemma 3.3 / draft Lemma 2.3,
   `|φ̂(r − iy)| ≤ e^{L|y|/2} C_ϱ (1+w|r|)|r|^{−1} e^{−(2/3)√(w|r|)}`), proved
   in Appendix A from Cauchy's formula + Leibniz + `k`-fold integration by
   parts. **Acyclic**: it depends on nothing in §4–§5.

### 6.3 Resulting dependency graph for (R2)

```
(R2) ─┬─ Lemma F  ─┬─ character orthogonality mod prime q   [group theory]
      │            ├─ Chebyshev–Mertens Σ Λ(n)/n ≤ log x + 2 [classical]
      │            ├─ X < q/2                                [§4, arithmetic]
      │            └─ Stirling for Γ′/Γ (draft App. B.3)      [classical]
      ├─ Appendix C.1 (finite sum, interchange)
      └─ Lemma 3.3 / draft Lemma 2.3 (Gevrey envelope, App. A)

L-cong (art. 4.4 / rev-pkg 3.4) ── R5 weight ──> no longer feeds (R2).
```

The cycle `R2 → L-cong → R5 → R2` is cut at the first arrow. L-cong and R5
still form a pair (`L-cong` assumes the weight, `R5` certifies it), but that
pair is now a *leaf* consumed only by the assembly in §4/§`sec:assembly`, and
whether **that** pairing is itself circular is a separate question which
Lemma F does not address. **This must be said explicitly when reporting:
Lemma F removes (R2) from the cycle; it does not by itself prove that the
L-cong ↔ R5 pairing is well-founded.**

---

## 7. [UNSURE] register

- **[UNSURE: article vs. review-package numbering]** The task named
  "Lemma 3.4". I have taken this to be the *congruence off-diagonal* lemma
  (review-package numbering, `latex/review-package.tex:289`), because that is
  the lemma the C5 flag and (R5) actually discuss. In `family-theorem.tex`
  that lemma prints as 4.4 and *Lemma 3.4 is the tail lemma*. If the intended
  target really was the tail lemma, then Lemma F does not touch it — but the
  tail lemma has no dependency on R5 either, so no cycle exists through it.
- **[UNSURE: "§5" vs §6]** The task says "step R2 of `latex/family-theorem.tex`
  §5". In the current `.tex` the (R1)–(R6) block is
  `\section{The reduction through the source paper's §5}` = **§6**; §5 is
  "Assembly and the endgame". I read "§5" as "the section about the source
  paper's §5". No mathematical consequence.
- **[UNSURE: `dν` notation]** Whether the article's `dP_{X,χ}(τ) = …` and
  "*ŵ-weighted*" phrasing in `lem:trace` conceals an intended smoothing that
  is simply absent from the source paper's (2.5). I have proceeded on the
  reading that it does not (the paper is unambiguous), and Remark R3 shows
  the lemma is robust either way — but if a smoothing *is* intended somewhere
  in the project, its definition needs to be produced and (3.1)/(3.7) re-run.
- **[UNSURE: exact constant in (3.7)]** I used
  `Σ_{n≤x}Λ(n)/n ≤ log x + 2`. The classical explicit statement I am relying
  on is Mertens/Rosser–Schoenfeld; the exact admissible constant should be
  quoted from a fixed reference before the article cites it. Numerically the
  difference tends to `−γ` from below, so `+2` is safe for `x ≥ 2`, but a
  reference is required, not a numerical observation.
- **[UNSURE: whether (R2) can be stated with the diagonal alone]** Lemma F
  bounds only `avg_χ ν_χ(τ)²`. This is sufficient *given* (R2)'s own
  Cauchy–Schwarz step. I have not verified that no *later* step in the §5
  reduction silently requires a sharper off-diagonal bound at the same place
  (R1 does need the off-diagonal, but R1 is a separate step with its own
  accounting). Flagged as a scope question, Remark R2.
- **[UNSURE: robustness of `ℰ₁`/`ℰ₂` under a τ-dependent majorant]** §6.2
  item 3. Lemma F supplies the majorant's shape; it does not prove that
  substituting `B̄(τ)B̄(τ′)` for the constant `B²` in the source paper's Lemma
  5.4 preserves its conclusion. C.1′ itself carries the marker "*fix after
  review*" at exactly this spot. **This is now the single genuinely open item
  in (R2).**
- **NOT unsure, but corrected:** the task's chain `X < q^λ < q/2` is wrong at
  the first inequality (`X = q^λ (T/2π)^λ > q^λ`). Only `X < q/2` is true and
  only it is used. See §3.3 and §4.

---

## 8. Checklist for the Fable-verification pass

Each item is independently checkable; ✔/✘ per item, no aggregate verdict.

**Definitions and provenance**
1. `ν_{X,χ} = μ_χ + P_{X,χ}` with `P_{X,χ}(τ) = −(1/π) Re Σ_{n≤X}Λ(n)χ(n)n^{−1/2−iτ}`
   and `Π_X ≡ 0` — check against PDF p. 22 (Theorem E proof, item (i)) and
   against (2.5)/(2.6) on p. 7.
2. `ν_{X,χ}` is a function, not a measure — check (2.7) on p. 6 (`… ν_X(τ) dτ`).
3. No smoothing weight on the prime sum; the sharp cutoff `n ≤ X = e^L` is
   *exact* by `supp(f ⋆ g̃) ⊆ [−L, L]` — check the paragraph after
   Prop. 2.1, p. 7.
4. `X = (qT/2π)^λ`, `L = λℓ`, `ℓ = log(qT/2π)`, `T = (log q)^{2+ε₀}`,
   `λ(q) = 1 − 1/log log q` — check `family-theorem.tex` `sec:setup`.

**The proof**
5. (3.1): `n ≤ X < q` ⟹ no `n` is a power of `q` ⟹ the `(n,q)=1`
   restriction is vacuous and article `lem:diag`'s `O((log q)²/q)` is not
   incurred.
6. (3.2): orthogonality with the exact `−1/(q−2)` correction; check
   `φ(q) = q−1` and that the number of non-principal characters is `q−2`
   (not `q−1`) — the two `q−2`'s must be the same object.
7. (3.5): `m,n ≤ X < q`, `m ≡ n (q)` ⟹ `m = n`. Check the strictness:
   `|m−n| ≤ X−1 < q` needs `X < q + 1`; we assume much more.
8. (3.6): `2 ≤ m+n ≤ 2X < q` ⟹ class `m ≡ −n` empty. **Check that this is
   the only place `X < q/2` (rather than `X < q`) is used**, and that it is
   used only in part (ii).
9. Parity counts: `(q−1)/2` even (incl. `χ₀`), `(q−1)/2` odd, `(q−3)/2` even
   non-principal; the odd block has **no** `−1` correction. Check the two
   parity identities against `lem:chars`' parity-resolved display (note that
   `lem:chars` states them with an `O(1/q)`; Lemma F(ii) is exact, which is
   *stronger* — confirm no contradiction).
10. (3.4)/(3.7): sign of the dropped term is `≤ 0`; the diagonal bound
    `Σ Λ²/n ≤ L(L+2)` and the sharp `L²/2 + O(L)`.
11. (3.8): `(Re S)² ≤ |S|²`, and confirm that **no step anywhere in §3 uses
    `avg_χ χ(m)χ(n)`** (the same-sign / `mn ≡ 1` identity). Grep the proof
    for `χ(m)χ(n)` — it must not appear.
12. (3.11)/(3.12): the archimedean majorant and Minkowski. Check that
    draft Appendix B.3's `|μ_κ(τ) − (1/2π)log(qτ/2π)| ≤ 1/τ²` is `q`- and
    `κ`-uniform, as B.3 claims.

**The hypothesis**
13. §4.1: `X < q/2` for fixed `λ < 1`, all `q ≥ q₀(λ,ε₀)`.
14. §4.2: (4.1) ⟺ `X < q/2` at `λ(q)`; (4.2) `log q > (2+ε₀)(log log q)²` is
    sufficient. **Re-derive (4.1) independently** — it is the one place a sign
    slip would silently void the whole lemma. Confirm the ε₀ = 2 failure band
    (`log q ∈ [8,32]`), which shows `q₀` really depends on `ε₀`.
15. Confirm the task's `X < q^λ` is false and that nothing in the draft
    relies on it.

**Scope and honesty**
16. §6.3: after substitution, (R2)'s upstream set is
    {orthogonality, Mertens, `X<q/2`, Stirling, App. C.1, Lemma 3.3}. Verify
    none of these depends on §4 or §5 of the article.
17. §6.2 item 3 is *not* closed by Lemma F, and §6.3's final paragraph
    (L-cong ↔ R5 pairing not addressed) is stated, not buried.
18. Numerics of §4.3 are corroboration only and are labelled as such; no step
    of §3 rests on them.

**Formalisation (optional, if the Lean layer is extended)**
19. Lemma F(i) is the existing `family_mean_square` engine
    (`M(q) = φ(q)Σ|a|² − |Σa|²`) plus the collapse (3.5); F(ii) needs
    `sum_even_characters`/`sum_odd_characters` plus (3.6). Both are finite,
    algebraic statements — i.e. squarely inside the project's stated
    "formal verification was used for finite, algebraic and combinatorial
    components" scope. The diagonal bound (3.7) needs a Mertens estimate,
    which is analytic and should be left as a hypothesis/`axiom` or cited.
