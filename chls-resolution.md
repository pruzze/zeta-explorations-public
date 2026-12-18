# Resolution of the C_HLS constant (strip-theorem.md §5b)

> **VERIFIED (hostile referee pass, 14/8 evening).** Every constant
> recomputed independently (15.9191 / 15.6589 / optimum 15.7103 at
> θ = 0.202733 / remark-(ii) 7.829 < 8 / downstream 128–16, 256–32);
> Gauss-sum reduction, Farey spacing, and edge cases (T₀ = 1, K = 1,
> small X) all checked. Load-bearing note: the clean 16 REQUIRES the
> sharp Selberg form δ^{−1}+N−1 (the +N form fails for K ≤ 14); it
> is available as IK Thm 7.7 / Montgomery BAMS 1978 Thm 3 (whether
> MV 1974 itself gives N−1 is a citation nuance — cite Selberg +
> Montgomery's survey alongside). Naming note: the window is a
> boxcar in x (the sinc² Fejér shape appears in t). Verdict:
> "C_HLS DERIVATION VERIFIED (constant 16 admissible)".

**Status: RESOLVED — Route B (derive).** Date: 14/8. The draft's citation
("Iwaniec–Kowalski Thm 7.17") states the hybrid large sieve with an
unspecified ≪, so Route A cannot deliver a number without auditing IK's
implied constant through two chapters of reductions. Instead we prove the
exact inequality shape invoked in (5b) from scratch, with every constant
explicit. The proof is three classical steps — Gallagher-type window
smoothing (Gallagher 1967, Lemma 1, re-derived here with an optimized
window so the constant is explicit), the Gauss-sum reduction of the
multiplicative sieve to the additive one, and the SHARP additive large
sieve (Selberg; Montgomery–Vaughan 1974), whose constant is exactly 1.

**Result: C_HLS = 16 is admissible.**

---

## Theorem (explicit hybrid large sieve, dyadic support)

Let X ≥ 1, K ≥ 1, T₀ ≥ 1, and let (a_n) be arbitrary complex numbers
supported on X < n ≤ 2X (any support inside [1, 2X] works verbatim).
Then

    Σ_{k≤K} Σ*_{χ (mod k)} ∫_{−T₀}^{T₀} |Σ_n a_n χ(n) n^{−it}|² dt
      ≤ 16 · (K²T₀ + X) · Σ_n |a_n|².                                (HLS-16)

Σ* runs over primitive characters (k = 1 contributing the trivial
character, i.e. the pure mean-value term). The left side is unweighted;
since k/φ(k) ≥ 1 the same bound holds a fortiori with the classical
k/φ(k)-weights inserted. The sign of the exponent −it is immaterial
(|F(−t)| = |F̄(t)| and the window is symmetric).

## Proof

Fix a primitive χ (mod k), k ≤ K, and write F_χ(t) = Σ_n a_nχ(n)n^{−it}
= Σ_n c_n e^{−itν_n} with c_n = a_nχ(n), ν_n = log n.

**Step 1 (window smoothing, explicit Gallagher lemma).** For a window
half-width h > 0 put

    G_χ(x) := Σ_{|ν_n − x| ≤ h} c_n     (x ∈ ℝ).

G_χ is a finite sum of indicator functions, and its Fourier transform
(convention ĝ(t) = ∫ g(x)e^{ixt}dx, Plancherel ∫|ĝ|² = 2π∫|g|²) is

    Ĝ_χ(t) = Σ_n c_n e^{iν_n t} · (2 sin(ht))/t = F_χ(−t) · 2h·sinc(ht),

with sinc(u) = sin(u)/u. Hence by Plancherel

    ∫_ℝ |F_χ(−t)|² · 4h² sinc²(ht) dt = 2π ∫_ℝ |G_χ(x)|² dx.

sinc² is decreasing on [0, π], so if hT₀ ≤ π then sinc²(ht) ≥
sinc²(hT₀) for |t| ≤ T₀, and (the integrand being nonnegative)

    ∫_{−T₀}^{T₀} |F_χ(t)|² dt ≤ (π / (2h² sinc²(hT₀))) ∫_ℝ |G_χ(x)|² dx.   (1)

**Step 2 (multiplicative sieve at each x, constant exactly 1).** Fix x.
The coefficients b_n = a_n·1[|log n − x| ≤ h] are supported on the
consecutive integers of the interval [e^{x−h}, e^{x+h}], which — when it
meets the support (X, 2X], i.e. e^{x−h} ≤ 2X — contains

    N_x ≤ (e^{x+h} − e^{x−h}) + 1 = e^x·2sinh(h) + 1 ≤ 2X(e^{2h} − 1) + 1

integers. For primitive χ (mod k), χ(n)τ(χ̄) = Σ_{a (k)} χ̄(a)e(an/k)
for ALL n, and |τ(χ̄)|² = k, so with S(α) = Σ_n b_n e(nα), character
orthogonality gives the classical identity-then-inequality

    Σ*_{χ (k)} (k/φ(k)) |Σ_n b_nχ(n)|² ≤ Σ_{a (k), (a,k)=1} |S(a/k)|².

Summing over k ≤ K, the points a/k are the Farey fractions of order K,
which are δ-well-spaced mod 1 with δ = K^{−2} (distinct a/k, a'/k'
differ by ≥ 1/(kk') ≥ 1/K²). The sharp large sieve
(Selberg; Montgomery–Vaughan, *Hilbert's inequality*, J. LMS 1974:
Σ_r |Σ_{M<n≤M+N} b_n e(nt_r)|² ≤ (N − 1 + δ^{−1})Σ|b_n|², constant
exactly 1) gives, since k/φ(k) ≥ 1,

    Σ_{k≤K} Σ*_{χ (k)} |Σ_n b_nχ(n)|² ≤ (K² + N_x − 1) Σ_{|log n − x|≤h} |a_n|²
      ≤ (K² + 2X(e^{2h} − 1)) Σ_{|log n − x|≤h} |a_n|².               (2)

**Step 3 (assemble and optimize).** Sum (1) over k ≤ K and primitive χ,
insert (2) under the x-integral, and use
∫_ℝ Σ_{|log n − x|≤h}|a_n|² dx = 2h Σ_n |a_n|²:

    LHS(HLS-16) ≤ (π/(2h² sinc²(hT₀))) · (K² + 2X(e^{2h}−1)) · 2h Σ|a_n|²
               = (π/(h·sinc²(hT₀))) · (K² + 2X(e^{2h}−1)) · Σ|a_n|².

Choose h = 1/(5T₀) (so hT₀ = 1/5 ≤ π; note the fixed value makes
the K²-coefficient exactly linear in T₀). The K²-coefficient is

    π·(1/5)/sin²(1/5) · K²T₀ = 15.9191… · K²T₀,

and, using that u ↦ (e^{cu}−1)/u is increasing so
T₀(e^{2/(5T₀)} − 1) ≤ e^{2/5} − 1 for T₀ ≥ 1, the X-coefficient is

    2π·(1/5)·(e^{2/5}−1)/sin²(1/5) · X = 15.6589… · X.

Both coefficients are < 16, hence (HLS-16). ∎

*Remarks.* (i) The method's optimum is ≈ 15.71 (at hT₀ ≈ 0.2027); 16 is
chosen for a clean statement. Nothing downstream is sensitive to the
value. (ii) For coefficients supported on [1, N] the same proof gives
≤ 16(K²T₀ + N/2)Σ|a_n|², the familiar (K²T + N)-shape with room.
(iii) All three ingredients are classical: Step 1 is Gallagher
(Mathematika 14 (1967), Lemma 1) with the window optimized instead of
his h = 1/(2T₀); Step 2 is e.g. IK Thm 7.13 / Montgomery, *Topics*,
Ch. 3; the sharp additive sieve is Montgomery–Vaughan 1974 and Selberg
(unpublished, see Montgomery's survey *The analytic principle of the
large sieve*, BAMS 1978).

---

## Mapping onto the §5(5b) use site — mismatch ledger

1. **Weights.** (5b) invokes the UNWEIGHTED sum over primitive χ; the
   classical statements carry k/φ(k) ≥ 1 on the left. (HLS-16) is
   stated unweighted, obtained from the weighted form a fortiori — the
   direction of the discrepancy is the safe one. The 1/φ(k)-weights of
   the assembly enter afterwards via Rosser–Schoenfeld exactly as the
   draft already does.
2. **Primitivity.** (HLS-16) is for primitive characters only — matching
   Σ*_χ in (5b). No induced-character bookkeeping needed here (that
   lives in the draft's §2/§7 reductions, already closed in round 4).
3. **Dyadic k.** The block κ ≤ k < 2κ is bounded by the full sum k ≤ K₁
   with K₁ = 2κ (all terms nonnegative). Matches the draft's use.
4. **Window.** (5b) integrates over [−2T, 2T] ⊇ shifted (T, 2T]:
   instantiate T₀ = 2T. The hypothesis T₀ ≥ 1 holds with enormous room
   since T = (log Q)^{2+ε₀}. The τ-twist absorption (effective
   ordinates inside [−2T, 2T]) is the draft's existing check, unchanged.
5. **Coefficients.** a_m = Λ(m)w(m)m^{−1/2} on (X, 2X], so
   Σ|a_m|² = M₂ exactly as defined in (5a).
6. **n^{−it} vs n^{it}.** Immaterial (symmetric window).

**Downstream numbers.** With C_HLS = 16 instantiated (K₁ = 2κ, T₀ = 2T):

    Σ_{κ≤k<2κ} Σ*_χ ∫_{−2T}^{2T} |A_χ|² dt ≤ 16·((2κ)²·2T + X)·M₂
                                          = (128κ²T + 16X)·M₂,

so the weighted block obeys ≤ C₀ loglog 4κ·(128κT + 16X/κ)·M₂ and the
(5c) dyadic sum gives ≤ C₀ loglog 4K·(256KT + 32X/κ₊)·M₂. I.e. the
draft's placeholder constants "16/32/4" become "128/256/32" — as the
draft itself flags ("every 16/32/4 downstream is modulo C_HLS"), this
touches no exponent: (5c)'s conclusion ≪ Q^{1+ε−ε_C}(log Q)^A stands
verbatim.

---

## Drop-in replacement paragraph for §5(5b)

> **(5b) Hybrid large sieve, weighted dyadic block.** We use the
> following explicit hybrid large sieve inequality (HLSI), proved from
> scratch in chls-resolution.md by Gallagher's window-smoothing method
> [Gallagher, Mathematika 14 (1967), Lemma 1] combined with the sharp
> Selberg–Montgomery–Vaughan additive large sieve (constant exactly 1)
> [Montgomery–Vaughan, J. London Math. Soc. 8 (1974)]: for T₀ ≥ 1,
> K ≥ 1 and arbitrary complex a_n supported on (X, 2X],
>
>     Σ_{k≤K} Σ*_{χ (k)} ∫_{−T₀}^{T₀} |Σ_n a_n χ(n)n^{−it}|² dt
>       ≤ C_HLS·(K²T₀ + X)·Σ|a_n|²,      **C_HLS = 16**
>
> (unweighted over primitive χ, hence a fortiori from the classical
> k/φ(k)-weighted form; the literature versions — Gallagher 1967
> Thm 1, IK — state only ≪, which is why the constant is derived
> rather than cited). Applied with K = K₁ = 2κ and T₀ = 2T (the
> symmetric window [−2T, 2T] ⊇ the shifted (T, 2T], the τ-twist's
> effective ordinates checked to stay inside), the dyadic block
> κ ≤ k < 2κ obeys
>
>     Σ_{κ≤k<2κ} Σ*_{χ (k)} ∫_{−2T}^{2T} |A_χ(t)|² dt
>       ≤ 16·(8κ²T + X)·M₂ = (128κ²T + 16X)·M₂.
>
> By Rosser–Schoenfeld 1/φ(k) ≤ (C₀ loglog 4κ)/κ with
> C₀ = e^γ + o(1) ≤ 2 in our range — the loglog is a polylog and is
> carried:
>
>     Σ_{k≍κ} (1/φ(k)) Σ*_χ ∫ |A_χ|²
>       ≤ C₀ loglog 4κ·(128κT + 16X/κ)·M₂.
>
> (Correspondingly, the (5c) dyadic summation reads
> Σ_blocks ≤ C₀ loglog 4K·(256KT + 32X/κ₊)·M₂; the exponent chain and
> the budget comparison there are unchanged.)
