# Adversarial verification of the four ERRATA-GRADE findings in `af-review.md`

**Mandate.** Refute, if at all possible, findings E1–E4 of `af-review.md` before they go to
the authors in an erratum note. Default stance: each finding is wrong until the primary
sources force concession. All checks below were made against the primary sources directly,
never against the review's paraphrases.

**Sources used (verified identities).**
- AF paper: `external-review/alpoge-furman-2608.13637.pdf`, md5
  `4713f663c7bedf05a28eb28cf85c0e6a` (matches the requested checksum prefix), text extracted
  with `pdftotext -layout`.
- Lean formalization: `github.com/anthropics/zeta-23-lean`, tag `v1.0`, fresh shallow clone;
  `git log -1` = commit `3635e74826a4c1fcece7d1cd2b6fa75e43a00510` (matches the review's
  cited commit).
- PRZZ: arXiv:1802.10521, abstract page fetched from arxiv.org and the **full LaTeX source**
  (`RMS_PRZZ.tex`) downloaded from `arxiv.org/e-print/1802.10521`.
- v1 comparison PDF: local `claude-2026-more-than-two-thirds.pdf`.

Verdict scale: CONFIRMED / WEAKENED / REFUTED.

---

## E1 — Prop 5.5 prints `M[P_X,Π_X] ≪_χ L²√X`; its proof and the Lean give only `≪ LX`

**Verdict: CONFIRMED.**

**Does the printed proposition really say L²√X for that term?** Yes. p. 10 (immediately
before the p. 11 header), verbatim from the text layer (the radical floats in extraction):

> "Proposition 5.5 (Cross terms). M[µ, PX ], M[µ, ΠX ], M[PX , ΠX ], M[ΠX , ΠX ] ≪χ L²√X."

One uniform bound for all four terms, exactly as the review quotes.

**Does the proof deliver it?** No. The proof's last sentence (p. 10, verbatim):

> "Next, on I we have |ΠX | ≤ 3√X/T , 0 < µ ≤ l, |PX | ≤ √X (by (2.4), (5.5), T ≥ T0), and
> supτ ∫I Φ(τ − τ′)² dτ′ ≤ 2πbL; the remaining three bounds follow by inserting these sup
> bounds into the definition of M[·, ·] (an integral over a region of τ′-length T)."

With M[u₁,u₂] := ∬_{I×I} Φ(τ−τ′)²u₁(τ)u₂(τ′) (display (5.10) block, p. 9), inserting the sup
bounds for M[P_X,Π_X] gives ≤ √X·(3√X/T)·2πbL·T = 6πbLX. Since L := l = log(T/2π) and
X := e^L = T/2π are **fixed by (2.7)** (p. 4: "With L := l = log(T /2π) and X := eL = T /(2π)"),
the ratio LX/(L²√X) = √X/L = e^{L/2}/L → ∞. No normalization of Π_X ((2.1) and (2.4) checked:
|Π_X| ≤ 3√X/(1+|τ|)) and no constraint of the form X ≤ L² is in force anywhere; the paper
pins X = e^L globally. The claimed L²√X is strictly stronger than what the printed proof
yields, by an unbounded factor.

**Does the Lean really bound that same object?** Yes. `Zeta23/PrimeSideA.lean` lines 426–431
at v1.0, verbatim:

```
/-- **[prop:cross] (iii)** (§5.4): `𝓜[P_X,Π_X] ≪ L X`.  Proof (§5.4): `|P_X| ≤ √X` (H-cheb) and
`|Π_X| ≤ 3√X/T` on `I`: `≤ √X·(3√X/T)·T·2πbL ≤ 6π·LX`. -/
theorem prop_cross_PPi (_hΓ : Zeta23.GammaFacts) (hcheb : Zeta23.ChebyshevMertens)
    (hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C : ℝ, EventuallyAtCore cϱ lam (fun p F =>
      |Mform F.Phi p.T (Zeta23.PX p.X) (Zeta23.PiX p.X)| ≤ C * (p.L * p.X)) := by
```

with witness `C := 6 * π` supplied on the next line of the proof, and
`Mform Φ T u₁ u₂ = ∫ over Icc T 2T ×ˢ Icc T 2T of Φ(τ−τ′)²u₁u₂` (`Defs.lean` 150–151) — the
same object as the paper's M. The docstring itself says `𝓜[P_X,Π_X] ≪ L X`.

**Cross-checks.** (i) v1's Prop 5.7 (local v1 PDF, extraction line 1144) stated the bounds
separately with `M[PX , ΠX ] ≪ LX` — the v2 uniformization is the regression. (ii) Theorem
5.7's proof (p. 11) quotes the cross terms as `O(L²√X)` inside
`(a²L²)^{-1}(M[µ,µ]+M[PX,PX]+O(L²√X))`; with the corrected LX the contribution is
O(X/L) = O(N/L²), dominated by the final O_χ(N/L) — the review's "downstream harmless" claim
holds (M[P_X,P_X]'s own error O_χ(L²X) already contributes O(N/L)).

**Refutation attempts that failed:** alternative normalization of Π_X (none — (2.4) checked);
X ≤ L² constraint (none — X = e^L fixed); "L²√X is a valid weaker bound" (no — it is the
*stronger* claim); "the sharper bound may be true via oscillation" (possibly, but the review
already words the finding as "not delivered by its proof" and offers the oscillation route as
the alternative fix — no overstatement).

---

## E2 — Prop 5.2's error `O_χ(N log L/L²)` vs. proof/Lean/Remark 6.1's `N log L/L`

**Verdict: CONFIRMED.**

**Printed statement (p. 8), verified:** error term `O_χ(N log L / L²)` after the double
integral, exactly as the review quotes.

**Independent redo of the division.** The proof's own final displays (p. 8–9, verified in the
PDF): `|E₁| ≪ L³B² log L` and `|E₂| ≪ L² · Θ₀B · BLl ≪ L³B²l log L` (the paper's very last
line of the proof; Θ₀ ≍ log L by (5.4), the `∫_{τ∉I}|ν_X|σ ≪ BLl` step produces the factor
l ≍ log T from `2B(Θ₀ + (L/2π)Cχ(1 + log(2TΘ₀/Cχ)))` — printed on p. 9, so the l is genuine
within the method, not removable notation). Since `(aL²)²‖G̃+Ẽ‖²_HS = ∬K∞²νν′ + E₁ + E₂`
(first line of the proof) and a ≍ 1 (p. 11: `a²L² = L²(∫ψ)² + O_χ(L)`), the error in the
published normalization is `(E₁+E₂)/(a²L⁴) ≪ B²l log L/L`. With B = l + 4√X (5.7), B² ≍ X,
and N(T,2T) ≍ (T/2π)l = XL, this is `≍ X log L = N log L/L` — a full factor L above the
printed `N log L/L²`. The printed error equals exactly the E₁ contribution alone.

**Does any other part of the proof recover the extra 1/L?** No. The proof terminates at
`|E₂| ≪ L³B²l log L □`; there is no second averaging, and l is not a free parameter (L := l
is fixed in (2.7); the only λ-variation appears in Remark 6.1 with λ < 1, which makes X
smaller, not the error structure different).

**Lean check.** `Zeta23/PrimeSideA/Ends.lean` lines 143–146 at v1.0, verbatim:

```
theorem lem_ends (hΓ : Zeta23.GammaFacts) (_hcheb : Zeta23.ChebyshevMertens)
    (hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C : ℝ, EventuallyAtCore cϱ lam (fun p F =>
      |trGt2A p F - MtotalA p F| ≤ C * (p.L * p.l * Real.log p.l * (p.l ^ 2 + p.X))) := by
```

with `trGt2A := (p.L)⁻¹² * Σ_{k,l<d} G_{kl}²` (`Defs.lean` line 144) and
`MtotalA := Mform F.Phi p.T ν_X ν_X` (`Defs.lean` line 154) — i.e. exactly the paper's 𝓜.
Converting via `‖G̃+Ẽ‖² = trGt2A/(a²L²)`: kernel-checked error
`≍ L·l·log l·X / L² ≍ X log L ≍ N log L/L`. The Ends.lean header (lines ~30–31) states,
verbatim: "`|𝓔₁| ≤ … ≤ L³B² l log l — within the lemma's error (the paper gets L³B² log L
here; the slack l is free since 𝓔₂ is the dominant term anyway)`" — the formalization's own
commentary records E₂ as dominant at the weaker size. The review's transcription of this
remark is faithful.

**Internal witness.** Remark 6.1 (p. 12), verified verbatim: "…− cψ (log log T / log T))
N(T, 2T) for T ≥ T0(ψ, χ), **the log log T from Proposition 5.2**." A `N log L/L²` error from
Prop 5.2 would contribute only loglog T/log²T (dominated by the O(1/L) terms, leaving rate
c/log T with no loglog); the loglog T/log T rate is produced precisely by the corrected
`N log L/L`. Confirmed inconsistent with the printed Prop 5.2 and consistent with the fix.

**Cascade check.** Theorem 5.7's proof (p. 11) imports "+ O(N log L/L²)" verbatim and states
final error `O_χ(L⁻¹)`; under the corrected Prop 5.2 the provable form is `O_χ(L⁻¹ log L)`.
All as the review says.

---

## E3 — "previous unconditional records are 5/12 and 0.6603": 5/12 misattributed to N₀ˢ/N

**Verdict: CONFIRMED.**

**What AF's text attaches 5/12 to.** §1.1 (p. 2), verified verbatim:

> "The previous unconditional records are 5/12 for N0s/N [PRZZ20] and 0.6603 for Nd/N [Wu15]."

and §1.1's own definition table (p. 1, verified): `N0s(T1,T2) := #{ρ : …, β = 1/2, mρ = 1}
(simple zeros on the critical line)`. The abstract's "the previous unconditional records are
5/12 and 0.6603" pairs positionally with the two headline statistics (simple-and-on-line;
distinct). **The "defensible looser reading" escape is closed by §1.1**, which explicitly
writes "for N₀ˢ/N".

**What PRZZ actually proves.** From the full arXiv source `RMS_PRZZ.tex` (fetched
independently), verbatim:

- line 363: "An interim optimization of the parameters at our disposal yields
  $\kappa > 0.417293$ and $\kappa^* \ge 0.407511$ where $\kappa^*$ denotes the proportion of
  simple zeros on the critical line."
- lines 2586–2598: "Letting $\varepsilon \to 0$ yields $\kappa \ge 0.417293962$. Using only
  a linear polynomial in $Q$ yields the proportion of simple zeros on the critical line, see
  \cite{anderson, heathbrownsimple, levinsoncollected}. … yields
  $\kappa^* \ge 0.407511457$."
- Title: "More than five-twelfths of the zeros of ζ are on the critical line"; abstract: "we
  increase the current lower bound of critical zeros … to slightly over five-twelfths."

So PRZZ's 5/12-record (κ ≥ 0.41729…) is for zeros **on the line**, and their own
simple-and-on-line record is κ\* ≥ 0.407511 < 5/12. PRZZ themselves maintain the κ/κ\*
distinction (the full mollifier does not certify simplicity; only the linear-in-Q part does,
per their own citations) — so there is no reading under which PRZZ's 5/12 is a record for
N₀ˢ/N. The misattribution stands; it is conservative (understates AF's improvement) but
factually wrong. The review's proposed fix ("5/12 for N₀/N and 0.40751 for N₀ˢ/N [PRZZ20]")
is the right one.

(The 0.6603/[Wu15] half was not re-litigated beyond the review's NOT-A-DEFECT verdict; the
finding under test is only the 5/12 half.)

---

## E4 — Theorem B's proof: sign of the conductor term; Γ-shift exponent

**Verdict: CONFIRMED (both halves).**

**Printed sentence (p. 12), verified verbatim:**

> "Proof of Theorem B. Replace ζ by L(s, χ), χ primitive mod q: in (2.1), µ gains
> −(log q)/2π and the Γ-factor shifts to (1+aχ)/4 + iτ/2, Λ(n) becomes Λ(n)χ(n), and the
> pole terms are absent for χ ≠ χ0. …"

**(a) The sign.** The paper's own conventions (§2.1, verified): µ(τ) = (1/2π)Re Γ′/Γ(1/4 +
iτ/2) − (log π)/2π, entering (2.1) with a **plus** sign on the zero side, and (2.5):
∫_T^{2T} µ = N(T,2T) + O(l) — µ is the zero-counting density. For primitive χ mod q the
completed function carries (q/π)^{(s+a_χ)/2}, so the density term becomes
µ_χ = µ-analogue **+ (log q)/2π**; equivalently, N_χ(T,2T) ≈ (T/2π)log(qT/2π) grows with q,
so the gain must be positive under the paper's own sign convention. No convention within the
paper's normalization makes "−(log q)/2π" correct. Decisive internal witness — the authors'
own Lean, `Zeta23/ThmE/GammaSideChi.lean` (v1.0), header lines 9–12 and definition line 31,
verbatim:

```
(1/π)·Im ∫_L logDeriv(arch) = ∫_{T₁}^{T₂} μ_χ(t) dt,   arch(s) := q^{s/2} · Γℝ(s + κ),
where κ ∈ {0,1} is the parity (gammaFactor χ s = Γℝ(s + κ) by Even/Odd.gammaFactor_def), because
logDeriv arch = (log q)/2 + logDeriv Γℝ(·+κ) is holomorphic on Re s > 0 and on the critical line
  Re[(log q)/2 − (log π)/2 + ψ(¼ + κ/2 + it/2)/2] = π·μ_χ(t)   (μ_χ = Zeta23.ThmE.muq κ q).
```
```
def archChi (s : ℂ) : ℂ := (q : ℂ) ^ (s / 2) * Complex.Gammaℝ (s + κ)
```

The formalization's µ_χ gains **+(log q)/2π**. Printed minus sign: wrong.

**(b) The exponent.** Γ((s+a_χ)/2) at s = 1/2 + iτ is Γ((1+2a_χ)/4 + iτ/2): 1/4 for even χ,
3/4 for odd. The printed (1+a_χ)/4 gives 1/2 for odd χ under the standard
a_χ = (1−χ(−1))/2 ∈ {0,1}. Grep of the full text layer: `aχ` occurs **exactly once** in the
paper (the Theorem B proof) and is never defined, so no nonstandard {0,2}-valued convention
can be invoked; and the Lean above pins the parity to κ ∈ {0,1} with shift ¼ + κ/2 =
(1+2κ)/4. Printed exponent: wrong for odd χ.

The review's harmlessness assessment (only |µ_χ| ≪_q l and |χ| ≤ 1 are used; the Lean ThmE
chain proves the χ-facts independently) is consistent with what the ThmE files show.

---

## Accuracy notes (do not change any verdict)

1. E1: the review says the Lean proves "≤ 6π·LX"; strictly, `prop_cross_PPi` is an
   ∃C-statement whose proof supplies the witness `C = 6π` (and the docstring states
   `≤ 6π·LX`). Fine as stated in an erratum note.
2. E1: a Lean bound of LX does not *disprove* the truth of L²√X (an oscillation argument
   could conceivably prove it); the review's wording — "not delivered by its proof",
   prose-vs-Lean mismatch — already has exactly the right epistemic strength. Keep that
   wording in the note; do not claim the L²√X bound is false.
3. E2: the review's citation of the Lean via `Defs.lean line 144` for `trGt2A` is correct
   (verified: `trGt2A := L⁻² Σ_{k,l<d} G_{kl}²`), and `MtotalA` is verbatim the paper's 𝓜
   (`Defs.lean` line 154), so the normalization conversion in the review is sound.
4. E4: the sharpest single Lean witness is `GammaSideChi.lean` (quoted above), which is even
   more direct than the review's citation of `GammaFactsChiProof.lean`; consider citing it
   in the note.

---

## Summary table

| Finding | Verdict | Reason (one line) |
| --- | --- | --- |
| E1 (Prop 5.5 cross term L²√X vs LX) | CONFIRMED | p. 10 statement prints L²√X for all four terms; the printed sup-bound proof yields 6πbLX (√X/L → ∞ larger claim); Lean `prop_cross_PPi` (PrimeSideA.lean:428–431) certifies ≤ C·(L·X), C = 6π; v1 had LX. |
| E2 (Prop 5.2 error L² vs L) | CONFIRMED | Proof's own last line `|E₂| ≪ L³B²l log L` ⇒ error N log L/L, not the printed N log L/L²; Lean `lem_ends` (Ends.lean:143–146) certifies C·L·l·log l·(l²+X) ≍ N log L/L; Remark 6.1's loglog T/log T rate matches only the corrected form. |
| E3 (5/12 misattributed to N₀ˢ/N) | CONFIRMED | AF §1.1 prints "5/12 for N₀ˢ/N [PRZZ20]"; PRZZ's own TeX (line 363, 2586–2598) gives κ ≥ 0.41729 on-line and κ* ≥ 0.407511 for simple-on-line — 5/12 is the on-line record. |
| E4 (Thm B proof: sign and Γ-shift) | CONFIRMED | Paper's own µ-convention + zero-density growth force +(log q)/2π and (1+2a_χ)/4; their Lean (GammaSideChi.lean:9–12,31: `arch(s) = q^{s/2}Γℝ(s+κ)`, `ψ(¼+κ/2+it/2)`, κ ∈ {0,1}) proves both corrected forms; a_χ occurs once, undefined. |

SAFE TO SEND: yes
