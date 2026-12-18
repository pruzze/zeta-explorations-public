# Hostile second reading of the HYC-citation and certified-values batch

Reviewer: a Fable session that did not write the batch. Written Fri 20 Nov 2026,
00:35 CET. Read only; nothing edited or committed.

Batch reviewed: the uncommitted diff to latex/family-theorem.tex,
latex/review-package.tex and audit-25/CHANGES-251.md (section "HYC citations
and certified values (20 November)"), plus the new directory audit-25/certs/.

## Verdict

ACCEPT WITH FIXES. Two wording fixes are required (fixes 1 and 2); one
bibliographic fix is recommended (fix 3). Every certified value is stated
exactly as certified; nothing says or implies that the supremum of C2 is
attained at tau = 1; the monotonicity extension in D.7 is justified as
written; the old 0.02980 was indeed false; MD5SUMS match; the consistency
checker passes; both documents build; prose_lint output is unchanged.

## Fixes

### Fix 1 (required): "follows the argument of" overstates provenance

The E_2 chain in B.6 was written on 17 November (commit 56db7be, the 2.5.1
patch) "following the source's proof of its Lemma 5.4" (CHANGES-251.md,
line 46); the pairing with the companion's Lemma 6.3 was noticed afterwards
("Checked by me at source ... the same Delta > 2T split as the E_2 derivation
added in 2.5.1", WORKLOG 17 Nov 23:14). The PLAN box asks the text to say that
B.6 "has the structure of" Lemma 6.3. The batch instead writes "follows the
argument of", which in ordinary mathematical usage says that the argument was
taken from the cited source. The same B.6 paragraph says, two sentences
earlier, that "the source's proof runs with B̄(τ) ≤ ... in place of its
(5.4)" and, for E_1, "exactly as in the source's own proof"; the Proposition
7.1 outline says "the factor log T arising as in the source's own proof".
Two different provenances for one derivation in one paragraph is a
contradiction a referee will see. The accurate statement, true under any
reading of the history, is that the companion runs the same argument. This
does not touch Section 1's independence sentence (which concerns the first
deposit of 17 August) and is consistent with it.

family-theorem.tex, B.6 (line 2826):

Old:
```
The estimate follows the argument of \cite[Lemma~6.3]{HY26b}, with the
same bounds for $\sigma(\tau)$ on $\Delta \le 2T$ and on $\Delta > 2T$. By
```
New:
```
\cite[Lemma~6.3]{HY26b} runs the same argument, with the same bounds
for $\sigma(\tau)$ on $\Delta \le 2T$ and on $\Delta > 2T$. By
```

family-theorem.tex, Proposition 7.1 proof outline (line 1875):

Old:
```
The derivation is Appendix~B.6; it follows the argument of
\cite[Lemma~6.3]{HY26b}. The per-character double integrals
```
New:
```
The derivation is Appendix~B.6; \cite[Lemma~6.3]{HY26b} proves the
same bound by the same argument. The per-character double integrals
```

"The same bound" is checked: the companion's sum over the family is
qLℓ² log L log(2T) on the matrix scale, i.e. Lℓ² log L log(2T) per character;
ours is (E_1 + E_2)/L² ≪ L l² (log L)(log T) per character on the same scale.

CHANGES-251.md items 1 and 2 should quote the new text.

### Fix 2 (required): the HY v1 equation numbers tied to Lemma F

The new sentence says that the first version of [HY26] states the bound of
Lemma F(iv) "as (4.8) and (5.12)--(5.15)". Checked against
external-review/hua-yang-2608.16034.pdf (v1, pdftotext):

- (4.8), in Lemma 4.2: Σ_{χ≠χ0} |ν_{χ,L}(t)|² ≪ q{Q + log(|t|+2)}², uniformly
  in real t. This is the statement of F(iv) (with Q = log q in place of l).
- (5.12): F(t)² := Σ_{χ≠χ0} |ν_{χ,L}(t)|² ≪ q{Q + log(2+|t|)}². The same
  statement, restated in §5.2.
- (5.13): Σ_{χ mod q} |Σ_{n≤X} Λ(n)χ(n)n^{-1/2-it}|² = (q−1) Σ Λ(n)²/n ≪ qL²,
  the prime-part orthogonality identity (also (4.17)). This is the full-family
  form of Lemma F(i)/(iii), not the statement of (iv).
- (5.14): Σ_{χ≠χ0} |ν_{χ,L}(t)| ≤ √q F(t) ≪ q{Q + log(2+|t|)}. A first-moment
  consequence; no counterpart in Lemma F.
- (5.15): Σ_{χ≠χ0} |ν_{χ,L}(t) ν_{χ,L}(t')| ≤ F(t)F(t'). The decoupling, used
  in our B.6 as |W(τ,τ')| ≤ B̄(τ)B̄(τ'); not part of Lemma F's statement.

So (5.14) and (5.15) do not state the bound of (iv), and the sentence as
written over-cites. On the open discrepancy with HUA-YANG-COMPARISON.md J4
("(4.17)/(5.15)"): J4 is right for what J4 describes (the ≪ L² prime-part
bound and the decoupling), and wrong as a citation for the statement of
Lemma F(iv); the table row 32 of the same file ("(4.8), (5.12)–(5.15)") is
the source of the batch's over-citation. For the statement of (iv) the right
citation is (4.8) and (5.12); for the bound of (iii) it is (4.17) and (5.13).
The decoupling (5.15) needs no citation at Lemma F since it is not stated
there, and B.6 cites the companion's Lemma 6.3, whose Step 2 contains it.

family-theorem.tex, after Lemma F (lines 2534-2536):

Old:
```
The bound $\bar B(\tau) \ll l + \log(2+|\tau|/T)$ of (iv) is the
statement of \cite[Lemma~6.2]{HY26b}. The first version of \cite{HY26}
states it at the heights treated there as (4.8) and (5.12)--(5.15).
```
New:
```
The bound $\bar B(\tau) \ll l + \log(2+|\tau|/T)$ of (iv) is the
statement of \cite[Lemma~6.2]{HY26b}. The first version of \cite{HY26}
states it at the heights treated there as (4.8) and (5.12), and the
bound of (iii) as (4.17) and (5.13).
```

CHANGES-251.md item 3 and the "Verification against the sources" bullet on
HY v1 should be brought in line ("(5.14) the first moment; (5.15) the
decoupling" are correctly described there but wrongly cited in the text).
The J4 line of HUA-YANG-COMPARISON.md is a reader's record and should stay
as written; a one-line note there is optional.

### Fix 3 (recommended): Arb is named six times and never referenced

family-theorem.tex names Arb at lines 243, 1091, 2003, 3352, 3476, 3680 and
3994 and has no bibliography entry for it. A referee will ask. (The review
package has no bibliography, so "in Arb" there stays as it is.)

family-theorem.tex, Section 1 setup (line 242-243), first mention only:

Old:
```
Cauchy's formula and the Leibniz rule alone. Interval arithmetic
(Arb) certifies the enclosure
```
New:
```
Cauchy's formula and the Leibniz rule alone. Interval arithmetic
(Arb \cite{Arb}) certifies the enclosure
```

and a bibitem, placed alphabetically (before \bibitem{Bauer} or wherever the
list's order puts a J; the list is keyed, so placement does not affect
resolution):
```
\bibitem{Arb} F.~Johansson, \emph{Arb: efficient arbitrary-precision
midpoint-radius interval arithmetic}, IEEE Trans. Comput. 66 (2017),
1281--1292.
```

If this is applied, the rendered citation numbers in CHANGES-251.md's
"Rendered check" line shift by one.

## (A) Citations, checked against the sources

Sources read: external-review/hua-yang-2609.27808v1.pdf (text in the
scratchpad hyc.txt) and external-review/hua-yang-2608.16034.pdf (v1, 17 Aug
2026; pdftotext into a fresh scratch directory).

- Bib keys: `HY26` = arXiv:2608.16034 (both versions in one entry, line
  4096), `HY26b` = arXiv:2609.27808 (line 4102). Both resolve; tectonic
  builds both documents with no undefined citation.
- HYC Lemma 6.2 "Family L2 density": A_q(t) ≪ √q(ℓ + log((4T+|t|)/4T) + 1),
  A_q² = Σ_χ |ν_χ(t)|², ℓ = log(qT/2π) (HYC p.1), proof by orthogonality
  (Σ_χ |S_χ|² = (q−1)ΣΛ²/n ≪ qL²), Lemma 3.2, Minkowski. Our l is also
  log(qT/2π) (line 218). B̄ = (avg_χ ν_χ²)^{1/2} = A_q/√(q−2) up to the
  principal character; log(1+|t|/4T)+1 ≍ log(2+|τ|/T). "Is the statement of"
  is accurate for the ≪ bound of (iv). The restriction to (iv) is right:
  HYC's proof contains only the full-family orthogonality identity, not our
  nonprincipal (i), the parity blocks (ii) or the constants.
- HYC Lemma 6.3 "Family end effects": Σ_χ |tr G̃²_χ − M_χ| ≪ qLℓ² log L
  log(2T). Step 2 (truncation inside I, (27): lattice tail with
  min{log L, (jh)^{-1}}), Step 3 (σ(t) = Σ_{k<d} ψ(t−τ_k); for Δ ≤ 2T,
  σ ≪ ψ(Δ) + L min{log L, C/Δ}; for Δ > 2T, σ ≪ TLΔ^{-2}; (28) splits the
  first factor at |t−τ_k| ≤ 2T). Ours: σ(τ) ≤ ψ(Δ) + (L/2π) min(Ψ_0, C_2/Δ)
  on Δ ≤ 2T, σ(τ) ≤ dC_2Δ^{-2} on Δ > 2T, first factor split at r = 2T. The
  claim "with the same bounds for σ(τ) on Δ ≤ 2T and on Δ > 2T" is accurate.
  Lemma and equation numbers: all match.
- Over-/under-attribution: fix 1 (over, on provenance), fix 2 (over, on
  equation numbers). Lemma F(iii)'s full-family identity is HY v1
  (4.17)/(5.13); fix 2 adds that. Nothing else under-attributed: the
  decoupling is cited through Lemma 6.3; E_1 is the source's own proof and
  says so.
- Independence and priority (grep "independent"): Section 1, lines 172-176,
  "The proof as first deposited on 17 August 2026 ... was developed
  independently" concerns the first deposit; the Section 9 note (lines
  603-633) dates the companion and the v1 posting. The B.6 E_2 chain and the
  Lemma F paragraph are 2.5.1 material (17 Nov). With fix 1 there is no
  contradiction; without it the paragraph contradicts itself on which proof
  it follows, not Section 1.

## (B) Certified values, site by site

Certificates: audit-25/certs/README.md, log_c1_c3.txt, log_c2.txt,
log_float_check.txt, cert_c1_c3.py, cert_c2.py; hostile review
audit-25/CERT-REVIEW.md (all RIGOROUS). MD5SUMS.txt: all seven sums match
`md5 -r` (checked).

| site | text claims | certified | match |
|---|---|---|---|
| 4, 12 (setup, both tex) | 7.0298584066e-3 ≤ I_b < 7.0298584067e-3 | I_b in [7.0298584066e-3, 7.0298584067e-3) | exact |
| 5 (§3) | C_ρ² ≤ 6.56e8, upper bound | C_ρ² = [655869104.03 ± 1e-12] ≤ 6.56e8 | exact |
| 6 (Prop 7.3(b)) | modulus ≤ 0.02981 τ^{-2} on \|τ\| ≥ 1, both parities; not used | sup_{κ∈{0,1}, \|τ\|≥1} F_κ ≤ 0.02981 | exact; the quantity in the display is (1/2π)(Re ψ(1/4+κ/2+iτ/2) − log(\|τ\|/2)), and F = τ²·\|that\| is what cert_c2.py bounds; evenness in τ is handled (CERT-REVIEW §4) |
| 7 (D.1(v)) | I_b^{-1}e^{-4} ∈ [2.6054, 2.6055) | [2.6054065 ± 3e-20] | exact; downstream 4·2.6055 = 10.422 ≤ 10.43 and 2·2.6055·2 + 2·10.43 = 31.28 ≤ 31.3 still hold |
| 8 (D.4) | 1.05² C_ρ² ≤ 7.24e8, upper bound; κ_MT ≤ 1.05 from D.3 | [723095687.19 ± 5e-12] ≤ 7.24e8; D.3 line 3411 states κ_MT ≤ 1.05 (w = 1, λ ≤ 1, L ≥ 6) | exact |
| 9 (D.7) | 0.7636 ≤ a < 0.76363 at (6,1); a ≥ 1/2 at (2.3745,1) | [0.763627445927, 0.763627454924]; lower end 0.500004890225 | exact |
| 10 (D.7) | 1/a ≤ 1.31 for L ≥ 6, λ ≤ 1 | 1/a(6,1) = [1.3095391 ± 1e-8] ≤ 1.31 | exact at the point; extension below |
| 11 (Code and data) | enclosures of I_b, C_ρ², 1.05²C_ρ², I_b^{-1}e^{-4}; bound 0.02981 τ^{-2}; values of a | all in the logs | exact |
| 13 (review-package) | modulus ≤ 0.02981 τ^{-2}, upper bound; factor 33 | as site 6; 1/0.02981 = 33.5 | exact |

Attainment at τ = 1: no sentence in either tex file says or implies it. The
old "the largest value found being at τ = 1, κ = 0" is deleted (ledger (c),
correct). The phrase "attained near tau = 1" survives only inside
cert_c2.py's docstring, which is the TwinPrime author's text, flagged by
CERT-REVIEW item 4 and not part of the paper.

D.7 monotonicity: the sentence (pre-existing) states a nondecreasing in L and
nonincreasing in λ from a = ∫_{-1/2}^{1/2} cos(√2λs) ρ_B(L(1/2−|s|))² ds.
Checked: for |s| ≤ 1/2 and 0 < λ ≤ 1 the cosine argument lies in
[0, 1/√2] ⊂ [0, π/2), so cos > 0 and decreasing in λ, and ρ_B is
nondecreasing on [0,∞) with ρ_B = 1 beyond 1, so the integrand is
nonnegative and nondecreasing in L for every L ≥ 2 (two unit ramps fit; the
certificate's reduction is valid for L ≥ 2, and 2.3745 ≥ 2). Hence
a(L,λ) ≥ a(L,1) ≥ a(2.3745,1) ≥ 1/2 for L ≥ 2.3745, λ ≤ 1, and
a(L,λ) ≥ a(6,1) ≥ 0.7636 gives 1/a ≤ 1/0.7636 = 1.3096 ≤ 1.31 for L ≥ 6,
λ ≤ 1. Both extensions are justified as written. "λ ≤ 1" is the paper's
standing convention for λ ∈ (0,1]; no scope word was added beyond what the
preceding sentence of D.7 already fixes.

0.02980 → 0.02981: the certified point value is F_0(1) = [0.0298048072018719
± 2e-17] (log_c2.txt, line 4), which exceeds 0.02980; "at most 0.02980 τ^{-2}"
was false at τ = 1. Grep of both tex files: no other 0.02980; 0.02981 at
family-theorem.tex 2004, 3996 and review-package.tex 846.

Constants elsewhere (all consistent with the certificates): 6.56e8 at lines
1090, 3473, 3713, 3852; 7.24e8 at 3470, 3474, 3475, 3709; 2.6054/2.6055 at
3352 only; 0.7636 at 3678 and 3726 (A8, "a ≥ 0.7636 (L ≥ 6)", follows from
site 9 and the monotonicity); 1.31 at 3687 only; 2.3745 at 3679-3680 only;
7.0298584066/7 at 239-244 and review-package 89-94. C_ρ ≤ 2.6e4 (line 3472
and Lemma 3.3): √(6.5587e8) = 25610 ≤ 2.6e4; C_ρ^MT ≤ 2.7e4: 1.05·25610 =
26890 ≤ 2.7e4. The "1.1025" at 3709 is 1.05².

## Gates run by this reviewer

- `md5 -r` on the seven files in audit-25/certs/: identical to MD5SUMS.txt.
- `python3 scripts/check_consistency.py`: PASS, 0 failures, 3 pre-existing
  warnings (the 1c-locality ones).
- tectonic, both documents, output to the scratchpad: exit 0, no undefined
  citation, working tree unchanged.
- scripts/prose_lint.py on both files, HEAD vs working tree: output
  identical.

## Style notes (not fixes)

- "Interval arithmetic (Arb) certifies ..." appears five times in the
  Article with the same construction; each is one clause of provenance, as
  the math-prose rule for numerics asks. Acceptable.
- review-package writes "certified by interval arithmetic in Arb", the
  Article "(Arb)". Harmless.
- The setup sentence restates the digits of the preceding display as an
  enclosure. This is provenance, not repetition; a footnote would be the
  alternative. Not required.
