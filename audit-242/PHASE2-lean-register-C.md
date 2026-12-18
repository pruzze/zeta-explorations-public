# PHASE 2 — Register C: formal-verification claims and the moderator read

Target: `latex/family-theorem.tex`, Version 2.4.3-draft, build id `13d84fe`
(3735 lines). Audited 4 September 2026, 23:43 CEST. No tex or Lean file was
edited. The audit was made against the Lean sources, the build, and the
vendored headers only; the project's own notes (`audit-242/`,
`repositioning/`, `WORKLOG.md`, `PLAN.md`, `PLAN-HUMAN.md`) were not read.

---

## 0. Machine facts established for this audit

### 0.1 Recount (own files = the `.lean` files directly in `lean/ZetaGap/ZetaGap/`)

Counting lines matching `^theorem ` or `^lemma `:

| File | Decls | Built? |
| --- | ---: | --- |
| `Basic.lean` | 0 | yes |
| `BbarBound.lean` | 9 | yes |
| `CauchyEnvelope.lean` | 6 | yes |
| `DecouplingLemma.lean` | 5 | yes |
| `FamilyInputs.lean` | 20 | yes |
| `FamilyTheorem.lean` | 11 | yes |
| `GevreyOptimize.lean` | 5 | yes |
| `HeightAxis.lean` | 27 | yes |
| `InnerIntegralWeight.lean` | 19 | yes |
| `Lemma42.lean` | 6 | yes |
| `Lemma44.lean` | 28 | yes |
| **`ParityDecoupling.lean`** | **9** | **NO — does not compile** |
| `PartII.lean` | 15 | yes |
| `RankTraceCertificate.lean` | 3 | yes |
| `Upstream.lean` | 0 | yes |
| **total** | **163** | **154 built** |

`Upstream/**`: 83 files, **1063** declarations by the same pattern. The
looser pattern (allowing leading whitespace / `private` / `protected` /
`nonrec`) gives 166 own and 1140 vendored; the article does not state its
counting convention, `lean/ZetaGap/README.md` does (`^theorem`/`^lemma`,
counted 4 September 2026).

`sorry` in own files: exactly one proof term, `FamilyTheorem.lean:372`
(`family_averaged_two_thirds`). The other two hits are prose in docstrings.
`sorry` in `Upstream/**`: three hits, all inside provenance comments
(`FromPNTPlus/StrongPNTPrefix.lean:14`, `FromPNTPlus/Mertens.lean:41–42`)
describing material deliberately *not* ported. No vendored proof term.

### 0.2 The `ParityDecoupling` finding

`ZetaGap.lean` (the root module, and the sole default target — the lakefile
declares `defaultTargets = ["ZetaGap"]` and a `lean_lib` whose glob defaults
to the root module alone) imports:

```
Basic, BbarBound, GevreyOptimize, PartII, InnerIntegralWeight,
FamilyInputs, Upstream, RankTraceCertificate, HeightAxis
```

The transitive closure of those reaches every own file **except**
`ParityDecoupling.lean`: nothing anywhere in the repository imports it
(`grep -rn ParityDecoupling lean/` returns only the file itself).
Consequently:

* `.lake/build/lib/lean/ZetaGap/ParityDecoupling.olean` **does not exist**
  (14 own `.olean` files are present, 83 `Upstream` ones).
* `lake build` reports green because it never compiles the file.
* `lake env lean ZetaGap/ParityDecoupling.lean` **exits 1 with six errors**:

```
ParityDecoupling.lean:206:4  error: Type mismatch: After simplification, term …
ParityDecoupling.lean:213:17 error: Tactic `subst` failed …
ParityDecoupling.lean:226:4  error: Tactic `rewrite` failed: Did not find an occurrence …
ParityDecoupling.lean:288:2  error: Type mismatch: After simplification, term …
ParityDecoupling.lean:391:4  error: No goals to be solved
ParityDecoupling.lean:412:2  error: No goals to be solved
```

Provenance of the situation: the commit that introduced the file
(`7b097cf`) records "build green 8794 jobs, 136 theorems, 1 intentional
sorry" and, in the same message, that the authoring agent terminated on
quota before its plan pass. The file was never wired into the root module,
so no build has ever checked it.

**Machine-verified own declarations are therefore 154, of which 153 are
closed and 1 is the intentional specification `sorry`.** Nine declarations
are counted by the article but are neither built nor currently provable.

### 0.3 `#print axioms` (built via `lake env lean`, toolchain v4.33.0-rc2)

| Declaration | Axioms |
| --- | --- |
| `ZetaGap.lemma44_total` | propext, Classical.choice, Quot.sound |
| `ZetaGap.lemma44_total_sharp` | propext, Classical.choice, Quot.sound |
| `ZetaGap.PartII.certificate_closed_form` | propext, Classical.choice, Quot.sound |
| `ZetaGap.Family.certificate_support_two` | propext, Classical.choice, Quot.sound |
| `ZetaGap.PartII.family_mean_square_counting` | propext, Classical.choice, Quot.sound |
| `ZetaGap.cauchy_envelope_bound` | propext, Classical.choice, Quot.sound |
| `ZetaGap.pow_mul_exp_neg_le` | propext, Classical.choice, Quot.sound |
| `ZetaGap.pow_self_le_exp_mul_factorial` | propext, Classical.choice, Quot.sound |
| `ZetaGap.gevrey_optimize` | propext, Classical.choice, Quot.sound |
| `ZetaGap.decoupling_identity` | propext, Classical.choice, Quot.sound |
| `ZetaGap.ranktrace_certificate` | propext, Classical.choice, Quot.sound |
| `ZetaGap.ranktrace_certificate_distinct` | propext, Classical.choice, Quot.sound |
| `ZetaGap.Family.Hfun_endgame` | propext, Classical.choice, Quot.sound |
| `ZetaGap.Family.sum_primitive_characters_of_prime` | propext, Classical.choice, Quot.sound |
| `ZetaGap.Family.conductor_changeLevel_of_isPrimitive` | propext, Classical.choice, Quot.sound |
| `ZetaGap.PartII.certificate_mono` | propext, Classical.choice, Quot.sound |
| `ZetaGap.PartII.mF_integral_left` | propext, Classical.choice, Quot.sound |
| `ZetaGap.PartII.mF_integral_right` | propext, Classical.choice, Quot.sound |
| **`ZetaGap.Family.family_averaged_two_thirds`** | propext, **sorryAx**, Classical.choice, Quot.sound |

Vendored spot-check, same three axioms and no `sorryAx`:
`RHLinalg.rank_trace_ineq`, `RHLinalg.rank_trace_ineq_two`,
`Zeta23.ThmE.localCountChi_uniform_proof`, `Zeta23.MV.mv_hilbert`.

**Exactly one declaration depends on `sorryAx`, and it is the intended one.**
No other named declaration is contaminated. That part of the article's claim
is exactly right.

### 0.4 Upstream provenance (Section 8 footnote, lines 2046–2050)

| Footnote asserts | Repository says | Verdict |
| --- | --- | --- |
| `zeta-23-lean`, tag `v1.0` | every vendored header: "tag v1.0 (commit `3635e74826a4c1fcece7d1cd2b6fa75e43a00510`)"; `NOTICE` agrees | OK |
| toolchain v4.33.0-rc2 | `lean-toolchain`: `leanprover/lean4:v4.33.0-rc2` | OK (but this is *this* project's toolchain; the footnote asserts it of the upstream repo, which cannot be checked from here) |
| Mathlib `51e6992efd06` | `lake-manifest.json`: mathlib rev `51e6992efd06126df61a496bebf8f49482a4e129` | OK (same caveat) |
| "`#print axioms` returns only propext, Classical.choice, Quot.sound, with no `sorry`" | true of every vendored declaration checked here; **unverifiable for the upstream repository as a whole**, and the vendored headers themselves say sorry-bearing upstream material was truncated away (`Mertens.lean`: "the sorry'd `E₁Λ.bounded` … is not ported"; `StrongPNTPrefix.lean`: "sorry-free prefix, truncated before …") | imprecise — see A1-11 |

---

## 1. AUDIT 1 — every claim about formal verification

Line numbers are `latex/family-theorem.tex`.

| # / location | Quote | Verdict | Fix |
| --- | --- | --- | --- |
| **A1-1** L2369–2373 (App. A.5) | "163 theorem declarations in Lean~4 + Mathlib in the project's own files (162 closed; one intentional specification `sorry`: the main theorem …)" | **FALSE.** 163 is the correct *line count*, but 9 of them (`ParityDecoupling.lean`) are in a file that is not in the build target, has no `.olean`, and fails to compile with six errors. Machine-closed is 153, not 162. | "154 theorem declarations built in the project's own files (153 closed; one intentional specification `sorry`…). A further nine declarations in `ParityDecoupling.lean` (Lemma F(ii)) are not currently in the build." Or repair the file and restore 163/162. |
| **A1-2** L55 (title-page thanks) | "Lean~4 + Mathlib, 163 theorems in the project's own files" | Same inflated count, on the title page. Also silently includes the 27 `HeightAxis` declarations that A.5 itself calls "not used in this article". | Use the built count; or "154 theorems, of which 127 bear on this article". |
| **A1-3** L2114–2115 (§8) | "formal verification (Lean~4, 163 theorems in the project's own files)" | Same inflated count, third occurrence. | As A1-1. |
| **A1-4** L2380–2381 (A.5) | "`DecouplingLemma`, `ParityDecoupling` and `BbarBound` (Lemma~F(i)--(iv) and the parity bookkeeping of B.7)" | **Two defects.** (a) `ParityDecoupling` = Lemma F(ii) does not compile. (b) Lemma F(iv) is *not* proved outright: `BbarBound.lean`'s `Bbar_rms_le`/`Bbar_sq_le` carry the archimedean Stirling bound as an explicit **hypothesis `hstirling`** (the file header: "The single analytic input not proved in this repository is the Stirling bound … Γ'/Γ estimates are wired nowhere in the repo yet"), plus thresholds `q ≥ 5000`, `l ≥ 4000` that the article's `o(1)` hides. | "…(Lemma F(i) and (iii); F(iv) modulo the archimedean Stirling bound, which is carried as a hypothesis; F(ii) not currently building)." |
| **A1-5** L2491–2492 (App. B.1 fn) | "Lemma~F(i)--(iii) and the parity bookkeeping of B.7 are formalized in Lean (Step~3's Mertens input is cited, not formalized)" | **Contradicts A.5**, which claims (i)–(iv). Also (ii) is the broken file, so the true built set is (i) and (iii). The parenthetical names the Mertens input as the unformalized one; the actual missing input in `BbarBound` is Γ'/Γ (Stirling), and Lemma44 *does* prove the Chebyshev–Mertens layer. | Make the two statements token-identical and correct: "Lemma F(i) and (iii) are formalized in Lean; F(iv) is formalized modulo an archimedean Stirling hypothesis." |
| **A1-6** L2378–2379 (A.5) | "`Lemma44` (the four counting lemmas and `lemma44_total`)" | **Imprecise — points at the wrong theorem.** `lemma44_total`'s own docstring: "this total collects the CRUDE case (iv) … the article's endgame uses the sharp collection `lemma44_total_sharp` below." Both are axiom-clean; the article names the one it does not use. | Name `lemma44_total_sharp`. |
| **A1-7** L2188–2189 (§7 fn) | "Lean: `certificate_closed_form`, `certificate_support_two`, `family_mean_square_counting`." attached to "Endpoints $H_2(1)=2/3$, $H_2(2)=11/12$; monotone." | **Imprecise.** `certificate_support_two` (FamilyTheorem) does prove $2-m_F(2)=11/12$ from `gue_integral_left`/`right` — checked, genuine. But the endpoint $H_2(1)=2/3$ and the monotonicity are proved by `certificate_one`, `certificate_two`, `certificate_mono` in `PartII.lean`, which the footnote does not name; and the *closed form* needs `mF_integral_left`+`mF_integral_right` in addition to `certificate_closed_form`, which alone is only the algebraic identity given the evaluated integrals. `family_mean_square_counting` is unrelated to the endpoints (it is the $M(q)$ counting bound). | "Lean: `mF_integral_left`, `mF_integral_right`, `certificate_closed_form` (the closed form); `certificate_one`, `certificate_two`, `certificate_mono` (endpoints and monotonicity); `certificate_support_two` (the support-2 value)." |
| **A1-8** L879 fn | "$\|h^{(k)}\|_{\infty,(0,1)} \le (k!)^2 9^k$ — Formalized in Lean; see Appendix A." | **Over-states, though A.1 repairs it.** The Lean statement `cauchy_envelope_bound` is the *scalar* chain $k!(2/t)^k e^{-2/(9t)} \le (k!)^2 9^k$. The Cauchy-formula step (holomorphy of $h$ on $\Re z>0$, $|h|\le1$ on the disc, hence the derivative bound) is **not** formalized — `CauchyEnvelope.lean` contains no complex analysis at all, only six scalar/counting lemmas. A.1 discloses this in its parenthetical, so the reader who follows the pointer is told. | Change the footnote to "The scalar envelope behind this bound is formalized in Lean (`cauchy_envelope_bound`); the Cauchy-formula step is not. See A.1." |
| **A1-9** L2292–2293 (§9 fn) | "The corner evaluations are Lean-checked." | **Unfindable.** No identifier is named, and A.5 has no entry for "corner evaluations". A reader cannot resolve this footnote from A.5. | Name the declarations (`certificate_one`, `certificate_two`, `certificate_mono`), or delete the footnote. |
| **A1-10** L2019–2023 (§7) | "The composite-$q$ M\"obius layer is proved in Lean, including the conductor-invariance lemma, with the main-theorem specification the single intentionally unproved declaration" | **TRUE and well done.** `conductor_changeLevel_of_isPrimitive`, `sum_conductor_fiber`, `sum_primitive_characters_nat`, `sum_primitive_characters_of_prime` all axiom-clean; `family_averaged_two_thirds` is the only `sorryAx` user. | Keep. |
| **A1-11** L2046–2050 (§8 fn) | "`zeta-23-lean`, tag `v1.0`, toolchain v4.33.0-rc2, Mathlib `51e6992efd06`; `#print axioms` returns only `propext`, `Classical.choice`, `Quot.sound`, with no `sorry`." | **Imprecise scope.** Tag, commit, toolchain and Mathlib rev all check out against the vendored headers, `NOTICE`, `lean-toolchain` and `lake-manifest.json`. The axiom claim is asserted of the *upstream repository*, which cannot be checked here; and the vendored `FromPNTPlus` headers state that upstream carries `sorry`-bearing material which was truncated rather than ported. As written the sentence reads as "the whole upstream repo is sorry-free". | Scope it: "`#print axioms` on its Theorem A and Theorem B returns only propext, Classical.choice, Quot.sound." |
| **A1-12** L2024–2027 (§7) | "a 42-node dependency plan … eighteen of its nodes are importable from the source campaign's Lean development" | **TRUE.** `formalization-plan.md` L248 "**42 nodes**, in five layers"; L330 "**18 importable/adaptable from `zeta-23-lean`**". "importable" slightly drops "/adaptable". | Keep; optionally restore "importable or adaptable". |
| **A1-13** L286 (§2 Status) | "nothing is yet externally refereed, and the analytic \S3--\S6 are not formalized in Lean." | **TRUE and exactly the right disclosure.** Corroborated by the plan's own "6 done" of 42 nodes. | Keep verbatim. |
| **A1-14** L2373–2376 (A.5) | "a further 1063 declarations vendored from that development and from PrimeNumberTheoremAnd (`Upstream/`) are imported, not claimed." | **TRUE.** Recount gives exactly 1063 by the stated pattern; the four vendored theorems spot-checked are axiom-clean; NOTICE carries the full provenance chain. "imported, not claimed" is the right formula. | Keep verbatim. |
| **A1-15** L2385–2386 (A.5) | "`HeightAxis` (elementary pieces of the height-axis extension, not used in this article)" | **TRUE and honest** — but it means 27 of the headline 163 do not support this article. The headline number does not say so. | Keep the parenthetical; adjust the headline count as in A1-2. |
| **A1-16** A.5 file list as a whole | 13 files listed | **Complete and exact**: the 13 listed files carry exactly 163 declarations (the two unlisted own files, `Basic.lean` and `Upstream.lean`, carry zero). The descriptions match the sources except as noted in A1-4/A1-6. | Keep the structure. |
| **A1-17** L1212 / L1602 / L1740 (three "formalized in Lean; see A.5" footnotes) | e.g. "The identities and counting estimates of this section are formalized in Lean; see Appendix A, A.5." | **A.5 does let a reader find these two** (L1212 → `Lemma42`/`Lemma44`; L1602 → `FamilyTheorem` H-endgame + `Lemma44`). **L1740 fails**: it points at "the Lemma-F diagonal identity", i.e. F(i)/(ii), and A.5 routes F(ii) to the non-building `ParityDecoupling`. | Once A1-1/A1-4 are fixed, L1740 resolves. Consider naming one declaration per footnote. |
| **A1-18** `lean/ZetaGap/README.md` | "**163 theorems in the project's own files, 1 intentional `sorry`** … the build is green at toolchain v4.33.0-rc2 (8795 jobs)." and the table row "`ZetaGap/ParityDecoupling.lean` \| Lemma F(ii): the decoupling identity on the even and odd parity blocks." | **Same defect as A1-1, plus a second one**: "the root module imports PartII, so this covers the library" (Building section) is false — the root module's closure omits `ParityDecoupling`. The README is the document a reviewer will check first. | Correct the count; either wire `ParityDecoupling` into `ZetaGap.lean` and fix its six errors, or mark the row "not currently building". Add `globs = #[.andSubmodules \`ZetaGap]` to the lakefile so an orphaned file can never again pass as green. |

### Statement-level reading of the ten named declarations

Each Lean statement was read, not just the name.

* `pow_self_le_exp_mul_factorial` — `(k:ℝ)^k ≤ exp k * k!`. Matches L2338–2339 exactly.
* `pow_mul_exp_neg_le` — `s^k·e^{−as} ≤ (k/(a·e))^k` for `k≥1`, `a,s>0`. This is the Laplace-maximum step of A.1; the article cites it for "maximizing $t\mapsto(2/t)^k e^{-2/(9t)}$ at $t=2/(9k)$" — correct, and the Lean form is the general one.
* `cauchy_envelope_bound` — `k!·(2/t)^k·e^{−2/(9t)} ≤ (k!)²·9^k` for `k≥1`, `t>0`. See A1-8: hypotheses `0<k`, `0<t`; no holomorphy content.
* `gevrey_optimize` — `∃ k ≥ 1, (k+1)·(k!)²·9^k/x^k ≤ e^{9/2}·(1+x)·e^{−(2/3)√x}` for `x ≥ 1`. Carries a threshold `1 ≤ x` the article's A.3 does not display, and yields the `(1+x)` prefactor the docstring says cannot be removed. A.3 writes `C_ϱ(1+w|r|)|r|^{−1}e^{−(2/3)√(w|r|)}` — consistent.
* `decoupling_identity` — hypotheses `q.Prime`, `X < q`. The article's Lemma F(i) hypothesis is `2 ≤ X < q/2`; Lean's `X < q` is weaker (fine — Lean proves more), but `q.Prime` is needed and stated in both.
* `ranktrace_certificate` — `4·rtrace Â − 2N − frobSq Â ≤ s₁` under `Â = P₁+Q'`, `P₁` PSD, `Q'` Hermitian, `rank P₁ ≤ s₁`, `rtrace P₁ ≤ s₁`, `posIndex ≤ s₂+p`, `s₁+2s₂+2p ≤ N`. **The article does not say that these four hypotheses are carried, not discharged**: the file header is explicit that "Discharging those hypotheses at the Gram matrix of §1 is nodes Z3/Z7/Z8, not this file". A.5's "`RankTraceCertificate` (Lemma 3.2, Step 3)" is accurate only because it says *Step 3*.
* `ranktrace_certificate_distinct` — the 5/6 branch; same hypothesis set. Also hypothesis-carrying.
* `certificate_closed_form` — pure algebraic identity in `lam ≠ 0`; the integral evaluation is `mF_integral_left`/`right`. See A1-7.
* `certificate_support_two` — `2 − (1/2 + (∫₀¹(1−α/2)α + ∫₁²(1−α/2))) = 11/12`. Verified to be exactly $2-m_F(2)$ after the substitution $(1/2)(2-\beta)=1-\beta/2$. Genuine.
* `family_mean_square_counting` — `∑_{χ≠1} normSq(∑_{n≤X} aₙχ(n)) ≤ φ(q)·(⌊X/q⌋+1)·∑ normSq(aₙ)`, hypotheses `[NeZero q]`, `0 < q`, and `aₙ = 0` off the units. Genuine and unconditional; it is a counting bound, not an endpoint evaluation.
* `family_averaged_two_thirds` — the specification: `∀ ε>0, ∃ Q₀, ∀ q prime ≥ Q₀, (2/3−ε)·∑ Ncount ≤ ∑ N0simple`, with `T = height ε₀ q`. Faithful to Theorem 1.1 (the `O(1/log log q)` is relaxed to `ε`, which is weaker and honest). Proof is `sorry`.

---

## 2. AUDIT 2 — the arXiv-moderator read

Reading as a math.NT moderator deciding whether an unknown first-time
submitter's AI-produced manuscript stays in math.NT.

| # / location | Quote | Verdict | Fix |
| --- | --- | --- | --- |
| **M-1** L68–73 (abstract) | "We outline a proof that at least $2/3-o(1)$ … — as a ratio of counts aggregated over the family, the normalization fixed in Section 2 — unconditionally — the statement flagged as open in Remark~7.2(iii) of …" | **(a)/(c)** One 120-word sentence with four interruptions and three em-dash asides. Worse: "We **outline** a proof" against L78's "the family average **proved** here" in the same abstract. A moderator reads "outline" as "not a proof" and stops. | Two sentences. Decide: "We prove" or "We give a proof outline". Do not use both. |
| **M-2** L73–74 (abstract) | "the statement flagged as open in Remark~7.2(iii) of *``More than two thirds…''* (2026)" | **(a)** The paper's entire positioning rests on a remark in a **non-archival CDN PDF that no longer contains it** (closing notes, L3636: the revision "removed Remark 7.2 entirely"). A moderator cannot check the paper's central framing claim. | Frame against the *released* AF26 instead, and relegate the v1 remark to a footnote with the archived copy. |
| **M-3** L90–93 (abstract) | "At the first deposit (17 August 2026) the cell — fixed prime modulus *in* the polylog window — was to our knowledge unoccupied, with no record claim in either neighboring class." | **(a)** A dated priority claim in the abstract, from an unknown submitter, immediately after the abstract has conceded (L87–89) that the result is now contained in Hua–Yang. Reads as territory-staking about a claim already superseded. | Delete from the abstract. §3 already carries the timeline. |
| **M-4** L93–94 (abstract) | "The extended summary below states the positioning, the bridge corollary, and the Part~II program." | **(c)** A table-of-contents sentence inside an abstract. | Delete. |
| **M-5** L87–89 (abstract) | "*Note added 25 August 2026:* the theorem's window is now contained in the extended range of Hua--Yang … whose introduction cites this deposit" | **(d)** with one snag. Volunteering that your own result is subsumed is the single most credibility-buying sentence in the manuscript — keep it. "whose introduction cites this deposit" is the one clause that reads as jockeying. | Keep the note; drop "whose introduction cites this deposit" (it is in §3 already). |
| **M-6** L112–120 (ext. summary) | "The window is infrastructure, not the idea: the argument needs a weight with three properties …, and Appendix A exhibits one." | **(d)** Exactly the right register: names what the contribution is *not*. | Keep verbatim. |
| **M-7** L140–146 (ext. summary) | "a cell that, at the first deposit … and after a dedicated literature search (repository, `literature-fixed-modulus.md`), no prior theorem occupied; … we make no record claim in either." | **(a)+(c)** The disclaimer is good; the surrounding sentence is still a novelty claim, and an internal `.md` filename is cited as evidence in main text. A moderator reads repo filenames as lab-notebook leakage. | Drop the filename (the repository DOI covers it); keep "we make no record claim in either". |
| **M-8** L161–162 (ext. summary) | "the honest point of contact between the two settings" | **(c)** Self-praise adjective. | "the point of contact". |
| **M-9** L175, L2015, L2201 | "(the obstruction analysis of the 17--24~August versions of this deposit records the map)"; "the prime-side lemma of the 17--24~August versions (their Lemma~D) remains open"; "the obstruction analysis recorded in the 17--24~August versions of this deposit" | **(a)** Three times, load-bearing content is cited to **earlier versions of the paper itself**. A submitted manuscript must be self-contained; "see my superseded drafts for the argument" is a hard moderator flag. | Inline the obstruction analysis (or its statement) as an appendix, or cite the versioned Zenodo DOI once, in the bibliography. |
| **M-10** L273 (§2 Status) | "*Status.* Claimed by this draft; no analytic item is self-declared open." | **(a)** "Claimed by this draft" invites the question the moderator is already asking: why is a self-described draft being submitted? | "*Status.* Unconditional; no analytic item is left open here." |
| **M-11** L274–282 (§2 Status) | "were each derived and independently re-verified in the repository on 17 August 2026 and carry dated closure notes, the first of them closed by two independent blind re-derivations with a blind adjudication" | **(c)** Audit-log narration in the statement section. The specialist wants the mathematics and its location, not the adjudication protocol. | "The three items declared open in earlier versions are closed; see §7, B.5 and B.6." |
| **M-12** L283–286 (§2 Status) | "The closures are internal to this project, not external validation: nothing is yet externally refereed, and the analytic \S3--\S6 are not formalized in Lean." | **(d)** The best sentence in the manuscript. Precise, unflattering, verifiable. | Keep verbatim. |
| **M-13** L248–252 (§2 fn) | "The numerical records cited in this section … are `certificate-empirical-check.md`~§6, `boundary-conditions-audit.md`~§1 and `proof-audit.md`~§C4(i) in the repository." | **(c)** Three internal filenames with internal section numbers, in a main-text footnote. | One pointer to the Zenodo DOI; drop the filenames. |
| **M-14** L2036–2037 (§8) | "This section records that process in place of a conventional authorship narrative." | **(c)** The section narrating that it is narrating. | Delete. |
| **M-15** L2050–2058 (§8 fn) | "Repository records for this section: `referee-notes.md` …, `proof-audit.md` …, `scoop-assessment.md` …, `external-review/` …, `zeta_synth.py` and `stress_case_iv.py` …, and `experiment-5.4/` (the frozen brief, commit `14e8091`, 854 lines; both sealed solutions; …)" | **(c)** Seven internal paths, a git commit hash and a line count of an internal brief. This is a lab notebook pasted into a paper. | "The corresponding records are in the deposited repository (DOI above)." One sentence. |
| **M-16** L2062–2064 (§8) | "the numerical ceiling of its \S7.2 rests on form-factor enclosures certified by interval arithmetic and *not* checked by the Lean kernel." | **(d)** A precise, checkable limitation of someone else's formalization, stated without malice. | Keep. |
| **M-17** L2066–2072 (§8) | "fresh AI instances with no stake in the text were repeatedly instructed to break the proofs. This process found and repaired genuine errors — among them a false ``case (i) applies verbatim'' claim … (a real hole, with counterexample …)" | **(d)** Specific, falsifiable, and admits a real hole. Exactly what earns trust. | Keep; tighten to three lines. |
| **M-18** L2074–2079 (§8) | "Load-bearing steps written out only in repository notes are being inlined into the article: so far … ; the remainder precede any formal submission." | **(b)/(a)** The paper states, in the paper, that **load-bearing steps are still missing from it**, and promises they will be added before submission — in the version being submitted. A moderator reads this as "not ready". | Inline the remainder before submitting; then delete the sentence. If any step must stay in the repository, say exactly which, and why it is not load-bearing. |
| **M-19** L2080–2085 (§8) | "no external mathematician has yet reviewed the argument, and the validation model remains the source paper's — an AI-produced argument is a draft until it has survived expert human attack." | **(d)** with a cost. Honest and correct; also tells the moderator the author considers the submission a draft. Keep it — but do not also call the work a "draft" in §2 (M-10), or the two compound. | Keep here; fix M-10 so this is the only place the word appears. |
| **M-20** L2095–2117 (§8) | The whole "*Comparison with the source campaign's review process*" paragraph (three blind hostile referees, cold-read referee, control cases, "The process behind this article has a different shape: repeated documented rounds …") | **(c)** ~20 lines comparing two AI review methodologies, with no mathematical content. This is a methods paper about AI evaluation living inside a math.NT submission — the most likely single cause of a cross-list or reject. | Cut to two sentences, or move the whole comparison to the repository / a separate note. |
| **M-21** L2114–2116 (§8) | "and formal verification (Lean~4, 163 theorems in the project's own files) with a committed log per numerical claim, **which the source campaign did not have**." | **(a)** A competitive dig at the source campaign — and it rests on the inflated count (A1-3). Scoring points off the source you depend on reads badly. | "and a Lean 4 development covering the finite and combinatorial components, with a committed log per numerical claim." Drop the comparison. |
| **M-22** L2117–2121 (§8) | "the source campaign's own hostile AI referee assigned credence $\approx 0.4$ to ``at least two thirds unconditionally'', … so no credence in Theorem~1.1 can exceed it." | **(a)** The paper prints a ≈0.4 credence in its own main theorem and calls it a ceiling. A moderator reads: the author gives their theorem a 40% chance. "no credence … can exceed it" is also not a mathematical inference. | Keep the *dependency* fact ("this article consumes the source's prime-side background, and that background is not independently verified") and delete the number and the credence calculus. |
| **M-23** L2123–2168 (§8) | The whole "*The blind protocol*" paragraph: model names and dates ("Opus, 15~August, 1150 lines; Fable, 17~August, 847 lines"), who caught what, "$n = 1$", "correlated evidence … the measurable trace of a common blind spot" | **(c)** ~45 lines of AI-experiment methodology, including model line counts. The two caveats at the end are genuinely well-judged, but nothing here is math.NT content. | Reduce to: "(G1) was closed under a pre-registered blind protocol by two independent solvers whose derivations agreed on every exponent and constant; the brief, both solutions and the adjudication are in the deposited repository." Move the rest out. |
| **M-24** L2039–2045 (§8) | "That result now has a human-authored released form, Alpöge--Furman \cite{AF26}, which prints the same division of labor on its first page (quoted in full in ``Notes on the two primary sources'') and which carries a Lean~4 formalisation of *both* its Theorem~A and its Dirichlet Theorem~B" | **(d)** Correct, checkable, and the right way to situate the work. "externally validated" two lines earlier (L2038) is the weaker word — AF26's authors verified their own proof; it is not refereed. | Keep; change "externally validated" to "verified by its listed authors". |
| **M-25** L3628–3631 (closing notes) | "Its Dirichlet content is Theorem~B alone … **there is no family average, no character orthogonality and no polylog window in it.**" | **(a)** Factually right, but the triple negative reads as defending a claim rather than describing a source. | "Its Dirichlet content is Theorem B: Theorem A verbatim for a single fixed primitive χ, with $O_q$ errors and a threshold $T_0(\psi,\chi)$." Let the reader draw the conclusion. |
| **M-26** L3674–3680 (bibliography, `\bibitem{paper}`) | "August 10, 2026 — **v1**; version lock: `sha256 6792988e6cd0e176…`, archived copy in the repository … and still served at its original Anthropic CDN URL." | **(a)** The manuscript's *primary* source (\cite{paper}, the preprint it was "written against") is a non-archival CDN PDF identified by a truncated hash. For a moderator this is the sharpest formal objection available: a submission whose foundational reference is uncitable. | Make \cite{AF26} the primary reference throughout; deposit the v1 PDF at a citable DOI, or cite it only for the four items that do not survive, with the archived copy's DOI. |
| **M-27** L3654–3660 (closing notes) | The full v1→AF26 renumbering table, and "no statement this article imports changed mathematically." | **(d)** for the table — that is real scholarship and rare. The final clause is an unverifiable assertion about a source the reader cannot obtain. | Keep the table; change the clause to "we record the correspondence; readers should check it against the released version". |
| **M-28** L2369 (A.5 heading) | "*A.5 (machine verification).*" plus the inflated count | **(b)** States as verified what §0.2 of this report shows is not: nine of the counted declarations are in a file that does not build. This is the one place where the manuscript asserts more machine checking than exists. | See A1-1. This must be fixed before submission — it is the only *checkable* false statement in the manuscript, and a moderator with `lake` can find it in three minutes. |
| **M-29** L44–57 (title-page thanks) | "Nothing in this document has been refereed. Formal verification was used extensively for finite, algebraic and combinatorial components …; the analytic argument as a whole has not been formally verified." | **(d)** The disclosure block is well-judged and belongs on the title page. Only the "163 theorems" figure inside it is wrong. | Keep the block; fix the number. |

### Moderator red-flag tally

Category (a), over-claim / hype / priority: **M-1, M-2, M-3, M-7, M-9, M-10, M-18, M-21, M-22, M-25, M-26** = **11**.
Category (b), under-declaration (verified-elsewhere-denied): **M-18, M-28** = **2**.
Category (c), chatty / self-referential / process-narrating: **M-1, M-4, M-7, M-8, M-11, M-13, M-14, M-15, M-20, M-23** = **10**.
Category (d), keep as written: **M-5, M-6, M-12, M-16, M-17, M-19, M-24, M-27, M-29** = **9**.

**Total distinct red-flag sentences: 20** (M-18 is both (a) and (b);
M-1 and M-7 are both (a) and (c)).

---

## Summary

1. Exactly one declaration depends on `sorryAx` — `family_averaged_two_thirds`, the intended specification. Every other named declaration, vendored ones included, is clean on propext/Classical.choice/Quot.sound.
2. `ZetaGap/ParityDecoupling.lean` (9 of the counted 163) is imported by nothing, has no `.olean`, and fails to compile with six errors; `lake build` is green only because the file is outside the target.
3. The article's "163 declarations, 162 closed" is therefore false: 154 built, 153 closed. The figure appears three times (L55, L2114, L2369) plus in the Lean README.
4. A.5's Lemma F(i)–(iv) claim over-reaches twice — F(ii) is the broken file, F(iv) carries `hstirling` as a hypothesis — and contradicts the B.1 footnote's F(i)–(iii).
5. A.5 names `lemma44_total`, the crude collection its own docstring says the article does not use; the H₂ footnote names three declarations, two of which do not prove the endpoints it is attached to.
6. Upstream provenance (tag v1.0, commit 3635e748, toolchain v4.33.0-rc2, Mathlib 51e6992e) checks out exactly; only the blanket "no sorry upstream" needs scoping to Theorems A and B.
7. Moderator read: 20 red-flag sentences — 11 over-claims, 10 process-narrations, 2 under-declarations — concentrated in §8 (four whole paragraphs of AI-methodology narration) and in the citation of a non-archival CDN PDF as primary source.
8. Nine sentences do the honest work well and should survive any edit unchanged; the Hua–Yang subsumption note and the §2 "not external validation" status line are the manuscript's strongest credibility assets.
