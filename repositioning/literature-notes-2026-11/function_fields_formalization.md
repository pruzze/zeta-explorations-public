# Function-field analogues of family zero statistics, and formal verification / AI-assisted analytic number theory (2023-2026)

Scope note. Research done 2026-11-20 with web search plus abstract-page fetches. "Verified" below means: the arXiv/DOI/URL resolved during this session, and title, authors and date were seen on the abstract page or a search snippet that quoted it. Theorem statements were read from abstracts or search snippets only, not from the full papers. Per the repo rule ("verify against the source"), anything cited in the article must first be checked against the full paper. Items recalled from memory and not resolved this session are marked UNVERIFIED.

---

## A1. Recent function-field results on zeros in families (Katz-Sarnak at large q, pair correlation, low-lying zeros, fixed q with growing degree)

### Takeaway
In 2023-2026 the function-field family literature has moved toward **moments and non-vanishing at the central point**: homological stability (BDPW + MPPR-W) and a 2026 "100% non-vanishing" theorem for fixed q. It has not moved toward pair correlation or simple zeros of Dirichlet families. The large-q equidistribution of Dirichlet-character L-functions (Katz, then Sawin) is the standing tool and comes from before 2023. I found **no 2023-2026 paper on pair correlation for Dirichlet families over F_q[t] at fixed q with growing degree**.

### Cited Findings
- **Bergström, Diaconu, Petersen, Westerland, "Hyperelliptic curves, the scanning map, and moments of families of quadratic L-functions"**, arXiv:2302.07664 (Feb 2023, revised Feb 2024). The paper computes the stable cohomology of the relevant moduli spaces with the Galois action, and relates this to the function-field case of the CFKRS moment conjectures. — [arXiv:2302.07664](https://arxiv.org/abs/2302.07664)
- **Miller, Patzt, Petersen, Randal-Williams, "Uniform twisted homological stability"**, arXiv:2402.00354 (2024). Combined with BDPW, this proves the CFKRS predictions for **all moments** of the quadratic family over F_q(t) **for sufficiently large odd q** (the q-threshold is uniform, and the degree tends to infinity). — [arXiv:2402.00354](https://arxiv.org/abs/2402.00354v3); [summary via search of the Fresán Bourbaki exposé](https://bourbaki.fr/TEXTES/Exp1237-Fresán.pdf)
- **Fresán, Séminaire Bourbaki Exp. 1237 (March 2025)**: an expository account of BDPW + MPPR-W. — [Bourbaki Exp1237](https://bourbaki.fr/TEXTES/Exp1237-Fresán.pdf)
- **Koymans, Pagano, Shusterman, "Chowla's non-vanishing conjecture over F_q(T)"**, arXiv:2609.11855 (10 Sep 2026). For prime powers q ≡ 1 mod 8, L(1/2, χ) ≠ 0 for 100% of imaginary quadratic Dirichlet characters of F_q(T). The q is fixed. The abstract does not discuss multiplicity. — [arXiv:2609.11855](https://arxiv.org/abs/2609.11855)
- **Sawin, "The equidistribution of L-functions of twists by Witt vector Dirichlet characters over function fields"**, arXiv:1805.04330 (pre-window, 2018). It extends Katz's equidistribution theorem for Dirichlet characters of F_q(t) (conductor a fixed power of a degree-one prime, or ∞, in the q→∞ limit) to twists of arbitrary Galois representations. — [arXiv:1805.04330](https://arxiv.org/abs/1805.04330)
- A 2026 Math. Z. paper ("On a conjecture of Erdős over function fields") uses Katz's equidistribution for Mellin transforms in the large-q regime and cites Sawin's Lemma 9.14. This shows the Katz framework is still the working tool for large-q Dirichlet-type statements. — [Math. Z., doi:10.1007/s00209-026-04077-6](https://link.springer.com/article/10.1007/s00209-026-04077-6)
- **Hua Lin, "One-level density of zeros of Dirichlet L-functions over function fields"**, arXiv:2211.00076 (late 2022, just outside the window). It computes the one-level density for cubic/quartic (Kummer) and cubic/quartic/sextic (non-Kummer) Dirichlet families with **fixed ground field F_q and genus → ∞**. This is the closest fixed-q, growing-degree low-lying-zeros reference I found. — [arXiv:2211.00076](https://arxiv.org/abs/2211.00076)
- arXiv:1404.2435, "Zeros of Dirichlet L-functions over function fields" (2014). It computes 1- and 2-level statistics for the function-field analogue of the Hughes-Rudnick family of primitive Dirichlet L-functions, with zeros given by the eigenangles of a unitarized Frobenius Θ_χ. Pre-window, but it is the closest function-field analogue of our family-averaged q-aspect setting. Authors: UNVERIFIED this session (recalled as Andrade-Miller-Pratt-Trinh). — [arXiv:1404.2435](https://arxiv.org/abs/1404.2435)

### Inferences
- The large-q Katz/Sawin equidistribution (monodromy group computed, then Deligne equidistribution) gives the full Katz-Sarnak picture for Dirichlet families, including all n-level correlations, in the **q→∞, degree-fixed** limit. The open regime corresponding to our theorem is **q fixed, deg P → ∞**. There, pair-correlation results with restricted Fourier support (Montgomery-type) are the natural analogue, and I found nothing recent on them.
- Recent fixed-q results in function fields (Koymans-Pagano-Shusterman) concern central values of quadratic families, which are symplectic. Our family (all characters mod a prime) is unitary, and the central point plays no special role in it.

### Gaps
- No 2023-2026 paper found on **pair correlation of zeros of Dirichlet L-functions mod a prime polynomial P over F_q[t], q fixed, deg P → ∞**. Searches were tried. Absence is likely but not certain, and a targeted arXiv listing search (Rudnick, Sawin, Andrade, Florea, Bui, Keating, Roditty-Gershon) would settle it.
- "Cited by" lists for Katz-Sarnak and Rudnick's function-field papers were not traversed (tool-call budget).

---

## A2. Function-field results on simplicity / multiplicity of zeros (Frobenius eigenvalue multiplicities) in Dirichlet-type families

### Takeaway
Simplicity of zeros over F_q[t] is the question of whether Frobenius has distinct eigenvalues. The best available framework is **generic linear independence of Frobenius eigenvalues** (Kowalski's large-sieve-for-Frobenius strategy, carried out by Perret-Gentil for character families, 2020). It gives "100%" results with integral-monodromy input. **Multiplicity does occur at fixed q in special subfamilies**: the central-point vanishing papers of Li and Donepudi-Li show infinitely many characters with L(1/2,χ)=0, and these vanishings are forced by geometry. I found no 2023-2026 paper that proves a positive *proportion of simple zeros* for a Dirichlet family at fixed q.

### Cited Findings
- **Perret-Gentil, "Roots of L-functions of characters over function fields, generic linear independence and biases"**, Algebra & Number Theory 14 (2020) 1291-1329, doi:10.2140/ant.2020.14.1291, arXiv:1903.05491. The results rest on "generic linear independence of Frobenius eigenvalues of ℓ-adic representations", derived from integral monodromy via Kowalski's strategy. Linear independence over Q of the eigenangles implies distinct eigenvalues, hence simple zeros, for "generic" members of the family. — [arXiv:1903.05491](https://arxiv.org/abs/1903.05491)
- **W. Li, "Vanishing of hyperelliptic L-functions at the central point"**, J. Number Theory 2018, arXiv:1801.02873. It gives a lower bound for the number of quadratic Dirichlet L-functions over F_q(t) vanishing at s=1/2, via maps from the hyperelliptic curve to a fixed abelian variety. This is the function-field counterexample to the naive Chowla expectation. — [arXiv:1801.02873](https://arxiv.org/abs/1801.02873v3)
- **Ellenberg, Li, Shusterman, "Nonvanishing of hyperelliptic zeta functions over finite fields"**, arXiv:1901.08202. For fixed t and odd characteristic, the proportion of genus-g hyperelliptic zeta functions vanishing at s is bounded above, and the bound tends to 0 as q grows. This complements Li's lower bound without matching it. — [arXiv:1901.08202](https://arxiv.org/pdf/1901.08202.pdf)
- **Donepudi, Li, "Vanishing of Dirichlet L-functions at the central point over function fields"**, arXiv:2012.15319. It extends the geometric vanishing mechanism to cyclic (higher-order) characters. — [arXiv:2012.15319](https://arxiv.org/pdf/2012.15319)
- Number-field comparison points from the same search: under GRH about 91% simple zeros on average for primitive Dirichlet L-functions (Chandee-Lee-Liu-Radziwiłł, arXiv:1211.6725), and Wu's >60% distinct/simple zeros (arXiv:1206.1679). — [arXiv:1211.6725](https://arxiv.org/abs/1211.6725); [arXiv:1206.1679](https://arxiv.org/abs/1206.1679)

### Inferences
- **Candidate formulation of the "function-field obstruction".** For χ mod a prime P of degree n over F_q, L(u,χ) is a polynomial of degree n−1 in u = q^{-s}. Its zeros are periodic in t = Im s with period 2π/log q, so **each L-function has only n−1 zeros in total, and they all lie in one window of height 2π/log q**. There is no separate "height" parameter. The analogue of "heights (log q)^{2+ε}" either collapses into the whole spectrum or loses meaning. Separately, Li and Donepudi-Li show that **zeros forced by geometry (multiple or central) occur for infinitely many characters at fixed q**. This is a structural route to multiplicity that has no proven number-field counterpart. These are my inferences from standard Weil-conjecture facts plus the cited papers, not from a paper that states the obstruction. They should be checked against the earlier internal outline's wording before reuse.
- In the q→∞ limit, Katz's equidistribution in U(n−1) (or a similar group) implies that 100% of zeros are simple, because a Haar-random unitary matrix has distinct eigenvalues almost surely. In function fields the hard, open, number-field-like regime is fixed q.

### Gaps
- No 2023-2026 paper found that proves a **positive proportion of simple zeros** (as opposed to non-vanishing at 1/2, or generic linear independence) for Dirichlet characters mod P at fixed q. Absence is not confirmed.
- The precise exceptional sets in Perret-Gentil's "generic" statements were not read (the full PDF was not fetched).
- Katz, "On a question of Keating and Rudnick about primitive Dirichlet characters with squarefree conductor" (IMRN 2013) and "Witt vectors and a question of Keating and Rudnick" (IMRN 2013) are both UNVERIFIED this session. They are recalled as the source of large-q equidistribution for these families.

---

## A3. Recent papers comparing number-field and function-field behaviour at "low height"

### Takeaway
I found **no 2023-2026 paper that explicitly compares number-field and function-field behaviour of family zero statistics at low height**. The closest comparisons are (i) the Chowla non-vanishing line (Li 2018, which shows the function field can behave *differently*; Koymans-Pagano-Shusterman 2026, which shows 100% non-vanishing at fixed q) and (ii) moments, where the function-field theorems (BDPW + MPPR-W) now prove what is only conjectural over Q.

### Cited Findings
- Function-field central vanishing occurs for infinitely many quadratic χ (Li), while over Q Chowla's conjecture predicts L(1/2,χ) ≠ 0 for all χ. — [arXiv:1801.02873](https://arxiv.org/abs/1801.02873v3); [Donepudi-Li arXiv:2012.15319](https://arxiv.org/pdf/2012.15319)
- 100% non-vanishing at fixed q ≡ 1 mod 8 (Koymans-Pagano-Shusterman, 2026). — [arXiv:2609.11855](https://arxiv.org/abs/2609.11855)
- The Koymans-Pagano-Shusterman paper itself describes large-finite-field results as coming from "a monodromy computation combined with Deligne's equidistribution theorem", and contrasts this with the fixed-q regime. — [search snippet of arXiv:2609.11855](https://arxiv.org/pdf/2609.11855)

### Inferences
- A short note in our article could state the function-field analogue of our theorem precisely: a family-averaged proportion of simple zeros for χ mod P, q fixed, deg P → ∞. It could also explain why the "height" parameter collapses (see A2). That would turn the internal "function-field obstruction" remark into a citable observation. It would rest on standard facts plus Li / Donepudi-Li for the geometric-multiplicity side. A hostile check is needed first.

### Gaps
- No primary source found that discusses "low height" in function fields in the sense of our theorem. Treat the obstruction as **our own observation**, to be justified rather than cited.

---

## B1. Analytic number theory in Lean 4 / Mathlib as of 2026

### Takeaway
By late 2026, Lean has: zeta and Dirichlet L-functions with analytic continuation, the functional equation, non-vanishing on Re s ≥ 1 and Dirichlet's theorem, all in **Mathlib** (Loeffler-Stoll, AFM 2025). It has the **Strong PNT with classical error term** (Math Inc's "Gauss", Sep 2025, AI-generated, building on PNT+). It has the **Bounded-gaps-246 theorem** (Axiom Math, Aug 2026, reported as conditional on Bombieri-Vinogradov). It has the **Carleson theorem** (paper Sep 2026). PNT+ has ~75 contributors and spun off an explicit-ANT network (IEANTN). I found **no Lean formalization of the explicit formula for zeros, of zero-density estimates, of the large sieve, or of Montgomery pair correlation**.

### Cited Findings
- **Loeffler & Stoll, "Formalizing zeta and L-functions in Lean"**, arXiv:2503.00959, Annals of Formalized Mathematics (2025). Mathlib now has `riemannZeta`, the functional equation `riemannZeta_one_sub`, `riemannZeta_ne_zero_of_one_le_re` (non-vanishing on Re s ≥ 1), `riemannZeta_eulerProduct`, the Dirichlet-character analogues including non-vanishing on Re s ≥ 1, Dirichlet's theorem `Nat.setOf_prime_and_eq_mod_infinite`, a formal `RiemannHypothesis` statement, and a refactored `LSeries` that allows `LSeries χ` and `LSeries Λ`. — [arXiv:2503.00959](https://arxiv.org/abs/2503.00959); [AFM episciences 15954](https://afm.episciences.org/15954)
- Zulip history: Stoll began PRing L-series material to Mathlib in Feb 2024, and Tao proved L(1,χ) ≠ 0 for complex χ while waiting on Loeffler's analytic continuation for the quadratic case. — [Lean Zulip archive, PNT+ "L-series"](https://leanprover-community.github.io/archive/stream/423402-PrimeNumberTheorem+/topic/L-series.html)
- **PrimeNumberTheoremAnd (PNT+)**: the goal is PNT with classical error term plus PNT in APs, with Chebotarev as a stretch goal. It had 75 contributors as of Sep 2026 (per the Carleson paper). A Feb 2026 "Primes in short intervals" miniproject exists. The **Integrated Explicit Analytic Number Theory network (IEANTN)** moved its Lean code to `teorth/IEANTN` (repository notice dated 2026-08). — [Reservoir: PNT+](https://reservoir.lean-lang.org/@AlexKontorovich/PrimeNumberTheoremAnd); [Zulip: Primes in short intervals](https://leanprover-community.github.io/archive/stream/423402-PrimeNumberTheorem+/topic/New.20miniproject.3A.20Primes.20in.20short.20intervals.html); [IEANTN feed item](https://tagteam.harvard.edu/hub_feeds/3899/feed_items/17187693); [PNT+ blueprint](https://alexkontorovich.github.io/PrimeNumberTheoremAnd/blueprint.pdf)
- **Strong PNT (Math Inc, "Gauss")**: an AI-generated Lean formalization of the strong PNT plus the complex-analysis infrastructure, ~25k lines and ~1.1k theorems/definitions, announced 11 Sep 2025. It completed the Tao-Kontorovich Jan-2024 challenge in about 3 weeks and reuses Medium-PNT material from PNT+. Contributors reported that the agent sometimes skipped or used misformalized lemmas near the end. — [math-inc.github.io/strongpnt](https://math-inc.github.io/strongpnt); [Lean Zulip: Math Inc and Gauss](https://leanprover-community.github.io/archive/stream/219941-Machine-Learning-for-Theorem-Proving/topic/Math.2C.20Inc.2C.20and.20Gauss.20discussion.html); [Fields talk](https://www1.fields.utoronto.ca/talks/Gauss-agentic-formalization-Prime-Number-Theorem)
- IEEE Spectrum reports that a later Gauss version reproduced the PNT result in 2-3 days, then autoformalized Viazovska's 24-dimensional sphere packing. — [IEEE Spectrum](https://spectrum.ieee.org/amp/ai-proof-verification-2675516673)
- **Axiom Math, BGP246 / PrimeGapsLib (Aug 17, 2026)**: AxiomProver produced a machine-checked Lean 4 proof of the bounded-gaps bound 246 on top of Mathlib and PNT+, with 41 named contributors. One report says the proof is **conditional on Bombieri-Vinogradov**; other coverage does not say so. — [IEEE Spectrum](https://spectrum.ieee.org/axiom-math-246-theorem-formalization); [Unite.ai](https://unite.ai/axiom-maths-ai-verifies-the-246-prime-gaps-theorem-in-lean/); [OfficeChai](https://officechai.com/ai/ai-startup-axiom-math-formalizes-the-closest-proof-yet-to-the-twin-prime-conjecture/)
- **Carleson's theorem**: Becker, de Frutos-Fernández, Diedering, van Doorn, Gouëzel, et al., "Formalizing Carleson's Theorem in Lean", arXiv:2609.31334 (25 Sep 2026). It is harmonic analysis, not ANT, but it is the largest classical-analysis formalization and is relevant as an infrastructure source (singular integrals, Fourier). — [arXiv:2609.31334](https://arxiv.org/abs/2609.31334). The earlier blueprint paper arXiv:2405.06423 is UNVERIFIED this session.
- **Selberg sieve in Lean**: a "Selberg Sieve" Lean project (Lean 4.7.0-rc2, based on lecture notes) is listed in the "Lean Pool" archive paper, arXiv:2609.25199. — [arXiv:2609.25199](https://arxiv.org/html/2609.25199v1)

### Inferences
- The Mathlib/PNT+/StrongPNT stack now reaches **classical zero-free region + Perron + contour shifting**. That is the input needed for a Montgomery-style pair-correlation argument, at least for ζ. For Dirichlet L-functions the zero-free region and the explicit formula in the q-aspect (uniform in q) seem much less developed. I found no evidence of a q-uniform zero-free region in Lean.
- The Axiom 246 result, if it really is conditional on Bombieri-Vinogradov, implies the **large sieve / BV is not yet formalized** in that stack. This is the single most visible gap for q-aspect analytic number theory.

### Gaps
- Not verified: whether Mathlib (as opposed to PNT+ or StrongPNT) contains a zero-free region, Perron's formula, or the explicit formula as of Nov 2026. Checking would need a Mathlib docs search (not done, budget).
- Not verified: whether `math-inc/strongpnt` was upstreamed into PNT+ or Mathlib.
- No source found for Lean formalizations of the large sieve, Montgomery-Vaughan, zero-density estimates, or Montgomery's pair correlation F(α).

---

## B2. Other proof assistants (Isabelle, Coq/Rocq) on zeta and L-functions

### Takeaway
**Isabelle/AFP** is the most mature non-Lean ANT library. It has Eberl's zeta/L-function theory and, since May 2024, **PNT with an explicit error term and an explicit zero-free region** (Song & Yao). I found **nothing comparable in Coq/Rocq**.

### Cited Findings
- **Song & Yao, "Prime Number Theorem with Remainder Term"**, AFP entry (8 May 2024). It proves π(x) = Li(x) + O(x·exp(−√(log x)/3653)), a zero-free region β ≥ 1 − 1/(952320·log(|γ|+2)), and a revised Perron formula, via Titchmarsh Thm 3.10 and Ingham's method. It is described as the first formalized PNT with explicit error term. — [AFP: PNT_with_Remainder](https://isa-afp.org/entries/PNT_with_Remainder.html); [outline PDF](https://www.isa-afp.org/browser_info/current/AFP/PNT_with_Remainder/outline.pdf)
- Loeffler-Stoll note that Eberl and collaborators formalized a substantial part of zeta/L-function theory in Isabelle. — [AFM 15954 PDF](https://afm.episciences.org/15954/pdf)
- Earlier Isabelle PNTs: Avigad et al. (Selberg-Erdős elementary proof) and Eberl-Paulson (Newman's proof). — [arXiv cs/0509025](https://arxiv.org/pdf/cs/0509025v2)
- Coq/Rocq: a search for zeta / zero-free-region formalizations returned nothing.

### Inferences
- The Song-Yao zero-free region is the closest existing formal artefact to the "classical zero-free region" step needed by any formal version of our argument. It is in Isabelle, so porting the ideas rather than the code is the realistic path.

### Gaps
- Coq/Rocq coverage is UNVERIFIED in either direction. Absence of search hits is weak evidence.

---

## B3. Notable AI-assisted results and formalizations in analytic number theory, 2024-2026

### Takeaway
The headline AI-plus-Lean events in ANT are **autoformalizations of known theorems** (Strong PNT by Gauss, Sep 2025; BGP246 by AxiomProver, Aug 2026; sphere packing by Gauss). **New** AI-found, Lean-verified results are so far mostly Erdős problems of elementary or combinatorial number theory (e.g. #728 via GPT-5.2 Pro + Aristotle, Jan 2026). I found **no new analytic-number-theory theorem (zeros of L-functions, pair correlation, zero density) that was AI-generated and formally verified**.

### Cited Findings
- **Erdős #728**: GPT-5.2 Pro informal argument (Kevin Barreto) + Harmonic's Aristotle Lean proof (6 Jan 2026). Write-up: "Resolution of Erdős Problem #728: a writeup of Aristotle's Lean proof", arXiv:2601.07421. — [arXiv:2601.07421](https://arxiv.org/pdf/2601.07421)
- **Erdős #650** (2026): strategy from ChatGPT, made rigorous and Lean-verified by Aristotle, with human-written exposition. One of arXiv:2603.28636 / 2601.22401 (the search did not give an exact id-to-title mapping, so the exact arXiv id is UNVERIFIED). — [arXiv:2603.28636](https://arxiv.org/pdf/2603.28636); [arXiv:2601.22401](https://arxiv.org/abs/2601.22401)
- **DeepMind AlphaProof Nexus** (May 2026), arXiv:2605.22763: an agent built on AlphaProof that checks each proof sketch in Lean, with public outputs. The paper warns that many "correct" Erdős answers were "technically valid but mathematically vacuous". — [arXiv:2605.22763](https://arxiv.org/abs/2605.22763)
- **LeanMarathon** (2026), long-horizon Lean autoformalization toward "AI co-mathematicians", arXiv:2606.05400. — [arXiv:2606.05400](https://arxiv.org/pdf/2606.05400)
- **Lean Pool**: an AI-maintained archive of formalized mathematics, arXiv:2609.25199. — [arXiv:2609.25199](https://arxiv.org/html/2609.25199v1)
- Strong PNT (Gauss) and BGP246 (AxiomProver): see B1. The Gauss caveat ("skipped or used misformalized lemmas") is a documented failure mode. — [Lean Zulip: Gauss discussion](https://leanprover-community.github.io/archive/stream/219941-Machine-Learning-for-Theorem-Proving/topic/Math.2C.20Inc.2C.20and.20Gauss.20discussion.html)

### Inferences
- In this field, formal verification checks the proof, not the fidelity of the statement (DeepMind's "vacuous" caveat, Gauss's misformalized lemmas). For our project, any Lean statement of the main theorem needs human review of the spec. FamilyTheorem.lean as an intentional spec matches this.

### Gaps
- Claims in news coverage (Unite.ai, OfficeChai, IEEE Spectrum) about BGP246 were not checked against the Axiom blueprint itself. In particular, the BV-conditionality needs primary confirmation.

---

## B4. Open targets a small team (Lean experience + AI assistance) could realistically formalize, and concrete openings for this project

### Takeaway
The gap between the existing Lean stack (Mathlib L-functions + PNT+ + StrongPNT) and q-aspect family results is specific and nameable: **q-uniform explicit formula, the large sieve / orthogonality of characters in mean-square form, and a Montgomery-type pair-correlation lemma**. Each is a bounded, publishable formalization target, and each is a component of our proof. A function-field version of our statement is a second, mostly expository, opening.

### Cited Findings
- Existing base layers to build on: Mathlib `LSeries`, Dirichlet L-functions, non-vanishing on Re s ≥ 1 — [arXiv:2503.00959](https://arxiv.org/abs/2503.00959). Strong PNT complex-analysis infrastructure — [math-inc.github.io/strongpnt](https://math-inc.github.io/strongpnt). PNT+ / IEANTN — [Reservoir](https://reservoir.lean-lang.org/@AlexKontorovich/PrimeNumberTheoremAnd), [IEANTN notice](https://tagteam.harvard.edu/hub_feeds/3899/feed_items/17187693).
- Explicit zero-free region + Perron already formal in Isabelle (a porting template) — [AFP PNT_with_Remainder](https://isa-afp.org/entries/PNT_with_Remainder.html).
- BGP246 reportedly conditional on Bombieri-Vinogradov, which marks the large sieve / BV as an unfilled layer — [Unite.ai](https://unite.ai/axiom-maths-ai-verifies-the-246-prime-gaps-theorem-in-lean/) (secondary source; confirm).

### Inferences (concrete openings, ranked by feasibility)
1. **Character orthogonality in mean-square form / the multiplicative large sieve for a prime modulus** (Σ_χ mod q |Σ a_n χ(n)|² ≤ (N+q)Σ|a_n|²). Discrete and finite, with no complex analysis. It fits AI-assisted Lean well, feeds BV (an apparent gap in the 246 stack), and is a lemma in our pair-correlation argument. Contributable to Mathlib or PNT+.
2. **A q-aspect explicit formula** for Dirichlet L-functions (sum over zeros vs. sum over primes with a test function). Built from the StrongPNT contour infrastructure and Mathlib's functional equation for Dirichlet L. This is the step from "identities formalized" toward our main theorem.
3. **Montgomery's pair-correlation lemma in a family-averaged q-version, restricted to a conditional form**: assume GRH and the explicit formula as hypothesis-carrying lemmas (in line with the repo's no-`sorry` / named-hypothesis rule), and formally derive the simple-zero proportion from a given F(α) lower bound. This is the final combinatorial/Fejér-kernel step of our argument. It is short, self-contained, and would make the *deduction* in our main theorem machine-checked even before the analytic inputs are.
4. **Port Song-Yao's explicit zero-free region to Lean** (if PNT+/StrongPNT has not already covered it in explicit form). It is useful for IEANTN, which hosts explicit-constant work. Coordinate on the PNT+ Zulip stream first.
5. **Function-field statement and note (math, not Lean)**: write down the function-field analogue (χ mod P, q fixed, deg P → ∞) of the family-averaged simple-zero proportion. Explain the collapse of the height parameter (period 2π/log q, n−1 zeros), and record geometric multiplicity (Li; Donepudi-Li) as the structural difference. This gives the internal "function-field obstruction" a precise, sourced form. Per repo rules it must pass a hostile Fable verification before any article use.
6. **Formalizing the function-field side** (Weil RH for curves is not in Mathlib as far as found) is **not** realistic for a small team. Recommend against it.

### Gaps
- Whether PNT+/IEANTN already has open issues or blueprint nodes for the large sieve, the explicit formula or pair correlation was not checked. Read the PNT+ blueprint and the `teorth/IEANTN` repo before claiming any target, to avoid duplication.
- The status of Weil's RH for curves in Mathlib/Lean is UNVERIFIED.
