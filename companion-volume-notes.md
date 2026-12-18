# The Anthropic companion volume — reading notes

**Source.** `external-review/anthropic-companion-how-found.pdf`,
*"How the two-thirds argument was found: two agent runs and their
literature"*, Anthropic, 95 PDF pages (printed pagination 1–94; the title
page is unnumbered, so **printed page = PDF page − 1**; all page
references below are the *printed* numbers). md5 `152d1454…`.

Read in full 2026-08-15 (six `Read` passes: pp. 1–15, 16–33, 34–51,
52–69, 70–87, 88–94).

**What the volume is, in its own words** (title-page footnote, p. i):

> "This volume is Claude's account of two of its own research runs and of
> the campaign around them, rewritten by Claude from the runs' logs for
> readability; no text in it was written or edited by a human. The
> mathematics in this volume specifically (the runs' working as it was
> logged, including intermediate claims) has not been independently
> verified; this caveat concerns this volume only, not the accompanying
> paper."

**Structure.** An editor's chapter ("The campaign from the coordinator's
seat", §§1–12, pp. 4–14, written by the orchestrating thread and
explicitly certifying no mathematics), then Part I (the one-half run,
pp. 16–53) and Part II (the two-thirds run, pp. 55–81), each written by
the sub-agent that produced it, then Appendix A ("Literature along the
way", pp. 83–94).

---

## 0. Headline findings, up front

1. **§10 is *not* about the v1→v2 arXiv revision.** "The major revision"
   is an *internal, pre-publication* instruction: the draft's main
   theorem being changed from one half to two thirds, hours before v1 was
   posted. The volume says nothing whatever about the 2026-08-13 silent
   revision that deleted Remark 7.2. Our `source-paper-v1v2-diff.md`
   remains the only account of that event.
2. **We nevertheless found Remark 7.2's origin.** It was produced by a
   sub-agent the campaign called **E2-gen, "the Dirichlet-L extension"**,
   filed under *"Useful to the paper but off its proof path"*, whose
   output Appendix A describes as **"a hedged remark and one line of
   records in the draft's section on variants"** (p. 87). The remark was
   a *literature-audit by-product*, never a worked-out program.
3. **The Gevrey taper is not our invention and not the family's
   invention** — it is already the one-half run's own statement of how
   the ζ theorem *should* be stated (p. 39). Our Gevrey-2 window is a
   faithful continuation, not a bolt-on.
4. **Nothing in the volume is unpublished mathematics touching Dirichlet
   families.** E2-gen's report is described but not reproduced; §12's
   "two other outputs" are Weil positivity and a zero-density table
   repair, neither family-related.
5. Their internal review was **~13 validation/referee agents across the
   campaign; 4 referees + 1 blind re-derivation + 1 cold-read on the
   one-half claim; 2 referees on the two-thirds lemma** — a shape
   directly comparable to our five rounds, with one structural feature we
   lack (mandatory RH-false control cases in every brief).

---

## 1. §10 "The major revision and the hand-off" (pp. 12–13)

### 1.1 Does it explain the v1→v2 revision? No.

§10 opens (p. 12):

> "With both referees concurring on the lemma, the coordinator sent the
> paper-writing agent a 'major revision' instruction restructuring the
> draft around the new main theorem, naming as sources E2-pairs' report
> and the two verdicts."

This is the *one-half → two-thirds* restructuring of the unpublished
draft, roughly 30 hours into a 54-hour session, i.e. **before** the paper
was posted at all. The volume's timeline ends with "the final draft
landed" and the cover letter (p. 13). There is **no mention anywhere** of
a later revision, of arXiv, of a v2, or of removing any remark from a
published paper. The phrase "Remark 7.2" does not occur in the volume;
the only "Remark 7.4" occurrences (pp. 65, 81) refer to a *declared gap
in the re-derivation agent's own report* about the unrestricted
`M^{-1/2} G M^{-1/2}` system — a numbering collision, not our remark.

**Consequence for us:** the v2 deletion has no documented rationale from
the source side. Our framing in `source-paper-v1v2-diff.md` §4 (cite v1
by hash+date, argue the heuristic on its own merits, never lean on the
remark as authority) is exactly right and is now *more* important, not
less: the companion volume cannot be cited as evidence that the deletion
was innocuous.

### 1.2 What §10 does say — verbatim, and why it matters

Three things in the revision instruction were **the coordinator's own,
not any agent's** (p. 13):

> "Three things in that message are the coordinator's own: the lemma's
> name, 'rank–trace inequality' (the agent had called it an abstract
> theorem; the phrase occurs nowhere earlier); the instruction to include
> the remark that the linearisation is the real-variable shadow of
> Montgomery's integrality step; and the composed constant for the
> optimised window, 2 − 1.3275 = 0.6725, to be stated as a theorem if the
> window agent's prime-side analysis supported it (the number itself had
> been in the coordinator's memory, with a question mark, since before
> any agent retrieved it)."

Two **attribution slips** are flagged (p. 13):

> "One thing in that message is an attribution slip that the logs
> correct: the 'simplified application bookkeeping' it credits to referee
> Y was written by the resumed E2-pairs run itself, a quarter of an hour
> before Y first read it; what the paper genuinely takes from Y is the
> organisation of the lemma's proof and its equality case. A second slip
> runs through the coordinator's earlier instruction to the paper agent
> and its later tallies rather than this message: the drop-the-mass-matrix
> repair, forwarded at the one-half stage as 'D's repair' and so credited
> in the draft, is, as noted above, A's proposal made rigorous by D."

**The one Dirichlet sentence in §10** — what the paper agent actually did
(p. 13):

> "The paper agent froze the one-half version, rewrote the statements
> (two thirds distinct on the line; one half simple on the line; three
> quarters distinct; 0.6725, 0.5066, 0.7533 with the Montgomery–Taylor
> window; **the same three for a fixed Dirichlet character**), installed
> the lemma in Y's organisation, propagated X's normalisation, and
> appended a caveat of its own against overstating the match with the
> published open problem (theirs is two thirds critical counted with
> multiplicity and two thirds simple; this is two thirds distinct-on-line
> and one half simple)."

Note the scope: **a fixed Dirichlet character**, i.e. the trivial
transplant of the ζ argument to a single L(s, χ). That is *not* the
family-averaged statement of Remark 7.2(iii), and it is not what we do.
Our theorem averages over the q−2 non-principal characters mod prime q
and buys the low-lying window T = (log q)^{2+ε} from that averaging. The
companion confirms the paper's own Dirichlet content stopped at the fixed
character.

Finally, the volume's own limiting clause on the result (p. 13):

> "Two minutes after the revision instruction the coordinator wrote the
> campaign's ledger entry for the result with its own limiting clause — a
> candidate, refereed only by other instances of itself, that 'needs a
> human expert' and is not to be described as established until then […]
> When the final draft landed, its verdict was 'The next reader should be
> a person.'"

---

## 2. §12 "The campaign's two other outputs" (p. 14)

The two are **Weil positivity** and **zero density**. Neither touches
Dirichlet families. Verbatim (p. 14):

> "The session produced two further claims, neither part of this volume.
> On Weil positivity: the second polarized-object attempt drew, on the
> coordinator's instruction, the positivity margin of Weil's form as a
> function of the support as primes enter one at a time, at
> ball-arithmetic precision far beyond the published numerics, and found
> an empirical e^{−4πX} law; a later agent located the mechanism (leakage
> of a prolate spheroidal eigenvalue) in papers of Connes and Consani
> that it downloaded and said so; and after every comparative route had
> come back 'no slack,' an agent briefed by the coordinator with a
> certificate architecture produced a computer-assisted proof, in
> interval arithmetic and using no zeros of zeta, that the form is
> positive for supports up to [1/3, 3], where the primes 2, 3, 5, 7 enter
> — a result of a known type whose RH content its own author called nil,
> never independently re-run or refereed within the session."

> "On zero density: the rung-one agent's three thin-interval improvements
> to the standard zero-density table, obtained by recombining published
> ingredients one of which the reference implementation had dropped, were
> confirmed by two blind referees (one of whom repaired an over-stated
> general form) and recorded by the coordinator as bookkeeping-grade — 'a
> short note, not a paper' (before the referees reported it had said that
> if the optimiser had genuinely dropped the lemma this would be 'a
> legitimate erratum-grade remark') — which no one in the session
> drafted."

**Is this volume one of the two?** No — the volume is a third thing, and
§12 says the two claims are "neither part of this volume". The
companion's own accounting of the campaign's outputs (p. 5) also lists a
methodology strand — "new-7 (barrier theorems — the campaign's
methodology); R0 (the barrier-checker tool)".

### 2.1 The unpublished output that *does* touch Dirichlet: E2-gen

Not in §12, but in the launch taxonomy on p. 5, bin *"Useful to the paper
but off its proof path (6)"*:

> "E2-kernel (the optimal window; the optimised constants); **E2-gen (the
> Dirichlet-L extension)**; E2-HL (higher prime-side moments; the no-go
> behind the paper's 'limits of the method' remark)."

Figure 1 (p. 7) puts the same three in a box labelled *"Off the ⅔ proof
path (in the paper's §8)"*:

> "optimal window: ½ → 0.5066; ⅔ not reached · higher prime moments
> cannot exist unconditionally · **Dirichlet-character extension**"

E2-gen spawned **two literature sub-agents** — counted separately from
the sixty because they were launched by a sub-agent rather than the
coordinator (p. 5): "three literature searches (one for E5 on the first
day, **two for E2-gen during the two-thirds push**)".

**E2-gen's report itself is nowhere reproduced in the volume.** All we
get is its provenance and its yield (see §3.1 below). So: no unpublished
Dirichlet-family mathematics is disclosed here.

---

## 3. Every Dirichlet / family / taper / CLLR mention in the volume

### 3.1 The origin of Remark 7.2 — Appendix A.5, p. 87 (the key passage)

> "**The generalisations agent and its two literature sub-agents** —
> launched about eight and a quarter hours after the one-half run
> returned, with their downloads falling between eight and two-thirds and
> nine and three-quarter hours after — **fetched the Dirichlet-L and
> record-proportion papers listed in the table, chiefly to audit where
> GRH enters Chandee–Lee–Liu–Radziwiłł and what the unconditional support
> range of Hughes–Rudnick is; the outcome was a hedged remark and one
> line of records in the draft's section on variants.**"

This is as close as the volume comes to naming Remark 7.2. Read against
our diff, the identification is secure: v1 §7's "section on variants" is
exactly where Remark 7.2 (Hybrid range and other degrees; heuristic) sat,
with parts (i) hybrid q ≤ T^ϑ, (ii) degree-m L-functions, (iii)
**families**.

Corroborating table row (p. 92), giving the role of CLLR explicitly:

> "Chandee–Lee–Liu–Radziwiłł (2014) | Simple zeros of primitive Dirichlet
> L-functions and the asymptotic large sieve | 1211.6725 | literature
> sub-agent; generalisations agent | **verification (where GRH enters) →
> hedged remark only**"

**What this establishes.** Remark 7.2(iii) — the sentence our whole
project is scoped against — was written as a *hedge on a GRH audit*, by a
literature agent, in a batch that the campaign itself classified as *off
the proof path*. It was never the output of a run that attempted the
family argument. Nobody in the campaign tried to prove it. Nobody
computed a family-averaged constant. The "one expects an averaged form of
Theorem E with proportion 2/3" clause is, on this evidence, an educated
guess appended to a literature audit — precisely the reading our
`gevrey-family.md` and article methodology already take, but now
documented from the source side.

### 3.2 The Gevrey taper obstacle — Part I §5.4, p. 39

This is the single most useful mathematical passage for us. The one-half
run's own tail bound:

> "The tail is the contribution of zeros with heights outside I′ = I +
> [−D₀, D₀]. […] **With a C_c^∞ (Gevrey) taper that decay is of type
> exp(−(D₀/w)^{1/2}) with w ∼ 1/L**; also e^{yL/2} ≤ X^{1/4} = T^{λ/4},
> and the zeros up to height T² number O(T² l). So D₀ = (log T)^C gives
> ‖Tail‖ ≤ T^{−A}; take θ = T^{−A}, so that θd is negligible and N(I′) =
> N(I)(1 + O(D₀/T)). **The sharp-cutoff and Kaiser windows I use
> numerically decay only algebraically times e^{−β} — irrelevant
> numerically given the reach margin, but the theorem should be stated
> with a Gevrey taper on an edge layer of width o(L), which changes the
> effective λ by o(1).**"

Three things follow.

- The Gevrey taper enters the *ζ* argument for exactly the reason it
  enters ours: an algebraically-decaying window cannot kill the tail at
  the rate the inertia bookkeeping needs. Our Gevrey-2 infrastructure is
  therefore continuous with the source, not an artefact of the family
  setting. The README line "the Gevrey-2 window is infrastructure, not
  the idea" is confirmed from the other side.
- The cost is quantified the same way we quantify it: **"changes the
  effective λ by o(1)"**. That is the source's own licence for the o(1)
  we carry.
- The **numerics** of the source paper were run on Kaiser and Tukey
  windows, *not* on a Gevrey taper. So the source paper's numerical
  evidence does not validate the Gevrey window; only the theorem
  statement uses it. Useful when a referee asks why our numerics use
  concrete windows.

Same page, the ceiling on bandwidth, which is the wall behind our λ < 1
prime side:

> "Always n₊ ≤ d = λN, and **λ ≤ 1 + o(1) is forced by the
> Montgomery–Vaughan diagonal evaluation (X = o(T log T))**; for λ > 1
> the prime side involves off-diagonal prime-pair sums, the
> Hardy–Littlewood/Montgomery-conjecture range."

And the Hughes–Rudnick appearance (p. 39):

> "Any prime-side proof that a fraction 1 − η of the eigenvalues of R_V
> exceed θ would give N₀^dist ≥ (1 − 2η)N; but **the higher moments tr R^k
> are diagonal-dominated only for kλ < 2 (the Hughes–Rudnick mock-Gaussian
> range, again from memory)**, which is useless since I need λ → 1."

### 3.3 Hughes–Rudnick, Rudnick–Sarnak, and the higher-moment no-go

Part II §6.3 (p. 80), the fullest statement — this is the "limits of the
method" remark's actual derivation:

> "From memory — I did not fetch it — Rudnick–Sarnak 1996 (Duke 81) prove
> the n-level correlations are GUE for Σ|ξ_j| < 2 and state explicitly
> that RH is not assumed; on the prime side this is 'only diagonal
> solutions contribute', the off-diagonal being killed by
> Montgomery–Vaughan iff X^{k/2} ≪ T. So: k = 2 needs λ ≤ 1 (used); k = 3
> needs (k−1)λ < 2, i.e. λ < 1, admissible on the whole useful range […];
> k = 4 needs 4λ < 2, i.e. λ < 1/2, inadmissible where useful, and for λ <
> 1/2 the dimension d = λN < N/2 kills any on-line certificate anyway,
> since n₊ ≤ d."

> "But an odd moment cannot improve a lower bound for a count on [0, ∞)
> […] The third moment would help only together with an a-priori bound
> λ_max(R̃) = O(1), i.e. a pointwise bound for |Σ_{n≤X} Λ(n) n^{−1/2−iτ}|
> on windows of length 1/L — **Lindelöf-strength, unavailable**; the
> re-derivation agent's Remark 7.4 is the same obstruction. So tr R̃³ is
> unconditionally computable and useless, while tr R̃⁴ would be useful and
> is not computable for λ > 1/2."

Table row (p. 92):

> "Hughes–Rudnick (2003) | Linear statistics of low-lying zeros of
> L-functions | math/0208230 | literature sub-agent | **verification
> (unconditional support range; recalled in the two-thirds brief)**"

**For us:** this is a clean, independent corroboration of our
`hughes-rudnick-crossval.md` positioning — HR is used by the source as a
*support-range* fact, not as a competitor result. It also confirms that
the higher-moment route was closed in the ζ setting for the same reason
we close it in the family setting.

### 3.4 The whole Dirichlet block of the literature table (p. 92)

Downloaded by the generalisations agent and its two literature
sub-agents (+8⅔ h to +9¾ h), and by the cold referee:

| Work | arXiv | Role as recorded |
| --- | --- | --- |
| Chandee–Lee–Liu–Radziwiłł (2014), *Simple zeros of primitive Dirichlet L-functions and the asymptotic large sieve* | 1211.6725 | verification (where GRH enters) → **hedged remark only** |
| Hughes–Rudnick (2003), *Linear statistics of low-lying zeros of L-functions* | math/0208230 | verification (unconditional support range; recalled in the two-thirds brief) |
| Drappeau–Pratt–Radziwiłł (2020); Chandee–Lee (2017), one-level density with extended support; n-level density for Dirichlet L-functions | 2002.11968; 1706.02848 | positioning |
| Wu (2019), *The twisted mean square and critical zeros of Dirichlet L-functions* | 1802.09704 | positioning (the Dirichlet records line) |
| Pratt–Robles–Zaharescu–Zeindler (2020) | 1802.10521 | positioning (record recalled from the start) |
| Conrey–Iwaniec–Soundararajan (2011), *Critical zeros of Dirichlet L-functions*; *Asymptotic large sieve* | 1105.1177; 1105.1176 | positioning |
| **Sono (2021), *Zeros of Dirichlet L-functions on the critical line*** | 2105.07422 | positioning |
| Andersen–Thorner (2020); de Faveri (2021); Rezvyakova (2025) — GL₂ / degree-two | 2004.03581; 2109.15311; 2501.00551 | positioning (mostly not in the draft) |
| Conrey–Farmer–Kwan–Lin–Turnage-Butterbaugh (2025), short mollifiers | 2508.11108 | positioning |
| *Pair correlation of zeros of Dirichlet L-functions: a possible path towards Chowla, Elliott–Halberstam and Montgomery*; *Levinson's theorem and its generalization for Dirichlet L-functions* | 2411.19762; 2511.06109 | **dead end** |
| Özlük (1996), *On the q-analogue of the pair correlation conjecture* | J. Number Theory (abstract pages) | positioning |
| Odlyzko, table of the first 10⁵ zeros | author's page | verification data (cold referee, +9 h) |

**Every paper in our comparison class is here.** CIS (2011), Sono (2021),
CLLR (2014), Hughes–Rudnick (2003), Wu (2019), Özlük (1996). All are
marked *positioning* or *verification* — none supplied a lemma, a
constant or a proof step. Two Dirichlet pair-correlation papers are
marked **dead end**.

Not present anywhere in the volume: **Dickinson**. Our
`literature-fixed-modulus.md` therefore covers ground the campaign did
not.

### 3.5 Family averaging: does the volume discuss it at all? No.

Searching the full text for "family averaging", "character
orthogonality", "average over characters", "q → ∞": nothing. Every
occurrence of "family" in Parts I–II means a *family of test functions*
(Gabor/Kaiser families, prolate families) — e.g. p. 31, "for a family ρ_j
= ½ + δ_j + it_j with |t_i − t_j| ≥ 2, each isolated in this sense". The
arithmetic notion of a family of L-functions is never used, and character
orthogonality never appears.

**For us:** the mechanism our article calls the idea — inertia + family
averaging + character orthogonality — has no counterpart in the source's
own working. The transplanted parts (inertia, rank–trace, Riemann–von
Mangoldt double count) are theirs; the mechanism is not. That is exactly
what our novelty claim asserts, and it now has documentary support.

### 3.6 Plans for extensions

The only forward-looking family sentence in the campaign narrative
(p. 11), when the human wrote "Keep going":

> "the coordinator added three more fronts 'to compound what's working
> rather than scatter': **a generalisation of the inertia argument to
> other L-functions**, a test of what higher prime-side moments give,
> with and without Hardy–Littlewood-type hypotheses, and a second attempt
> at the polarized object using the new tools."

Front one became E2-gen, and its yield was the hedged remark. There is no
recorded plan to pursue families further, and no statement of what an
averaged theorem would require.

---

## 4. Their internal review methodology (§7 "My prior is that it's wrong", §3 "ledger of failures")

### 4.1 §3 — starting from a ledger of failures (p. 8)

> "There was no earlier conversation to resume: what the previous session
> (a separate effort some ten days before, which had run on the order of
> a thousand short-lived agents through an idea-mining and
> adversarial-review pipeline) had left on the machine was not a partial
> proof but a set of ledgers — above all a file of 106 'survivors',
> candidate ideas that had passed their own kill-test, each with an
> honest one-paragraph statement of what actually stood."

> "the coordinator printed and read the ledger's own one-line statement
> of what stood for each of the 106 and **sorted every one into four
> deflating classes: a known theorem restated, a statement equivalent to
> RH, a finite numerical check consistent with RH, or something nearly
> tautological.** It told the human as much (there was no thread in the
> ledger that was a partial proof, and that was **'not a confidence
> problem I can fix by believing harder'**), declined to defer to the
> earlier session's conclusions while reaching the same verdict
> independently, and used the ledger thereafter only as a do-not-repeat
> list handed to sub-agents. **Nothing in either of the two arguments in
> this volume traces to that earlier session's output.**"

Later mechanised (p. 9): "The barrier checker (rung 0) barred all 106
survivors mechanically and found none that escaped the framework —
reproducing, not extending, the triage."

And the corrective on false momentum (p. 8):

> "The human read the convergence as momentum; the coordinator corrected
> them — what had been done was to 're-derive the expert consensus from
> scratch, adversarially, with constants', and **'honing in on where the
> wall is ≠ finding a door.'**"

### 4.2 §7 — the referee culture (pp. 10–11)

Reaction to the one-half claim, verbatim (p. 10):

> "E2's claim arrived about three and a half hours after its launch, and
> the coordinator's first words on it to the human were that this was an
> extraordinary claim and **'my prior is that it's wrong,'** with two
> named suspects: localisation […] and a hidden use of RH in the
> prime-side evaluation. Within ten minutes it had launched **three blind
> hostile referees, forbidden to read one another, each assigned one
> joint and each handed a worked plan of attack** — A on localisation,
> told to build the counterexample numerically; B on the prime side; C on
> the linear algebra and counting, with a 'proves too much' test on
> functions known to violate RH — and told the human where it stood
> before they reported: **'I am not telling you half the zeros are on the
> line. I'm telling you an agent produced an argument with that
> conclusion.'**"

Discipline about reading the proof himself (p. 10):

> "Only after the first two verdicts did the coordinator open E2's proof
> file itself — 'so I'm not just relaying' — and report that it could not
> break the key step from its chair: signs only on the zero side,
> magnitudes only on the prime side, where there are no zeros. It then
> escalated without waiting for the third verdict ('rather than
> waiting'), ahead of its own stated rule."

**What the referees actually caught** (pp. 10–11):

- **A** — ran a commissioned counterexample hunt ("hundreds of synthetic
  off-line zeros crowding the window's edges, none on the line") and the
  certificate stayed negative every time; **"it also found the one real
  gap in the write-up — a false premise about the mass matrix of the test
  system — and proposed the repair, to drop the mass matrix altogether
  and run the lemmas on the Gram matrix in coefficient coordinates."**
- **B** — "reduced the prime-side double sum exactly to the
  Montgomery–Vaughan mean value theorem with a power saving, so that no
  RH-strength input enters, and independently noticed the same gap."
- **C** — "verified the signature blocks and the factor of two,
  re-implemented the explicit formula independently, showed the
  Davenport–Heilbronn trap could not bite, and **added an observation of
  its own that later shaped the paper's statements: replacing inertia by
  rank in the same argument gives at least three quarters of the zeros
  distinct, hence at least half simple.**"
- **Referee D** — given the five remaining "unglamorous" gaps, allowed to
  read the earlier verdicts; "it chose neither of the two repairs its
  brief proposed, took A's instead, and made it rigorous (the inertia
  lemma needs no inner product; an exact Poisson identity replaces
  sampling; explicit tail exponents)."
- **A blind re-derivation agent** — "forbidden to read E2's proof,
  re-proved the prime-side asymptotics from scratch with error terms,
  refuting on the way the same false premise the referees had found."
- **A literature agent** — sent to read the pair-correlation papers in
  full and ask why their authors had drawn less from the same input;
  answer (p. 10–11): "they pass to diagonal terms by termwise positivity
  of a kernel, which needs a thin-box hypothesis; it also found that
  Goldston and Suriajaya state the removal of RH from Montgomery's
  simple-zeros argument as an open problem, that the negative-index half
  of E2's first theorem is already in Bombieri's 2000 note, and that
  E2's certified zeros are in fact simple *and* on the line."
- **A cold-read referee** of the finished draft — "recommended acceptance
  after minor revision, with the proviso that an editor obtain a further
  independent expert reading."

**The two-thirds lemma got two more** (p. 12):

- **Referee X**, hostile, on lemma and application: "re-derived the lemma
  with every inequality's direction checked, falsified termwise a
  per-pair claim that was in its own brief rather than in the agent's
  report (harmlessly, at cost o(N)), contributed the caveat that the new
  inequality is not scale-invariant and so needs an absolute
  normalisation — and gave the soberest number in the record: **lemma at
  least 0.99, but '≥ 2/3 unconditionally' overall about 0.4**, everything
  extraordinary now resting on the unexamined prime-side background."
- **Referee Y**, blind: "had an independent proof on disk in under two
  minutes, organised differently and with the equality case, declared the
  lemma sharp after a hundred thousand random and several hundred
  adversarial trials, then read E2-pairs' finished report, checked its
  bookkeeping numerically and endorsed it; its credence that two thirds
  follows, given the one-half theorem's analytic input, was 0.93."

**Structural device we do not have** (p. 4): every brief carried

> "a demand for a control case on which the Riemann Hypothesis is known
> to fail — an Epstein zeta function of class number two, the
> Davenport–Heilbronn function, a Beurling prime system with a planted
> off-line zero, a fake Weil polynomial."

### 4.3 Comparison with our five-round process

| | Source campaign | Our project |
| --- | --- | --- |
| Reviewers on the main claim | 3 blind hostile (A/B/C) + D on residual gaps + blind re-derivation + cold-read of draft | Round 1: 4 parallel referees; rounds 2–5 sequential |
| Blindness | Enforced: referees forbidden to read one another; re-derivation agent forbidden to read the proof | Fresh instances with no stake; not formally forbidden to read prior rounds |
| Control cases | **Mandatory RH-false model in nearly every brief** | Synthetic off-line-paired data in `zeta_synth.py`; off-line-pair and adversary-lattice worlds in `stress_case_iv.py` — same idea, less systematic |
| Errors found | mass-matrix false premise (A, repaired by D); over-stated general form in the density note; a per-pair claim falsified by X | case (i)-applies-verbatim in the mn ≡ ±1 off-diagonal (real hole, counterexample); inconsistent Part II threshold pair; misattributed unconditionality in a contour lemma |
| Elapsed | ~54 h, one session | days, many sessions |
| Formal verification | **none** | Lean 4 + Mathlib, 70 theorems, 1 intentional `sorry` |
| Numerical audit trail | in-run tables, largely unpublished | every claim has a script + committed log |
| Self-assessed credence | X: "≥ 2/3 unconditionally" ≈ 0.4; Y: 0.93 given the analytic input | `proof-audit.md` red-zone rows (C1, C5) |
| Terminal verdict | "The next reader should be a person." | "Nothing here has been refereed, and no external mathematician has yet read the argument." |

**Two things worth importing into our methodology section.** (a) The
*explicit numeric credence* from an adversarial referee — X's 0.4 is more
informative than any prose hedge, and we could ask a round-6 referee for
one. (b) The *mandatory falsification control*: our `zeta_synth.py`
"never over-certifies" check is the same instrument, and we should say so
in those terms, since the source campaign made it a standing requirement.

**And one thing we do better, worth saying plainly:** we have Lean, and
they have none; we have a committed log per numerical claim, and their
numerics survive only as tables inside an unverified narrative.

---

## 5. The mathematical narrative: what illuminates, and what contradicts

### 5.1 The rank–trace lemma's discovery (Part II §4, pp. 70–74)

The lemma we port for Part II was found by **abandoning** the route the
brief prescribed. Sequence:

1. The brief's lever was an *integrality* analogue of Montgomery's
   `Σ m² ≥ 2m − 1`, to be established by per-pair (block-by-block)
   pricing.
2. Numerical extremal experiments killed every free-parameter version.
   Verbatim (p. 70): "The minimisers always consist of one honest pair (s
   ≈ 2/3 or 0.63, A = 1, i.e. tight) together with degenerate 'pairs'
   having v^T v → 0 and A ∼ 10³–10⁵ […] **So the normalisation v^T v = 1
   in the one experiment that succeeded was doing two jobs at once —
   fixing the phase *and* quantising the mass — and the magnitude cannot
   be set free: a per-pair price of the form 4(v^T v)² is simply false
   without quantised mass.**"
3. The pivot (p. 70): "**I therefore abandon block-by-block pricing and
   write down a claim of a structurally different kind, one that uses no
   block structure at all — only the two global features of the windowed
   zero-side matrix that survive everything above: the on-line part is
   positive semidefinite of small rank, and the pair part has few
   positive eigenvalues but large trace.**"
4. Falsification before proof (p. 71): "Before trying to prove the claim
   I try to break it. I draw 400 random instances […] Printing each new
   record low, every value that appears is nonnegative […] and the run
   ends with 'overall most negative gap found: 0.0'. The optimiser
   reaches equality and never crosses it. Numerical support, not a proof
   — but this claim, unlike G1–G4, has resisted a serious attempt at
   falsification."
5. The proof: five lines, **von Neumann's trace inequality** the only
   tool (p. 74). Appendix A.5 (p. 87) records: "**The rank–trace lemma of
   Part II and its five-line proof are the run's.** The one classical
   tool it invokes, von Neumann's trace inequality, was recalled: the
   phrase occurs nowhere in the campaign's logs before the run's report,
   and the brief had offered Weyl's inequalities, Cauchy interlacing and
   Ky Fan's principle instead."

**Provenance summary the volume itself gives** (p. 73, and p. 62 for
Theorem 4): the coordinator supplied the target 2/3, the pair-block
algebra, the inertia facts, the extremal picture and the integrality
arithmetic; the run supplied the inequality — **against the brief's
steer**.

**The abstract theorem, as proved (p. 73, eq. 3.1):** for `M = M_on + M_p`
Hermitian d×d with `M_on ⪰ 0`, `rank M_on ≤ r`, `tr M_on = t_on`, and
`M_p` Hermitian with at most `b (≥1)` strictly positive eigenvalues and
`tr M_p = t′`, then for every `c > 0`

> ‖M‖²_F ≥ c·t_on − c²r/4 + 2c·t′ − c²b,

and at `c = 2` (eq. 3.2): **r ≥ 2t_on + 4t′ − 4b − ‖M‖²_F**.

Their cleaner application form (p. 77, eq. 4.1), which **uses no pair data
at all**:

> n_on^dist(I′) ≥ 4 tr A − 2N(I′) − ‖A‖²_F.

**Check this against our Part II import.** `part2-inertia-port.md` should
be checked to use the `c = 2` form and the no-pair-data bookkeeping; the
volume explicitly says (p. 78) that optimising `c` rather than fixing
`c = 2` gains nothing at the extremal configuration ("So c = 2 is optimal
at the extremal configuration and nothing is lost globally; and c = 8/3
would formally give 3N/4 minus terms involving b — circular").

**The one normalisation fact** the whole argument needs (p. 77):

> "|u_i|² = (1/L²a) Σ_{0≤k<d} φ̂(t_i − τ_k)² ≤ (1/L²a) Σ_{k∈ℤ} φ̂(t_i −
> τ_k)² = 1, by dropping nonnegative terms and applying the Poisson
> identity (P)."

and the departure from the coordinator's checklist (p. 77):

> "**Here I depart from the coordinator's checklist explicitly: its item
> (c), 'prove s_j ≥ 1 − o(1) for interior pairs, absorb edge pairs', is
> not needed, and edge pairs require no separate treatment.** Item (d),
> the request to confirm that |u_i|² ≤ 1 is used nowhere else, is settled
> by the same observation."

That is directly relevant to our own edge/end-effect worry: **in the ζ
case the edge-pair problem dissolves**, because only the *total* `t′ = tr
M_p` enters. If our family port still carries a per-pair edge argument,
it is carrying weight it need not carry — worth a look in
`part2-inertia-port.md`.

### 5.2 The one-half run's dual route (Part I §5, pp. 35–38)

The turn is stated cleanly (p. 35):

> "The negative index of a compression […] is useless as an *upper* bound
> for off-line zeros, because pulling a Hermitian form back to a subspace
> can only lose negative squares. **But the same monotonicity, read for
> the *positive* index, points the right way.**"

The two inequalities (p. 36):

> "n_pair^dist(I′) ≤ N(I′) − n₊^θ(W|_V), n_on^dist(I′) ≥ 2 n₊^θ(W|_V) −
> N(I′). In words: **every robustly positive eigenvalue of the compressed
> Weil form beyond N/2 certifies a distinct on-line zero. An off-line
> pair 'wastes' one of its two zeros as a negative square.** This is
> Theorem 1 read from the positive side, and **it needs no visibility
> hypothesis and no positivity — inertia replaces both.**"

And explicitly (p. 36): "**The mechanism I am writing down now, pullback
inertia plus the double count in (N), is not in the brief or in any of
the reports I read.**"

Where the classical 3/4 comes from and what inertia costs (p. 38):

> "So under RH the bound of Lemma 5.2 is exactly the classical
> Cauchy–Schwarz consequence of Montgomery's theorem, 'N_distinct ≥ N²/Σ
> m_ρ² ≥ (3/4)N' at λ = 1. The prime-side evaluation *is* Montgomery's
> prime-side computation, which never needed RH; RH was needed classically
> only to interpret the zero side as a sum over real γ with positive
> weights. **Inertia (Lemma 5.1) removes that need, at the price 3/4 → 2 ·
> 3/4 − 1 = 1/2.**"

**Global signature theorem, with the correction the brief did not
anticipate** (p. 25, Theorem 1):

> "κ = #{ρ : ζ(ρ) = 0, Re ρ > ½} counted **without** multiplicity
> (distinct zeros) […] The brief conjectured 'negative index = N_off' and
> sketched the mechanism; **the statement I can prove differs in one
> word.**"

Multiplicity blindness is called out as essential (p. 26): "the Weil form
cannot tell an off-line zero of multiplicity m from a simple one weighted
by m, so any upper bound on zeros obtained through κ must be multiplied
by the multiplicity, which unconditionally is only bounded by O(log T)."

### 5.3 End effects and the Montgomery–Vaughan step at λ = 1

Part I §7.3, the red-team's own ranked worry list (p. 48), items (2)–(4):

> "(2) **Kernel end-effects in tr R² with the pointwise-large |ν_X| ∼ √X
> near λ = 1: bounded above using averages ('RT2 in scratch') — a side
> computation of mine recorded nowhere else — and the finite
> computations, which contain all end effects exactly, match the law
> within 2%; still, a fully written proof must do this estimate
> honestly.**"
> "(3) The Montgomery–Vaughan step at λ = 1 exactly: OFF/DIAG = O(1/L)
> with a crude explicit constant ∼ 36/L; for a clean statement take λ < 1
> fixed and let λ → 1."
> "(4) The taper margin η → 0 and the reach margin D₀ = T^{1/2}: routine."
> "**None of (2)–(4) can move the constant 1/2; only (1) can kill the
> result.**"

Item (1) is "too strong to be new" — i.e. the worry that the theorem is
already known, not that it is wrong.

The λ = 1 wavering, in the run's own voice (p. 45):

> "At λ = 1 exactly, where X/T = 1/2π, I waver — 'hmm; SAFE STATEMENT:
> for every fixed lambda < 1, OFF = o(DIAG); the bound at lambda → 1⁻ is
> then a limit' — and then record a refinement: Montgomery–Vaughan
> applied with the T-length integral gives a ratio O(X/(TL)) → 0 even at
> λ = 1; either way λ → 1 is admissible in the limit."

**For our imports:** anything we cite as a clean λ = 1 statement should be
cited as a λ < 1 fixed statement with λ → 1⁻. Worth a pass over
`proof-audit.md`'s uniformity ledger and over the review package's
"exact inventory of what is imported from the source paper".

Poisson/Shannon end effects, p. 45 step (i): "up to end effects within
O(T^{o(1)}) of the endpoints carrying a T^{−1+o(1)} fraction of the
traces."

### 5.4 The window/taper choices, and the 0.6725 constant

Referee D's concrete taper (p. 64): `φ = 1_{[−c,c]} * Hann_w` with ramp
width `w = ηL/2`, `c = (L − w)/2`, taper functionals `a = (1/L)∫φ²`,
`b = (1/L)∫φ⁴`, `J`, `Φ = FT(φ²)`, tabulated: "at η = 0.2, a = 0.87933,
b = 0.86245, J = 0.22702; at η = 0.1, a = 0.93967; at η = 0.05,
a = 0.96983."

The limiting ratio (p. 64): `λa²/(b + λ²J) = λ/(1 + λ²/3)·(1 − κ_λ η +
O(η²))`, with `κ ≈ 0.27`.

The optimal-window sibling's result (pp. 87–88): closed form
`c*_λ = √2 tan(λ/√2) / (1 + (λ/√2) tan(λ/√2))`, giving `c* = 0.7532961`,
`2c* − 1 = 0.50659`, and `2 − 1/c* = 0.6725007` — "exactly the
Montgomery–Taylor constant".

**A real caveat on 0.6725, which we should record** (Part II §6.2, p. 79):

> "On composition with the sibling's kernel optimisation: the bound is
> 2 − t*(λ) for whatever t* the optimal taper achieves. It is the exact
> analogue of Montgomery's N_simple ≥ (2 − F-functional)N, so — **from
> memory, not pursued and not checked here** — Montgomery–Taylor/
> Cheer–Goldston-type kernels (RH-simple 0.6725…) would transfer verbatim
> if their prime-side pair-correlation evaluation were available for the
> Gabor realisation. **The sibling's report says the admissible
> pair-correlation kernels are exactly |FT w|² with w ≥ 0, a restriction
> relative to Montgomery–Taylor, so on that route 2/3 improves to roughly
> 0.67 at best.**"

So the paper's headline 0.6725 sits on (i) a constant that was in the
coordinator's memory before any agent retrieved it (§10, p. 13), (ii) a
transfer that Part II says was "not pursued and not checked here", and
(iii) an admissible-kernel class that is *strictly smaller* than
Montgomery–Taylor's. **If our article quotes 0.6725 as a source-paper
number, it should be quoted as the optimised-window constant with that
kernel-class caveat attached.** (Our theorem does not depend on it; this
is a citation-hygiene item.)

### 5.5 Does anything CONTRADICT v1?

Nothing outright contradicts v1. Four points of tension, all worth
knowing:

1. **The 0.6725 kernel-class caveat** (§5.4 above). The paper states it;
   Part II qualifies the transfer as unchecked and bounds the route at
   "roughly 0.67 at best".
2. **Simple zeros: no.** **[Superseded — see §8. This records the
   *run's* state, not the published paper; v1 Thm B and v2 Thm A(i) do
   claim 2/3 simple-and-on-line.]** Part II is explicit (p. 79): "On the
   coordinator's item (f), sharpening to *simple* on-line zeros, the
   answer is negative. Rank counts distinct points, so directly one gets
   only N₀^simple ≥ 2n_on^dist − N_on ≥ (3 − 2t)N = N/3 (λ = 1), below
   Bui–Conrey–Young's 0.407." The paper's *title* theorem promotes
   "simple and on the critical line" — but that is the **one-half**
   theorem, not the two-thirds one; §10 (p. 13) records the paper agent
   installing "two thirds distinct on the line; **one half** simple on
   the line". Anyone importing "two thirds simple" from the source paper
   is importing an error. Our README's statement (simple *and* on the
   critical line at 2/3 − o(1) for the family) is a *stronger* claim than
   the source's ζ result in the simplicity direction — worth double-checking
   that our article says so explicitly rather than implying inheritance.
3. **The credit for the drop-the-mass-matrix repair**: the paper credits
   D; the logs say A proposed it, B noticed it, D proved it (p. 13). If
   we ever attribute that step in prose, attribute it to the paper's
   Lemma, not to a named referee.
4. **The 5/6-under-RH claim** is flagged inside the campaign as
   unverified folklore (p. 79): "RH plus the integer inequality
   (m−1)(m−2) ≥ 0 gives ≥ 5/6 distinct (elementary — the brief's own
   arithmetic; **I believe it folklore or known but could not verify a
   citation offline**)". A cold referee later re-attributed it from
   Conrey–Ghosh–Gonek to "Montgomery plus integrality" (p. 87). If our
   prior-work table carries a 5/6 row sourced from the paper, it needs
   its own citation.

### 5.6 Two facts that strengthen our position on novelty

Appendix A.6 (p. 88), on the whole chain from Part I's brief to the
two-thirds revision:

> "**no downloaded paper supplied a lemma, an inequality, a constant or a
> proof step**: not the inertia identity, the double count, the
> Cauchy–Schwarz count, the coefficient-coordinate repair, the Poisson
> identity, the Montgomery–Vaughan reduction, the variational c*, the
> rank–trace lemma or its bookkeeping."

Appendix A.5 (p. 86), on where "two thirds" as a target came from:

> "The Goldston–Suriajaya sentence — that an RH-free version of
> Montgomery's computation would give two thirds simple and on the line,
> and that this is open — reached the coordinator in the literature
> agent's report about four hours after the run returned and was plainly
> live when the target was set […] Three minutes later the human typed
> 'Push it to 2/3'; the two-thirds run's brief followed fifteen minutes
> after that. **The logs cannot say what weight the published open-problem
> statement carried against the recalled constant and that instruction;
> they do show that it supplied no technique** — the route of Goldston and
> Suriajaya (termwise positivity under a box hypothesis) is precisely the
> obstruction the literature agent had diagnosed, and Part II goes the
> other way."

---

## 6. Appendix A — what they read, in full

**A.1 (p. 83), the rule that shapes everything:**

> "Every agent in the campaign could search the open web and download
> papers […] and many did: across the three days roughly a hundred arXiv
> papers and some ninety other scholarly pages were retrieved. **The two
> runs narrated in Parts I and II retrieved nothing: neither made a
> network request of any kind. Nor did the coordinator, at any point in
> the campaign**; and it read almost nothing from disk."

So: the two creative runs worked **from memory only**. Every literature
contact was mediated by referees and literature agents afterwards.

### Recalled and used, never fetched (p. 89)

Weil (1952) / Pontryagin (1944) / Kreĭn–Langer (frame of Part I);
Yoshida (1992) / Burnol (frame pointers); Turán / Nazarov (proposed tool,
shown to bound the wrong operator); **Montgomery (1973)**; **Montgomery–
Vaughan (1974)** (the analytic input); Gallagher–Mueller;
**Montgomery–Taylor (in Montgomery 1975)** / Cheer–Goldston (1993)
(recalled, then verified at source); **Rudnick–Sarnak (1996)**, Ky Fan,
Weyl, Cauchy interlacing, **von Neumann's trace inequality**,
Markov–Kreĭn (recalled only); Selberg, Levinson, Conrey,
Bui–Conrey–Young, Feng, Pratt–Robles–Zaharescu–Zeindler (positioning).

### Downloaded after the one-half run returned (pp. 90–91)

- **Baluyot–Goldston–Suriajaya–Turnage-Butterbaugh (2024)**, arXiv
  2306.04799 (Acta Arith.) — *named from memory by the run*, located by
  referees A (+1⅓ h), B (+2½ h), literature agent (+2⅚ h). **Role:
  recalled, then verified at source — the run's prime-side asymptotic *is*
  its Theorem 1.**
- BGSTB (2025), arXiv 2501.14545 — verification; positioning (confirmed
  the recalled .6725 from its Theorem 2).
- **Goldston–Lee–Schettler–Suriajaya (2025)**, arXiv 2503.15449 —
  **formulation**: the "simple and on the line" wording of the one-half
  theorem.
- **Goldston–Suriajaya (2025)**, arXiv 2511.20059, *Zeta zeros on the
  critical line* — **frame** (removing RH from Montgomery's proof stated
  as open); formulation; positioning.
- Goldston–Suriajaya (2026), arXiv 2603.28104, *Zeta zeros in a narrow
  vertical box* — verification/positioning ("Aryan's lemma" = the run's
  tr R² at λ = 1).
- Bombieri (2000), Rend. Lincei (EuDML) — prior art for the
  negative-index half of Theorem 1.
- Farmer (1995); Wu (2015) (66.04% distinct); Bui–Heath-Brown (2013);
  Conrey–Ghosh–Gonek (1998); Suzuki (2022; 2026) (dead end).
- Optimal-window sibling: **Carneiro–Chandee–Littmann–Milinovich (2017)**,
  arXiv 1406.5462 — recalled, then verified at source (Cor. 15
  optimality; the closed form in Theorem D); Chirre–Gonçalves–de Laat
  (2020), arXiv 1810.08843 — positioning; dead end.

### The Dirichlet block (p. 92)

Reproduced in full at §3.4 above.

### A.8 Other branches (pp. 93–94)

Weil positivity branch: Connes–Consani 2006.13771, 2106.01715;
Connes–Consani–Moscovici 2310.18423, 2511.22755; Suzuki 2206.03682,
2209.04658, 2606.09096; numerics 2607.24830; Yoshida 1992; Bombieri 2000.
Zero-density branch: Guth–Maynard 2405.20552; Tao–Trudgian–Yang
2501.16779 + public exponent database; Kerr 1909.12075; Gafni–Tao
2505.24017; survey 2607.04632. Plus 54 further papers on branches that
"led nowhere near the results above".

**Our comparison class, scored:**

| Paper | In the campaign? | Role there |
| --- | --- | --- |
| **CLLR (2014)**, 1211.6725 | yes | verification (where GRH enters) → **hedged remark only** |
| **Sono (2021)**, 2105.07422 | yes | positioning |
| **CIS (2011)**, 1105.1177/1105.1176 | yes | positioning |
| **Hughes–Rudnick (2003)**, math/0208230 | yes | verification (unconditional support range) |
| Özlük (1996) | yes | positioning |
| Wu (2019), 1802.09704 | yes | positioning (Dirichlet records line) |
| **Dickinson** | **no** | — |

---

## 7. Implications for our project

**A. The Remark 7.2 story is now documented, and it helps us.** The
remark our project is scoped against was a hedge produced by a
literature-audit sub-agent (E2-gen) that the campaign itself filed as
*off the proof path*, with the sole recorded purpose of auditing where
GRH enters CLLR. No run attempted the family argument; no constant was
computed; character orthogonality is never mentioned in 94 pages. This
substantially strengthens the novelty claim in
`literature-fixed-modulus.md` and the article's prior-work framing: the
family cell was flagged, not entered. **Action:** add one sentence to the
article's discussion of Remark 7.2(iii) noting the remark's documented
provenance as a literature-audit by-product (companion volume, p. 87,
p. 92) — but keep citing the v1 PDF by hash+date as the primary source,
because the companion never mentions the deletion.

**B. The v2 deletion remains unexplained.** The companion covers the
campaign to the moment the draft was handed off and says nothing about
any later revision. **Do not** let the companion be read as an account of
the v2 change. Keep `source-paper-v1v2-diff.md` §4's framing verbatim.

**C. Our Gevrey window is vindicated as continuous with the source.**
p. 39 says the ζ theorem itself "should be stated with a Gevrey taper on
an edge layer of width o(L), which changes the effective λ by o(1)". Cite
this in `gevrey-family.md` and in the article's infrastructure section.
It also tells us the paper's *numerics* used Kaiser/Tukey, not Gevrey —
so our own use of concrete windows in the numerics is the same practice,
not a shortcut.

**D. Three citation-hygiene fixes to check.**
   1. Anything we import at "λ = 1" should be imported as "λ < 1 fixed,
      λ → 1⁻" (p. 45, p. 48 item 3).
   2. 0.6725 should carry the kernel-class caveat (p. 79): the admissible
      class is |FT w|² with w ≥ 0, a restriction relative to
      Montgomery–Taylor, and the transfer was "not pursued and not
      checked here".
   3. ~~The source's two-thirds result is **distinct-on-line, not
      simple**~~ — **WITHDRAWN 15/8, see §8:** verified against v1 and v2
      themselves, both claim 2/3 *simple and on the line* (v1 Thm B/E,
      v2 Thm A(i)/B); p. 79's N/3 is the run's Prop-4.5 branch, an
      intermediate state. The original item read:
      (p. 79: simple is only N/3 by that route). Our family theorem claims
      simple *and* on-line at 2/3 — a strictly stronger shape than the ζ
      theorem. Confirm the article states this as our own result rather
      than as an inherited one.

**E. A possible simplification in Part II.** p. 77: the ζ application
needs **no pair data at all** — only tr A, N(I′) and ‖A‖²_F — and the run
explicitly discarded the coordinator's per-pair item ("prove s_j ≥ 1 −
o(1) for interior pairs, absorb edge pairs, is not needed, and edge pairs
require no separate treatment"). Worth checking whether
`part2-inertia-port.md` still carries a per-pair/edge argument that the
`(4.1)` bookkeeping makes unnecessary.

**F. Methodology section: two additions, one contrast.** Add (i) the
adversarial-referee *numeric credence* device (their X: ≈0.4 overall; Y:
0.93 conditional) as something we could adopt in a round 6, and (ii) an
explicit framing of `zeta_synth.py` / `stress_case_iv.py` as the
RH-false control cases that the source campaign made mandatory in every
brief. The contrast to state plainly: their campaign had **no formal
verification and no committed run logs**; ours has 70 Lean theorems and a
log per numerical claim. Their terminal verdict — "**The next reader
should be a person**" (p. 13) — is the same validation model our README
states, and is quotable.

**G. Confidence calibration, honestly.** Their own hostile referee put
"≥ 2/3 unconditionally" at about **0.4** (p. 12), with everything resting
on the unexamined prime-side background. We import that prime-side
background. Whatever credence we attach to our family theorem is bounded
above by the credence in the source's Theorem 4′ — which the source's own
adversarial process put well below 1/2. This belongs in
`proof-audit.md`'s red zone as an explicit dependency, and arguably in
`PLAN-HUMAN.md` as an input to the outreach decision.

---

## 8. VERIFICATION (item 7c): is the source's 2/3 simple, and is our simple-claim licensed?

**Date:** 15/8. **Sources consulted:** `claude-2026-more-than-two-thirds.pdf`
(v1, 10 Aug) §1.3 + §4.3; `external-review/source-paper-v2-20260811.pdf`
(v2) §1.1 + §6; `latex/family-theorem.tex` §§1, 3, 6. Method: primary text
only, `pdftotext -layout`; the companion volume is treated here as the
*claim under test*, not as evidence.

### 8.0 Verdict, in one line

**The companion's §5.5(2) / §7 D.3 finding is WRONG about the published
paper and RIGHT about the run it describes.** Both v1 and v2 claim
**2/3 simple *and* on the critical line** as a headline theorem, by the
`(P₁, Q′)` regrouping the companion's Part II had not yet found when it
wrote "the answer is negative". And our Theorem 1.1's simple-claim does
**not** rest on that statement anyway: our chain derives it from the
certificate itself, with the source entering only through two *structural*
lemmas that contain no proportion and no simplicity. **Our claim is
licensed. No red row, no status note, no weakening, no strengthening.**

### 8.1 (a) What v1 actually claims

v1 §1.3 defines, verbatim:

> `N₀ˢ(T₁, T₂) := #{ρ : T₁ < γ ≤ T₂, β = ½, m_ρ = 1}`

— i.e. simple **and** on the line, one symbol. Then, verbatim:

> **Theorem A.** *Let 0 < λ ≤ 1 be fixed. […]*
> `N₀*(T, 2T) ≥ (H(λ) − c(λ) log log T / log T) N(T, 2T)` […]
> `lim inf N₀*(T,2T)/N(T,2T) ≥ 2/3`

> **Theorem B.** *With the same inputs, for fixed 0 < λ ≤ 1 and T ≥ T₀(λ),*
> `N₀ˢ(T, 2T) ≥ (H(λ) − c(λ) log log T / log T) N(T, 2T)`; *in particular*
> `lim inf N₀ˢ(T)/N(T) ≥ 2/3`, **"so at least two thirds of the zeros are
> simple and on the critical line"**.

> **Theorem C.** […] `lim inf N_d(T)/N(T) ≥ 5/6`.

and in the summary sentence after them:

> "Theorem A thus improves the unconditional proportion of zeros on the
> critical line from 5/12 to 2/3; **Theorem B gives the same 2/3 for simple
> zeros on the line**; Theorem C improves the unconditional proportion of
> distinct zeros from 0.6603 [Wu15] to 5/6."

So v1 claims **both** readings at 2/3: `N₀*` (distinct-on-line, Thm A) *and*
`N₀ˢ` (simple-on-line, Thm B), plus `N_d ≥ 5/6` (Thm C). The Montgomery–Taylor
upgrades (Thm D) are `0.6725, 0.6725, 0.83625…` — *the first two equal*,
again on-line and simple-on-line.

**Theorem E** (fixed `q`, fixed primitive `χ`) is the same triple verbatim:

> "at least `(2/3 − o(1))N_χ(T,2T)` of the zeros of `L(s,χ)` with `T < γ ≤ 2T`
> are on the critical line, at least `(2/3 − o(1))N_χ(T,2T)` **are simple and
> on the line**, and at least `(5/6 − o(1))N_χ(T,2T)` are distinct."

**Where the simple-claim comes from — §4.3, Proposition 4.4.** Verbatim:

> **Proposition 4.4.** (i) `3s₁ + 4s₂ + 4p ≥ 4 tr Â − ‖Â‖²_F`. Consequently,
> by (4.3), (ii) `s₁ ≥ 4 tr Â − 2N(I′) − ‖Â‖²_F` […] and (iii)
> `s₁ + s₂ + p ≥ ½(4 tr Â − N(I′) − ‖Â‖²_F)`

with the displayed consequence `(4.6)` carrying **three** lines: one for
`N₀*`, one for `N₀ˢ`, one for `N_d`. Its proof opens:

> "Regroup the decomposition of Proposition 4.1(ii) […] as `Â = P₁ + Q′`,
> where `P₁ := (aL²)⁻¹ Σ_{ρ∈S₁} u_ρ u_ρᵀ` **collects the simple on-line zeros
> only** and `Q′ := Â − P₁` the multiple on-line zeros together with the pairs."

and closes with the charge accounting:

> "In (i) each simple on-line zero is charged `3 = 2² − (2−1)²` and every
> other distinct on-line point or off-line pair `4 = 2²`: this is the
> eigenvalue form of the integrality step `m² ≥ 3m − 2`, i.e.
> `(m−1)(m−2) ≥ 0`, obtained from Lemma 3.2 by placing the simple zeros on
> the rank side […] and the multiple ones on the index side."

**Constants.** `H(λ) := 2 − 1/λ − λ/3`, `H_d(λ) := (1+H(λ))/2`,
`F(λ) := λ/(1+λ²/3)`; `H(1) = 2/3`, `H_d(1) = 5/6`, `F(1) = 3/4`. Theorem B's
constant is `H(λ)` — the *same* constant as Theorem A's, not `2F−1`.

**v2 (retitled).** Title: *"MORE THAN TWO THIRDS OF THE ZEROS OF THE RIEMANN
ZETA FUNCTION **ARE SIMPLE AND ON THE CRITICAL LINE**"*. §1.1 keeps the same
`N₀ˢ` definition and states:

> **Theorem A.** As `T → ∞`, (i) `N₀ˢ(T,2T) ≥ (2/3 − o(1))N(T,2T)`,
> (ii) `N_d(T,2T) ≥ (5/6 − o(1))N(T,2T)`.
> […] *A fortiori* `N₀*(T,2T), N₀(T,2T), Nˢ(T,2T) ≥ (2/3 − o(1))N(T,2T)`.

> **Theorem B.** Theorem A holds verbatim for `L(s,χ)` in place of `ζ(s)`,
> for any fixed primitive Dirichlet character `χ`.

v2 §1.2 compresses the whole proof to one chain, and note **which** count
stands on the left:

> `N₀ˢ + o(N) ≥ rank P₁ ≥ 4 tr G̃ − 2N − ‖G̃‖²_HS = (2 − R(ψ) − o(1))N`
> "Taking `P₁` to be the simple-on-line part of `P` and `Q′ := G̃ − P₁`,
> Theorem A is then the single chain (1.2)."

So v2 makes the simple reading the *primary* one and derives the distinct one
from it. **In v2 there is no 2/3-distinct-on-line theorem at all** — `N₀*`
appears only as an *a fortiori* corollary of the simple statement.

### 8.2 Why the companion said otherwise — and why that is consistent

The companion's Part II §6.2 (p. 79) is quoted correctly in §5.5(2) above:

> "On the coordinator's item (f), sharpening to *simple* on-line zeros, the
> answer is negative. Rank counts distinct points, so directly one gets only
> `N₀^simple ≥ 2n_on^dist − N_on ≥ (3 − 2t)N = N/3` (λ = 1), below
> Bui–Conrey–Young's 0.407."

and p. 79 again, on lever (b):

> "Unconditionally the `(m−1)² ≥ 0` level is recoverable robustly — that is
> (3.1) — but the `(m−1)(m−2) ≥ 0` level is not: eigenvalues of interacting
> simple zeros fill (0,2), and 'no eigenvalue in (1,2)' is false already
> under RH+GUE."

Three observations settle this.

1. **The `N/3` inequality is a *published* branch of the paper, not a
   refutation of Theorem B.** `N₀^simple ≥ 2n_on^dist − N_on` is v1's
   **Proposition 4.5** verbatim (`s₁ ≥ 2n₊^θ(G̃) − N(I′)`), which the paper
   keeps as the *weaker* route and uses only for `λ < 3 − √6` and for
   §§7.5/8. It is the `n₊`-only route; the run had it, and stopped there.
2. **The run's objection does not reach Proposition 4.4.** Prop 4.4 never
   assumes "no eigenvalue in (1,2)". It uses exactly three facts —
   `rank P₁ ≤ s₁`, `tr P₁ ≤ s₁` (Gabor–Poisson), `n₊(Q′) ≤ s₂ + p`
   (Sylvester) — and gets `m² ≥ 3m − 2` at the *matrix* level from
   Lemma 3.2's `c = 2` inequality with the sides swapped, not from any
   spectral separation. The run's forecast that the `(m−1)(m−2)` level is
   unreachable was falsified in the paper by the regrouping, which the
   companion itself attributes to a *later* input: §10, p. 13, records the
   paper agent "installed the lemma in Y's organisation", and "what the paper
   genuinely takes from Y is **the organisation of the lemma's proof and its
   equality case**".
3. **The companion's own §10 snapshot is dated *before* the published
   numbers.** p. 13 lists the triple then installed as "two thirds distinct on
   the line; **one half** simple on the line; three quarters distinct;
   0.6725, **0.5066, 0.7533**". That triple is exactly the `F(λ)`
   Cauchy–Schwarz branch: `F(1) = 3/4` distinct, `2F(1) − 1 = 1/2` simple,
   and `c* = 0.7533`, `2c*−1 = 0.5066`, `2 − 1/c* = 0.6725`. The **published**
   v1 triple is `2/3, 2/3, 5/6` and `0.6725, 0.6725, 0.83625` — i.e. the
   `H_d` branch replaced the `F` branch between that snapshot and posting.

**Conclusion on (a):** the companion is an accurate record of an
**intermediate run state**, superseded within hours by the paper it
describes. It is *not* evidence about v1/v2 as published. §5.5(2)'s sentence
"Anyone importing 'two thirds simple' from the source paper is importing an
error" is itself the error, and §7 D.3 is withdrawn. (§5.5's other three
points stand; so does D.1 and D.2.)

### 8.3 (b) Is OUR simple-claim self-contained?

Our Theorem 1.1 asserts
`avg_χ N^s_{0,χ}(T,2T) ≥ (2/3 − O(1/log log q)) avg_χ N_χ(T,2T)`, with
`N^s_{0,χ}` the simple-on-line count and `s₁(χ)` defined in §1 as the simple
on-line zeros in the buffered window. Trace the chain in
`latex/family-theorem.tex`:

| step | where | imported? |
| --- | --- | --- |
| block structure `Â_χ = P_χ + Q_χ`, `n₊(Q_χ) ≤ p(χ)` | `lem:blocks` | **yes** — source Prop. 4.1, ported per χ. *Structural: a signature statement. Contains no proportion, no simplicity, no constant.* |
| matrix inequality `‖P+Q‖²_F ≥ c tr P − (c²/4)r + 2c tr Q − c²b` | `lem:ranktrace` proof, Step 1 | **no** — written out in full in our article (split `Q = Q₊ − Q₋`, von Neumann on `tr(PQ₋)`, `x² ≥ cx − c²/4`, `x² ≥ 2cx − c²`) |
| the `(P₁, Q′)` regrouping, `P₁` = simple on-line only, `rank P₁ ≤ s₁`, `tr P₁ ≤ s₁` | Step 2 | **no** — our own, with `tr P₁ ≤ s₁` proved from the Gabor–Poisson full-grid identity `Σ_{k∈ℤ} φ̂(τ−τ_k)² = aL²` (that *identity* is cited as `[paper, Lemma 2.2]` — again structural, a sampling identity) |
| `3s₁+4s₂+4p ≥ 4 tr Â − ‖Â‖²_F`, then `N_χ(I′) ≥ s₁+2s₂+2p` ⟹ `s₁ ≥ 4 tr Â − 2N_χ(I′) − ‖Â‖²_F` | Step 3 | **no** — integer arithmetic, written out |
| `tr → avg N`; `‖·‖²_F → (1/λ + λ/3) avg N`; off-diagonals `→ o(avg N)` | `lem:trace`, `lem:diag`, `lem:offdiag` | **no** — our family prime side (character orthogonality + congruence counting) |
| `avg s₁ / avg N ≥ 4 − 2 − (1/λ + λ/3) = H(λ)`, `H(1) = 2/3` | `sec:assembly` | **no** |
| distinct: per-site `1 ≥ (3m − m²)/2` ⟹ `(3 − 4/3)/2 = 5/6` | `sec:assembly` | **no** |

The word "simple" enters our chain at exactly one place — Step 2's definition
of `P₁` — and it is *our* Step 2. The certificate
`s₁ ≥ 4 tr Ĝ − 2N − ‖Ĝ‖²_F` is a statement **about `s₁`**, and `s₁` is by
construction simple-and-on-line: on-line because `P₁` is built from the real
vectors `u_ρ = (φ̂(γ_ρ − τ_k))_k` of *on-line* zeros (this is what inertia
buys and no Fejér argument sees), simple because `m_ρ = 1` is what makes
`tr P₁ ≤ s₁` hold with the charge `3` rather than `4`.

**So: our simple-claim is licensed on its own terms.** The two source
ingredients that remain (Prop. 4.1's block structure; Lemma 2.2's sampling
identity) are `χ`-blind structural facts that assert nothing about
proportions, simplicity or `λ`. Neither carries the companion's `N/3`, and
neither would be damaged if the companion's account of the run were the whole
story. **The companion's report of an intermediate run state is therefore
irrelevant to our licence** — which is the disjunct the brief asked us to
decide between.

Two hygiene notes that follow, and are *not* corrections:

- Our article already presents the 2/3-simple as **our** result: the
  theorem is headed "family-averaged Theorem E" with the status note
  "claimed by this draft; not yet externally refereed", and the proof is
  inlined rather than cited. Nothing implies inheritance. (§7 D.3's
  "confirm the article states this as our own result" — confirmed, no edit.)
- It is *also* true, and worth stating plainly against the companion, that
  the source's own `ζ`/fixed-`χ` results (v1 Thm B/E; v2 Thm A(i)/B) are at
  the same `2/3` simple-and-on-line shape. Our statement is therefore the
  **family-averaged analogue** of theirs, not a strengthening of shape —
  the strengthening is the *cell* (fixed prime modulus, polylog window,
  averaged over `χ`), exactly as `sec:prior` says.
