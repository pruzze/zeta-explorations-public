# Landscape scan — the Anthropic Riemann result, five days on

**Scan date:** 2026-08-15 (announcement 2026-08-10, T+5 days).
**Question asked:** who is writing about the result, is anyone publicly attempting
the family/Dirichlet extension (our cell), what is the source paper's status.

**Headline for our project (read this first):** the source paper was **silently
revised on 2026-08-13**, retitled, restructured, and **Remark 7.2 — including
7.2(iii), the family remark our whole project is scoped against — was deleted
from the current version**. Details in §3. Nobody is working on our exact cell,
but one independent party publicly posted the same 11/12 observation and the same
open question on 2026-08-12, and has already written to the CLLR circle. Details
in §2, item C1.

---

## 0. Search coverage and its limits

Run: ~15 web searches, arXiv API (math.NT recent listing 60 entries; two keyword
queries; one title query), GitHub REST (repo search, code search, fork listing,
issue/PR listing on `anthropics/zeta-23-lean`, user-event listing), HN Algolia
API, direct fetches of the Anthropic post and of both paper PDFs.

**What I could not see, and should not be read as "nothing there":**

- **X/Twitter.** Effectively unsearchable from here. The only X artifact that
  surfaced is Anthropic's own announcement post (>5M views per secondary
  reporting). Expert reaction very plausibly lives there and is invisible to
  this scan.
- **leanprover.zulipchat.com.** Not indexed; `site:` search returns only
  user-uploaded PDFs, no thread content. There is almost certainly Lean-community
  discussion of `zeta-23-lean` that I cannot read. *This is the single largest
  blind spot for the formalization question.*
- **Mathstodon.** No usable search surface. No Tao post on the result surfaced
  through general web search; **absence of evidence only**.
- **Reddit r/math.** Search engines returned no r/math thread. Given a 279-point
  HN story and 5M views on X, an r/math thread near-certainly exists; I could not
  retrieve it.
- **MathOverflow.** Nothing surfaced. Not separately queried against MO's own
  search (web-search proxy only).
- **Private/unpublished work.** By construction invisible. A competitor working
  in a private repo or a local TeX file is exactly the scenario this scan cannot
  rule out, and it is the realistic one — our own project is that scenario.
- **Email/preprint circulation.** Invisible. See C1: at least one party has
  already emailed the CLLR authors, which I only learned because they logged it
  in a public repo.

---

## 1. Coverage and reaction

### 1a. Tone of the record: near-universal amplification, near-zero technical scrutiny

The coverage is broad and shallow. Sampled outlets — Forbes, TechSpot, Neowin,
TechTimes, Digg, Analytics Insight, plus a long tail of AI-newsletter sites
(MLQ, AI Weekly, explainx, kingy, LiveAIWire, XenoSpectrum, servola, techbooky,
winzheng, resultsense, theaiinsider) — all restate the same press-kit facts:
41.6% → 67.2%, 36 hours, 31M output tokens, 60 subagents, 2,400 shell commands,
650 discarded ideas, Lean formalization, "not a proof of RH".

- Anthropic, *Learning more about Claude's mathematical capabilities*, 2026-08-10
  (updated 2026-08-13) — https://www.anthropic.com/research/riemann-zeta
- Forbes, *Claude Just Broke A Math Record That Stood For 37 Years*, 2026-08-13 —
  https://www.forbes.com/sites/jonmarkman/2026/08/13/claude-just-broke-a-math-record-that-stood-for-37-years/
- TechTimes, 2026-08-12 —
  https://www.techtimes.com/articles/324173/20260812/claude-raises-riemann-zeta-zeros-672-two-papers-no-one-had-combined.htm
- TechSpot — https://www.techspot.com/news/113472-anthropic-claude-tried-solve-riemann-hypothesis-found-something.html

**No serious-mathematician blog post found.** Specifically checked and negative:

- **Peter Woit, *Not Even Wrong*** — most recent post (*Some Math/Physics Items*,
  https://www.math.columbia.edu/~woit/wordpress/?p=15307) covers ICM 2026,
  Costello, Laumon, Scholze, Millennium Prize lectures. Fetched in full: **no
  mention of Anthropic, Claude, AI, or the zeta result, in post or comments.**
- **Terence Tao** — nothing surfaced on blog or mathstodon. The only Tao/AI item
  that surfaced is his July 2026 ChatGPT/Jacobian-conjecture conversation, which
  is unrelated.
- **Scott Aaronson** — nothing surfaced.
- **Quanta** — **no article as of 2026-08-15.** Given Quanta's usual 2–6 week lag
  on results like this, an article is likely and would be the single biggest
  attention shock to the area.

### 1b. Hacker News: exactly one story, mildly deflationary

https://news.ycombinator.com/item?id=49247362 — 279 points, 177 comments,
posted 2026-08-10 17:41 UTC.

Substance is thin and the register is "credit allocation", not "is it correct":

> **rockmeamedee:** "there was an existing 2025 arxiv preprint that had a >66%
> proof assuming some weak condition, and this result removes that weak
> condition… humans had done most of the work"

> **solid_fuel:** "an LLM used existing insights to make a small improvement to
> the bounds of the Riemann Hypothesis by applying the existing insight to an
> existing theoretical approach."

> **evenhash:** "Being 'verified in Lean' doesn't magically solve the problem of
> hallucinations… it just shifts the work from reading the (natural language)
> proof… to reading the Lean code"

**Nobody on HN disputes the correctness of the mathematics.** Nobody mentions
Dirichlet L-functions, families, Remark 7.2, arXiv plans, or journal submission.

### 1c. The only substantive technical scrutiny is in the GitHub issue tracker

This is where the actual expert-adjacent reading is happening — 6 open issues on
`anthropics/zeta-23-lean` (157★, 21 forks as of scan).

- **Issue #7** (`wzhoucent`, 2026-08-12) —
  https://github.com/anthropics/zeta-23-lean/issues/7 — *"Potential minor error
  in Lemma 3.2's stated equality case"*. Gives an explicit counterexample
  (P = 2c·Π₁, Q = c·Π₂: LHS 4c²r + c²b vs RHS (7/4)c²r + c²b) and then closes it
  himself: *"The theorem itself does not seem to be affected (Lemma 3.2 and its
  application in Prop 4.4 use the eigenvalue-c/2 normalization correctly)."*
  **This is the only correctness challenge found anywhere, and it is a
  presentation nit, not a defect.** Still open, unanswered.
- **Issue #10** (`heyjerrybecker`, 2026-08-13) — numerical "ecological structure"
  observations on zero spacings, incl. three primitive Dirichlet L-functions.
  Self-described as multi-agent-Claude work. Not a proof program.
- **Issue #9** (`tracyphasespace`, 2026-08-12) — a downstream Lean project
  (`tracyphasespace/riemann-lean`) that abstracts the §5 prime side into an
  `EulerStiffness` interface, 88 kernel-checked theorems. Notes the interface is
  stable under finite Euler-factor deletion, so **every Dirichlet twist χ(n)Λ(n)
  inhabits it, any modulus, primitivity not needed**, with defect constant
  Σ_{p|q} log²p/(p−1). Comment thread contains a priority complaint from
  `mesito` (Mesut Ismail) about Davenport–Heilbronn negative-control prior art.
- **Issues #5/#6** (`slashbinslashnoname`, 2026-08-12) — **the family-side one.
  See §2 C1.** All authors' issues remain unanswered by Anthropic; the only
  Anthropic-side activity is `rfurman` (Ralph Furman, one of the two validating
  mathematicians) trimming the comparator dependency closure (PR #11,
  2026-08-15).

### 1d. Expert consensus, honestly stated

The formal validation chain is: two Anthropic mathematicians (Levent Alpöge,
Ralph Furman) + Brian Conrey and Dan Goldston reading "on short notice" + a
`sorry`-free Lean 4 development with a clean `#print axioms`. **No independent
public verdict from Conrey or Goldston has been published** — the Anthropic post
only thanks them for examining it. No mathematician has publicly disputed the
result. The honest characterization of the consensus is **"validated enough that
nobody is challenging it; absorbed by nobody yet"** — the community-review phase
has not started. The sharpest external summary is from an independent auditor
(see C1), who tags it `NEEDS_VERIFICATION` with the reasoning: *"Announced +
short expert reading + alleged formalization ≠ complete community absorption /
journal review."*

---

## 2. Competition — is anyone attempting the family/Dirichlet extension?

**Bottom line: nobody has published, formalized, or announced a family-averaged
result. One party has publicly identified the exact question. Zero arXiv
preprints in math.NT (Aug 10–13, 60 entries checked) reference the Anthropic
paper at all.**

### C1 — `slashbinslashnoname` / repo `rainman` — **COMPETES WITH OUR CELL (idea-level), currently dormant**

- Issue: https://github.com/anthropics/zeta-23-lean/issues/5 (2026-08-12 01:34 UTC)
- Repo: https://github.com/slashbinslashnoname/rainman (created 2026-08-11 22:31,
  **last push 2026-08-12 02:01 — nothing since**)
- Identity: "Slashbin", GitHub account since 2010, 122 repos, Bitcoin/Lightning
  developer, Réunion/Toulouse/Paris/London. **Not a number theorist.** Explicitly
  self-described as an AI-assisted exploration ("with Fable 5", French-language
  repo, "cimetière RH" = a graveyard of dead proof routes).

**This is the closest thing to a competitor found, and the overlap with our
Part II is close to exact.** From the issue:

> "Taking the same Fejér weight with the *family* form factor of
> Chandee–Lee–Liu–Radziwiłł … m₂(λ) = 1 + 1/(3λ²) for λ ∈ (1, 2) … so the
> simple-zeros certificate becomes 2 − m₂(λ) = 1 − 1/(3λ²), which equals 2/3 at
> λ = 1 (Montgomery) and 11/12 at λ = 2 — exactly the Özlük / CLLR constant."

> "**can the CLLR plateau be established unconditionally (e.g., via the
> asymptotic large sieve of Conrey–Iwaniec–Soundararajan, arXiv:1105.1176), even
> on (1, 1+η)?** Any such η would yield an unconditional family constant above
> 2/3 by your own Theorem E machinery, with 11/12 as the λ → 2 limit."

That is our H₂(λ) = 1 − 1/(3λ²) curve, our 11/12 target, and our Lemma-D-shaped
open problem, stated publicly on 2026-08-12. His repo logs it as crypt **B12**
and lists it as **priority #8** if he resumes:
*"Dé-GRH-iser le plateau CLLR sur (1,1+η) via grand crible asymptotique … LA
question ouverte isolée par la session."*

**What he has NOT got:** no zero side, no inertia port, no Gevrey taper, no
dispersion analysis, no Lean, no draft. His own framing is *"I claim no priority
— everything below is one line away from published work"* and the issue is worded
as a citation suggestion, not a research program. His crypt B11 tags the
1−1/(3λ²) curve as `folklore`, status PARTIELLE.

**Crucially for us, item #9 on his priority list:** *"Suivi des courriers
(Chandee et al. ; issue anthropics/zeta-23-lean)"* — **he has already written to
the CLLR authors** asking whether 1 − 1/(3λ²) is folklore or unwritten. That is
the same circle PLAN-HUMAN line 163 earmarks for our Part II note.

**Activity signal:** after 2026-08-12 02:01 he went back to Bitcoin work
(`be-BOP` reviews on 08-13, new repo `slashbot` on 08-14). Three days dormant on
the zeta track. Treat as an idea-level priority claim, not an execution threat —
but a *public, timestamped* one that our draft must now cite.

### C2 — `scottdhughes/hybrid-dirichlet-zero-proportions` — **ADJACENT (the neighbouring cell, already taken)**

- https://github.com/scottdhughes/hybrid-dirichlet-zero-proportions
- Created **2026-08-11 22:49 UTC — ~29 hours after the announcement.** Full Lean
  4 development + a complete LaTeX paper (2,059 lines) in that window. Single
  push, no activity since.

Scott D. Hughes closed **Remark 7.2(i)** — the *uniformity* joint, not the
*family average*. Main theorem: for every fixed 0 < θ < √(2/3) and ε > 0, one
threshold T₀(θ, ε) works simultaneously for all T ≥ T₀, all 2 ≤ q ≤ T^θ, and
**every** primitive χ mod q. From his own comparison section:

> "the present work closes the uniformity extension suggested in its Remark
> 7.2(i)."

> "Dickinson [2024] proves a genuine polynomial hybrid result, but its zero
> proportion is **averaged over primitive characters modulo q**. Conrey, Iwaniec,
> and Soundararajan [2013], and Sono [2025], likewise obtain **family averages**."

**He explicitly walls off the family-average case as somebody else's territory
and does not enter it.** Verdict: adjacent, not competing. But note the profile —
his other repos are Erdős #137/#18/#367/#647/#942 Lean packages, a Montgomery-RMT
artifact, quantum-hardware certificates. **This is a serial AI-assisted Lean
prover who turns a flagged open remark into a paper + formalization in ~30
hours.** He is the most plausible party to take our cell next if it becomes
visible to him. He has not touched 7.2(iii) as of the scan.

### C3 — `Volkopat/zeta-23-lean-cubic-bridge` (D. Patil) — **UNRELATED to our cell**

Fork adding a Schur–Horn step and a conditional cubic-weight certificate
N_d ≥ ((17−M₃)/18)·N, plus a third-moment barrier at bandwidth one. Pure ζ,
distinct zeros. Last push 2026-08-13. Notable only as evidence of how fast
credentialed-looking extension papers are appearing (ORCID in the byline,
compiled PDF, bibliography resolved against the arXiv API).

### C4 — `voshart/zeta-23-lean-dut` — **UNRELATED**

DUT-based strengthening of the ζ simple-zero constant to 67.27918%, conditional
on one finite verifier certificate. Last push 2026-08-13.

### C5 — `Cuuper22/RH` — **UNRELATED**

An "extension ladder" of conditional ζ rungs (0.679 … 0.9506), all currently with
uninstantiable premises by the repo's own admission (`no_principal14999` /
`no_principal19999` prove the required block structures are uninhabited). The
word "Family" in it is a Lean structure name, not a Dirichlet family.

### C6 — `teal-sea/zeta-lab` — **UNRELATED but the most active actor in the area**

https://github.com/teal-sea/zeta-lab — pushing continuously through 2026-08-15
(38 PRs). ξ′ global window optimality, ball-arithmetic enclosures, negative
controls, and — notably — publishing its own falsifications
(*"research: blind attack and withdrawal of blockpos-0.672529"*, today). Pure ζ
side. Worth watching as a fast, self-critical operator, not as a competitor.

### C7 — `tracyphasespace/riemann-lean` — **ADJACENT, prime side only**

See §1c issue #9. Its `EulerStiffness` interface covers all Dirichlet twists
χ(n)Λ(n), which is prime-side infrastructure our Part II could in principle
consume — but it supplies no zero-proportion conclusion and does not average over
characters.

### C8 — `bradleypmartin/weil-positivity-lab` — **ADJACENT, numerics only**

Numerical lab for Weil positivity on GL(1) L-functions (ζ and real primitive
Dirichlet). Created 2026-07-25, **last push 2026-08-01 — predates the
announcement and has not reacted to it.** Measurement, explicitly no proof claim.

### C9 — arXiv math.NT, 2026-08-10 → 2026-08-13 — **EMPTY**

All 60 most recent math.NT submissions listed and checked: **zero mention of
Anthropic, Claude, AI, critical-line proportions, Dirichlet L-function families,
Levinson, or Conrey.** A targeted "critical line" + "Dirichlet" query
(30 results, descending by date) likewise returns nothing post-announcement; its
newest relevant items all predate 2026-08-10:

- Conrey, Kwan, Lin, Turnage-Butterbaugh, *Critical Zeros and Unconditional Mean
  Value Theorems for twisted PGL(2) and PGL(3) L-functions*, 2026-07-01
  (arXiv:2607.00282) — ≥1/9 of zeros of twisted L-functions, asymptotic large
  sieve. **Adjacent and the most dangerous adjacency:** it is the CIS-ALS circle,
  with Conrey himself, already publishing on unconditional mean values for
  twisted families. If anyone credentialed takes our cell, it is this group.
- Swapnil Ray, *Levinson's theorem and its generalization for Dirichlet
  L-functions*, 2026-06-15 — >2/5 via mollifier. Adjacent; old technology.
- XinHang Ji, *Low-Lying Zeros on the Critical Line for Families of Dirichlet
  L-Functions*, 2026-06-05 — adjacent; short-interval lower bounds, not a
  proportion certificate.
- Akiva Groskin, *A finite Guinand–Weil dictionary and archimedean tail order for
  the truncated Weil quadratic form*, 2026-07-02 (arXiv:2607.02828) — same
  machinery as the Anthropic paper, arrived at independently ~5 weeks earlier.
  ζ only, no families, no proportion. **Unrelated to our cell but a reminder that
  the Weil-form-truncation idea was in the air.**

### C10 — Lean/mathlib community — **UNKNOWN**

`site:leanprover.zulipchat.com` returns nothing usable; Zulip is not indexed.
Indirect signal: 21 forks, 157 stars, 6 open issues, one Anthropic-side PR
(rfurman #11, 2026-08-15) tightening the comparator. No mathlib PR upstreaming
anything from `Zeta23` surfaced. **Assume there is Zulip discussion I cannot
see.**

---

## 3. Status of the source paper — the material change

### 3a. Not on arXiv. Still an Anthropic-hosted PDF only.

arXiv title query for *"zeros of the Riemann zeta function lie on the critical
line"* → **0 results**. No entry authored by "Claude" or Anthropic. No journal
submission announced anywhere. Anthropic's post makes no submission statement;
the only arXiv mention in it is that Claude *downloaded* 54 papers to check
novelty.

### 3b. **The paper was revised on 2026-08-13, and Remark 7.2 was deleted.**

The Anthropic post carries: *"Changelog: this post was updated on August 13,
2026, with an updated version of Claude's paper."* Secondary reporting describes
it as *"revised by Claude to provide a clearer proof and additional historical
context."*

The PDF URL changed:

| | URL | our copy |
|---|---|---|
| v1 (Aug 10) | `www-cdn.anthropic.com/564f962e60643842f5fcb4a17c9dbc8f608f1c37.pdf` | `claude-2026-more-than-two-thirds.pdf`, md5 `cd2e0737…` — **identical, still live** |
| v2 (Aug 13) | `www-cdn.anthropic.com/95c246936988e43127bc6b2ceb7077c1dad2d68e.pdf` | not in repo |

Differences that matter to us:

1. **Retitled** — *"More than two thirds of the zeros of the Riemann zeta
   function **are simple and on the critical line**"* (was *"…lie on the critical
   line"*).
2. **Restructured and shortened** — ~15 pp + appendix vs ~23 pp. Theorems A–E
   collapse to **Theorem A** (ζ, three parts) and **Theorem B** (*"Theorem A holds
   verbatim for L(s, χ) … for any fixed primitive Dirichlet character χ"*). The
   λ-parametrised statements are gone from the front matter.
3. **Remark 7.2 no longer exists.** v1 §7 had Remark 7.2 (Hybrid range and other
   degrees; heuristic) with parts (i) hybrid q ≤ T^ϑ, (ii) degree-m L-functions,
   (iii) **families** — and Remark 7.3 (ξ′). v2 §7 is: 7.1 Relation to prior work
   on the pair-correlation second moment; 7.2 Sharpness and limits of the method
   (incl. the bandwidth-one ceiling); 7.3 Conditional extensions (RH + third
   trace, cubic weight, 0.85082); **Remark 7.1 (Zeros of ξ′)**. The family
   remark, the degree-m heuristic, and the hybrid-range heuristic are all gone.

For reference, the deleted v1 text our project is scoped against:

> **Remark 7.2 (iii)** "For families (e.g. all χ mod q, q → ∞) both counts
> commute with averaging in the favourable direction (Lemma 3.2 is linear in tr
> and ‖·‖²_F), and orthogonality of characters restores Λ\* = 1 for the family
> average, as in [RS96]-type support computations; one expects an averaged form
> of Theorem E with proportion 2/3 for q → ∞ and T as small as a power of log q,
> but this requires a different (**Gevrey-class**) taper in Proposition 4.2 and is
> not carried out here."

4. **Still no Özlük / CLLR citation** in v2's bibliography (checked: Chandee
   appears only via [CCLM17]; no Özlük, no Chandee–Lee–Liu–Radziwiłł, no
   Conrey–Iwaniec–Soundararajan). Issue #5's citation request was **not** acted
   on in the Aug 13 revision — the issue is still open and unanswered.

### 3c. No errata, no corrections notice

No erratum page, no correction statement, no retraction of any constant. Issue #7
(Lemma 3.2 equality case) is unanswered, and the reporter's own reading is that
the theorem is unaffected. The revision was presented as clarity + history, not
as a fix.

### 3d. Consequences for us — action items

- **Our citation is now to a superseded version.** Every place the draft says
  "Remark 7.2(iii) of [Claude2026]" must pin the **v1 PDF by URL hash and date**
  ("v1 of 10 August 2026, `…564f962e…pdf`; the remark was removed in the revision
  of 13 August 2026"). Otherwise a referee opening the current PDF finds no such
  remark and the framing collapses.
- **Archive v1.** It is still served, but that is Anthropic's choice, not a
  guarantee. Our copy `claude-2026-more-than-two-thirds.pdf` is byte-identical to
  the live v1 (md5 verified today) — keep it, and record the md5 in the repo.
- **Fetch and read v2 properly.** Theorem numbering changed (E → B), §7 renumbered,
  and §7.2 now contains a sharper bandwidth-one ceiling discussion plus an
  explicit "one-line averaging over L step … carried out here, not in Lean".
  Anything in `family-theorem-draft.md` or `part2-inertia-port.md` that cites
  "Theorem E" needs a v1/v2 concordance note.
- **Slight upside:** with 7.2(iii) deleted, the family case is no longer a
  publicly flagged, easily-discoverable open problem attached to a viral paper.
  That *reduces* the discovery rate of our cell by casual extension-hunters. The
  offsetting risk is that a referee may read the deletion as the authors having
  reconsidered the heuristic — our draft should address the 7.2(iii) heuristic on
  its own merits, not lean on it as authority.

---

## 4. Assessment

### 4a. How much time do we plausibly have?

**Estimate: 3–8 weeks before a serious public attempt on the family-averaged
cell; possibly much less if Quanta publishes or if the CLLR authors reply to
Slashbin's email.**

The reasoning:

- **The empirical clock is brutal.** Hughes turned Remark 7.2(i) into a paper +
  full Lean development in **~29 hours**. Volkopat, voshart, Cuuper22 all shipped
  formalized extensions within 3 days. This is the new baseline: any *flagged,
  legible* extension of this paper gets taken within about a day.
- **But our cell has not been taken, and that is informative.** Five days, 21
  forks, dozens of AI-assisted extension attempts, and *nobody* has produced
  family-side machinery. The reason is visible in the work that did appear:
  everyone is optimizing constants on the ζ side or hardening the certificate.
  The family case requires (a) reading CLLR/Özlük, (b) noticing the plateau is
  GRH-conditional, (c) a different taper. That is a research program, not a
  30-hour extension — which is exactly why it survived five days of the fastest
  extension-mining the area has ever seen.
- **The 7.2(iii) deletion helps us.** The most legible pointer to our cell was
  removed from the current paper on Aug 13. New arrivals reading v2 will not see
  a family remark at all.
- **What compresses the clock:**
  1. **Slashbin's email to Chandee et al.** If any CLLR author answers with
     interest, the question lands in the hands of people who can execute it in
     weeks. This is the highest-probability accelerant and it already fired on
     Aug 11–12.
  2. **arXiv:2607.00282** (Conrey–Kwan–Lin–Turnage-Butterbaugh, ALS for twisted
     families, July 2026). Conrey read the Anthropic paper on short notice *and*
     has an active ALS-for-families program. The distance between those two facts
     is one conversation.
  3. **Quanta.** No article yet. When it lands, attention on the paper spikes and
     the extension-mining wave repeats with a larger population.
  4. **Hughes.** Having done 7.2(i), the natural next click is 7.2(iii). He
     works from the v1 remark list. Nothing stops him except that he apparently
     went quiet after Aug 11.
- **What buys us time:** the cell is hard, it needs a genuinely different taper,
  the flagging remark is now deleted, and both known idea-level claimants
  (Slashbin, and the ALS circle implicitly) are dormant or unaware.

**Practical read: we are ahead on execution but our idea-level priority is
already partially spent** — the 1 − 1/(3λ²) curve and the "de-GRH the CLLR
plateau via ALS" question are public since 2026-08-12 01:34 UTC. What is *not*
public anywhere is the zero-side inertia port to the family, the Gevrey-class
taper construction, the dispersion analysis, and the Lean-checked H₂. That is our
actual moat, and it is real.

### 4b. Does anything found change our outreach strategy?

**Yes, three changes.**

1. **The CLLR circle has already been contacted, by someone else, about our
   curve.** PLAN.md:163 / PLAN-HUMAN.md:36 contemplate sharing the Part II note
   with Radziwiłł/Chandee. Slashbin wrote to "Chandee et al." on ~2026-08-11/12
   asking whether 1 − 1/(3λ²) is folklore. **Send our note sooner rather than
   later, and open it by acknowledging his issue #5 explicitly** — arriving second
   with the same curve and no acknowledgement reads badly; arriving second with
   the curve *plus* the zero side, the taper, and the Lean reads as the serious
   version of a question they have already seen once. This is an argument for
   moving the CLLR outreach *up* the queue, not down.
2. **The Goldston/Suriajaya track gains urgency and a hook.** v2 §7.1 is now an
   extended, explicit comparison to [GS25, GS26] and [BGSTB24/25] — the revision
   *added* prior-work discussion of exactly their results. Our pending drafts to
   Goldston/Suriajaya (per MEMORY) can now reference the v2 §7.1 framing directly,
   which is a much stronger opening than the v1 text offered.
3. **Cite defensively.** Any note we send must (a) pin the v1 PDF hash/date for
   Remark 7.2(iii), (b) cite issue #5 as prior public statement of the 11/12
   interpolation and the de-GRH question, claiming only what is ours — the zero
   side, the taper, the dispersion argument, the formalization. Slashbin
   explicitly disclaims priority (*"I claim no priority"*), so a one-line
   acknowledgement costs us nothing and forecloses the whole dispute.

**Not changed:** the mathematical plan. Nothing found suggests the cell is closed,
already solved, or wrong. The one correctness challenge to the parent paper
(issue #7) is cosmetic and does not touch anything we depend on.

---

## 5. Watchlist

Re-check weekly; all cheap to poll:

| Target | Why | How |
|---|---|---|
| `slashbinslashnoname/rainman` | priority #8 = our cell; currently dormant | pushed_at |
| `scottdhughes/*` new repos | closed 7.2(i) in 29h; most likely next mover | user repo list |
| arXiv math.NT + "Dirichlet"/"critical line"/"large sieve" | the credentialed threat | daily listing |
| arXiv new by Chandee, Radziwiłł, Conrey, Kwan, Turnage-Butterbaugh, Sono, Dickinson | the ALS circle | author queries |
| `anthropics/zeta-23-lean` issues | where real scrutiny lives; #5 still unanswered | issue list |
| Anthropic post changelog + PDF hash | v3 could restore or further alter §7 | fetch + md5 |
| Quanta / Tao / Woit | attention shock | search |
| arXiv listing for the paper itself | if it is posted, citation norms change | title query |

## Addendum 15/8 evening: full zeta-23-lean tracker sweep (all 11 items)

Prompted by Fredrik. Beyond the previously covered #5/#7:

- **#9 (tracyphasespace, 12/8) — the most substantive item on the
  tracker:** a downstream Lean bridge project (88 kernel-checked
  theorems, CI-audited, pinned to v1.0) proving the source's §5
  prime side reads Λ only through a five-condition "EulerStiffness"
  interface — and that **every Dirichlet character twist χ(n)Λ(n)
  inhabits it** (any modulus, defect constant Σ_{p|q} log²p/(p−1)),
  with Davenport–Heilbronn as negative control. Explicitly claims
  NOTHING about the analytic side. Verdict: ADJACENT-COMPLEMENTARY,
  not competing — and potentially USEFUL to us (a formalized
  prime-side interface statement for character twists; see PLAN).
  Side note: a priority/citation request (M. Ismail, zenodo July
  2026) was filed against the bridge project and moved to its own
  tracker — a reminder that priority disputes are already occurring
  in this space.
- **#8 (12/8):** an "independent verification team" audits the
  PairCeiling development and requests a certificate file — serious
  external auditors are working through the source formalization.
- **#10 (13/8):** "ecological structure of zeta zeros" —
  computational structure claims (incl. a Dirichlet universality
  observation); data-driven but fringe-flavored; not competing.
- **#5:** still NO response from Anthropic (dormancy confirmed);
  #6 was its closed duplicate.
- **PR #11 (rfurman, 15/8, open):** comparator audit-surface
  trimming — the repo runs a formal audit-challenge infrastructure
  (leanprover/comparator); PRs #1–#3 (eeeasley) were maintenance +
  a "zeros of ξ′/bandwidth-one ceiling" content addition.

Net: the tracker confirms nobody is attempting the analytic family
extension; the ecosystem around the source is maturing fast
(auditors, bridges, challenges) — good news for the credibility of
the foundation we build on.
