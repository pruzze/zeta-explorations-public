# Hua–Yang v2 (arXiv:2608.16034v2) — first assessment, 25 Aug 2026

**Posted:** 24 August 2026, 05:49:35 UTC — 71 minutes after Yang's
email announcing it (04:38 UTC). They did exactly what they said they
would.

## The facts, verbatim from the arXiv record

**Height range (v2):** (log Q)^{1+η}/Q ≤ T ≤ Q^{A₀}, where Q = log q.
Written out: **(log log q)^{1+η}/log q ≤ T ≤ (log q)^{A₀}.**

**Family:** the q−2 nonprincipal characters modulo a prime q, summed
without weights, q → ∞ through odd primes. **Identical to ours.**

**Constants:** C_MT = 3/2 − (1/√2)cot(1/√2) = 0.672500703679…,
C_d = (1+C_MT)/2 = 0.836250351839… — **unchanged from v1.**

**Comments field:** "35 pages. Version 2 substantially extends the
height range … The proof now includes quantitative Gevrey localization
and a revised exterior-zero analysis; related references and exposition
have also been updated. The main constants are unchanged."

**Citations:** no mention of Prüzelius, of the Zenodo deposit, or of
any DOI, in the abstract or comments as fetched.

## What this means, stated plainly

**Their v2 range contains ours entirely.** Ours is
(log q)^{2+ε} ≤ T ≤ (log q)^A; theirs runs from (log log q)^{1+η}/log q
— which tends to ZERO — up to the same (log q)^{A₀} ceiling. Same
family, same statistic, and their constants are marginally better than
our headline (C_MT = 0.6725 > 2/3 = 0.6667; C_d = 0.8363 > 5/6 =
0.8333), matching exactly our own MT-variant figures.

**So: the polylogarithmic cell is no longer unoccupied, and our main
theorem is subsumed.** Our MT variant equals their constant on a
strictly smaller range.

## The one structural observation worth recording

Their new lower limit lies FAR BELOW our two-sided linear-D₀ wall
(T ≍ log q). That is not a contradiction of our wall — it is a
confirmation of the escape route our own Zone D reconnaissance
identified two nights ago: below the wall, envelope decay is dead and
the only available mechanism is zero-density deletion of exceptional
characters. They have that machinery (their §3, at |t| ≤ 1 in v1) and
have now carried it upward. VERDICT-V2's structural statement — that
premise (2), the blind strip charge, is the door — is exactly what
they walked through.

We predicted the door. They went through it first.

## Priority ledger (facts, not claims)

- 17 Aug 03:01 UTC — their v1. Mesoscopic only; contains no polylog
  statement (verified in `hua-yang-assessment.md` §1, deep read).
- 17 Aug ~15:30 UTC — our first Zenodo deposit, carrying the polylog
  theorem.
- 19 Aug 20:37 UTC — our letter telling them the polylog cell had been
  carried out, with the DOI.
- 23 Aug ~20:25 UTC — our second letter, describing the height-axis
  findings (deposited hours earlier).
- 24 Aug 04:38 UTC — Yang: our observation prompted them to re-examine
  their range; a revision is ready; they will post first and compare
  after.
- 24 Aug 05:49 UTC — v2 posted, range extended to include our cell.
- 24 Aug ~10:15 UTC — our reply, conceding the order and recording our
  dates.

## Status

This is a first reading of the abstract and comments only. The full
35-page v2 has NOT been read. Before any conclusion or any further
correspondence: read it properly, exactly as we did with v1 — including
whether the extension is sound, and what "quantitative Gevrey
localization" means in their hands.

---

# Deep read of the full v2 (25 Aug 2026)

**Read:** `external-review/hua-yang-2608.16034v2.pdf`, all 35 pages,
md5 `629f734753bfcdf840ddab3625e31dcd`. Same adversarial-but-fair
protocol as the v1 read (hua-yang-assessment.md). New title: *"Simple
and distinct zeros in a prime-modulus Dirichlet family from
near-microscopic to polylogarithmic heights."* Calibration inputs:
our v1 assessment, VERDICT-V2 (the two-sided wall), ZONE-D-RECON +
VERDICT-ZONE-D (deletion at intermediate heights, J1 resolution),
letters/ (what we actually told them, and when).

**One-line verdict.** The extension is real and, as far as this read
can determine, sound. It is built entirely out of upgraded v1
components — no ingredient of ours appears in the proof. It walks
through exactly the door our wall theory predicted (premise (2),
zero-density deletion), and its lower endpoint sits exactly where our
telescoped wall says such a method must stop.

## 1. HOW the range was extended — the mechanism, precisely

Setup: Q = log q, H = TQ (the normalized window length; the window
holds ≍ H/2π mean spacings), L = λQ, X = q^λ, J = [(1+θ)T, (2−θ)T].
Range: (log Q)^{1+η}/Q ≤ T ≤ Q^{A0}, equivalently **H ≥ (log Q)^{1+η}**
with the same polylog ceiling. All auxiliary data (η, A0, λ, θ, ψ)
fixed before q → ∞; T may vary within the range; every o(1) claimed
uniform in T. Three changes carry the whole extension:

**(a) Denominator: Selberg's family-averaged argument bound replaces
Hiary–Zhao's |t| ≤ 1 constant.** v1 counted via HZ's explicit
|avg S(t,χ)| < 1075 at |t| ≤ 1. v2 uses Selberg's Theorem 8 (1946),
"in the form recalled by Hiary–Zhao": |1/(q−2) Σ_χ S(t,χ)| ≪_ε 1 for
|t| ≤ q^{1/4−ε}, constant independent of q and t (their (3.3)).
Summing the argument-principle identity (3.2) over the family at
endpoint-safe shifted heights (Lemma 3.2, kept from v1) gives

  N_q = qTQ/2π · {1 + O(log(T+2)/Q) + O(1/(TQ))}   (their (3.4)).

Both relative errors vanish uniformly: log(T+2)/Q ≪_{A0} log Q/Q at
the ceiling, and 1/(TQ) ≤ (log Q)^{−1−η} at the floor. This answers
our J3 question (range of Selberg's averaged |S|): q^{1/4−ε},
qualitative constant, and it is the device that lets the count
survive down to physical heights far below 1 — the per-character
counting error O(Q) that pins T → ∞ in our (and BMOR's) route is
replaced by an O(1) *family-averaged* error per endpoint, total O(q),
relative O(1/H).

**(b) The strip factor: v1's graded-shell deletion, unchanged,
exploited at all heights.** Lemma 3.4 is verbatim v1: δ0 = 24 log Q/Q;
χ is bad iff some zero has |δ| ≥ δ0 and |γ| ≤ q^{|δ|/24}; shells
δ_j = δ0 + j/Q with HZ Theorem 2 at ε = 1/5, κ = 1/12 give
|B_q| ≪ q/Q². The structural point (present in v1, load-bearing only
now): the badness test is graded in δ with protection height
q^{|δ|/24}, so goodness yields the *height-unbounded* pointwise cap

  every zero of a good χ has  e^{L|δ|} < max(Q^{24λ}, |γ|^{24λ}),

i.e. the blind strip charge e^{L/2} = q^{λ/2} of a Paley–Wiener tail
is replaced, for good characters, by a charge polynomial in the
height and in log q. This is "what plays the role of the strip
factor" at growing height. HZ hypothesis check (done line by line):
witness heights are automatically ≤ q^{1/48} < q^{1/20} = q^{1/4−ε}
(since |δ| < 1/2), σ ≥ 1/2 + 15/(2Q), t2−t1 ≥ 20.76/Q — all inside
Theorem 2's stated ranges, independently of T. The deletion is
T-independent; its cost in the assembly is d|B_q|/N_q ≪
(TQ)(q/Q²)/(qTQ) = Q^{−2}, also T-independent.

**(c) The tail margin: quantitative Gevrey localization with the
order locked to the floor.** The window class is now Gevrey:
ψ ∈ G^s_c((−1/2,1/2)) with **s = 1 + η/2** — the Gevrey order is a
function of the claimed floor exponent. Lemma 9.1 (new): m
integrations by parts with ||ψ^(m)||_∞ ≤ C0 R0^m (m!)^s and the
optimal m ≈ (L|r−τ|)^{1/s} give, for the sampled vector u(z) over the
d ≍ H lattice centres,

  ||u(r−iδ)||² ≤ C L² e^{L|δ|} exp[−c(L dist(r,J))^{1/s}].

The tail margin at growing height is the θ-buffer of the certificate
window: any exterior ordinate γ ∉ I has dist(γ,J) ≥ θT, hence scaled
distance L·θT = λθH, hence suppression exp(−c(λθH)^{1/s}). Prop 9.2
then removes the exterior zeros of every good character in trace norm
at total normalized cost O(Q^{−B}) for every fixed B, via a four-way
local–remote × near-line/far-line split:

- local (|γ| ≤ 4T+1) near-line: count ≪ (T+1)Q (BMOR unit windows),
  charge ≤ Q^{24λ}, suppression exp(−cH^α), α = 1/s;
- local far-line: goodness gives charge ≤ (4T+1)^{24λ}, same
  suppression;
- remote (|γ| > 4T+1): dist ≥ c_θ|γ|, so the scaled distance is
  ≥ cLn ≍ Qn and the sums (9.2.7)–(9.2.8) start at exp(−cQ^α),
  which annihilates every polynomial in Q and in the shell index;
  far-line remote uses the graded cap |γ|^{24λ} against
  exp(−c(Qn)^α).

The interlock that defines the floor: H^α ≥ (log Q)^{(1+η)/(1+η/2)}
= (log Q)^β with **β = 2(1+η)/(2+η) > 1 strictly iff η > 0**, so
exp(−cH^α) beats every fixed power of Q (whose logarithm is only
≍ log Q). This is the entire reason the floor reads (log Q)^{1+η}/Q
and the Gevrey order reads 1 + η/2: they are two faces of one
inequality. Section 12 states the endpoint limitation honestly: at
TQ ≍ 1 the O(q) averaged-argument errors are no longer little-oh,
d ≍ 1, the suppression is a constant, and "choosing any fixed Gevrey
order s > 1 or increasing the number of integrations by parts does
not repair it."

**What did NOT change:** the Gabor compression (§5), the four
congruence classes and the height-independent reciprocal-class bound
(7.9)–(7.10) (as our v1 read noted, that bound never depended on the
window being short — it now serves unchanged at all heights), the
rank–trace certificate (§8, verbatim), the variational layer (§11,
same extremizer cos(√2 λs), optimality proof retained), the
fixed-λ-then-sup endgame. New in §11 only: an explicit Gevrey
approximation of the optimizer (Faà di Bruno cutoffs ζ_n,
ψ_n = (v*_λ)^{1/2}ζ_n), needed because the test class is now Gevrey;
it works because cos(√2λs) > 0 on the closed interval and analytic
functions sit inside every G^s, s > 1. So restricting to Gevrey
windows costs nothing in the constant.

## 2. Does the extension hold? Per-step verdicts

Checked hostilely, computations re-done at the level of the v1 read.
"CONFIRMED" = re-derived or verified line by line in this read;
external inputs flagged separately.

| step | content | verdict |
|---|---|---|
| Denominator (3.2)–(3.4) | family argument sum O(q) per endpoint via Selberg-recall; gamma integral O(qT log(T+2)); relative errors log(T+2)/Q + 1/H | **CONFIRMED** (uniformity in T explicit and correct) |
| Selberg Theorem 8 recall (3.3) | avg S ≪_ε 1 for \|t\| ≤ q^{1/4−ε} | **EXTERNAL INPUT, not re-verified at source** in this read; classical provenance (Selberg 1946 [14]) and HZ's recall (quoted already in their v1) make it highly plausible; the one new load-bearing import of v2. Follow-up: fetch HZ v2 and check the recalled form and range |
| Deletion Lemma 3.4 | identical to v1 (verified 19 Aug); HZ Thm 2 hypotheses re-checked; witness heights ≤ q^{1/48} inside range for all T | **CONFIRMED** (q0(κ) still ineffective — inherited, acknowledged) |
| First moment (Prop 5.2, 6.1) | finite-centre error O(q) via polynomial envelopes; archimedean remainder rel. O(log Q/Q); principal subtraction rel. O(q^{λ/2−1}) | **CONFIRMED** |
| Second moment (Prop 5.4, 7.2) | all error sources O(qQ²) raw = O(q) after a²L² normalization = rel. O(1/H); diagonal PNT → (L³/2)J(v); reciprocal classes O_λ(qL²) by (7.9)–(7.10) | **CONFIRMED** — and note this is precisely the M-currency accounting of our J1 resolution (R-a), now demonstrated in print at every height: the reciprocal class is O(1) per character in certificate units, binding only through H → ∞ |
| Rank–trace (§8) | verbatim v1 (verified then; our Lean W5 proves the analogous inequality) | **CONFIRMED** |
| Gevrey sampled-vector bound (Lemma 9.1) | integration-by-parts optimization m ≈ (L·dist)^{1/s}; lattice sum absorbs polynomial | **CONFIRMED** (re-derived, including the concavity split of the lattice sum) |
| Exterior tail (Prop 9.2) | four-piece split; (9.2.2) dist ≥ θT checked; charge caps from goodness checked; β > 1 interlock checked; Siegel zeros covered (real zero is either bad or near-line local) | **CONFIRMED** |
| Assembly (§10) | deletion cost Q^{−2} T-independent; bad characters bounded ONLY by the universal eigenvalue cap 4d — no per-character matrix bound ever needed (this was our J2 worry; discharged); trace-norm transfer rel. O(Q^{−B}/H), O(Q^{−B}/√H), O(Q^{−2B}/H) | **CONFIRMED** |
| Variational + Gevrey approximation (§11) | optimality proof as v1; ψ_n construction sound; a, b, J converge | **CONFIRMED** |
| Uniformity (§12 table) | every entry re-derived against the proofs; all are functions of Q, H only, vanishing under H ≥ (log Q)^{1+η}, T ≤ Q^{A0} | **CONFIRMED** |

**Overall: the extension holds.** Confidence HIGH on architecture and
internal arithmetic; MEDIUM-HIGH on the whole, pending only the
source check on the Selberg recall (the single new external import)
— its failure mode is implausible, and even a restriction of (3.3)
to, say, |t| ≤ q^{1/8} would leave the theorem intact with ε
adjusted. No gap and no error found. The same honest caveats as v1:
all rates are unquantified o(1)'s (they say so), and thresholds
inherit HZ's uncomputed q0(κ).

## 3. Our wall versus their extension

VERDICT-V2's lower-bound argument rests on three premises: (1)
pointwise suppression at adversarial zero positions; (2) the blind
strip charge e^{L/2}; (3) the Paley–Wiener window class (compact
support; plateau and O(1)-width ramps in the article's class).

**They abandon premise (2), exactly as predicted.** The graded
deletion caps the strip charge at Q^{24λ} ∨ |γ|^{24λ} for good
characters; the adversarial off-line zero near the window is no
longer in the family. This is the escape route named in VERDICT-V2's
referee statement ("zero-density deletion, the Hua–Yang §3
mechanism") and mapped in ZONE-D-RECON §4. Premises (1) and (3) are
kept: the suppression is still pointwise (Gevrey decay), the windows
are still compactly supported.

**The telescoped wall predicts their floor — once instantiated
correctly.** Our recon's sliver claim ("1 ≪ T ≲ log log q closed to
this method class") was computed for windows with O(1)-width ramps,
where the Poisson–Nevanlinna budget is π(2w+1)+3 = O(1) and the
physical buffer must be D0 ≳ log log q. Their windows are scaled
Gevrey bumps, ramp width ≍ L — the budget becomes ≍ L, and our own
lower-bound formula D0 ≥ c′ log log q / (8π(2w+1)+24) evaluated at
w ≍ L gives D0 ≳ log log q / log q **physical** — which is their
floor, to the exponent. In normalized units the invariant statement
survives intact: the suppression-times-charge inequality forces
scaled buffer ≳ log log q, i.e. **H ≳ log log q is the true
telescoped wall**, and their H ≥ (log log q)^{1+η} sits just above
it. So: not a refutation of the wall — a quantitative confirmation,
plus a correction of our instantiation (the sliver 1 ≪ T ≲ log log q
was an artifact of the fixed-ramp window class, not of the method
class).

**The residue is premise (3)'s ghost, and they name it.** Compact
support forces Gevrey order s > 1 (Denjoy–Carleman: G^1 = analytic
admits no bump functions), hence decay no better than
exp(−c t^{1/s}), hence a floor H ≥ (log log q)^{s+} — their η in the
floor and their s = 1+η/2 are locked together by exactly this. Two
consequences worth recording: (i) their floor is NOT optimal within
their own method — a Beurling/Ingham-type window with log-integral-
finite decay exp(−ct/(log t)²) would push the floor toward
H ≍ log log q · (log log log q)², our telescoped wall's edge; (ii)
the endpoint H ≍ 1 (the fixed-normalized-window scale, "O(1) mean
spacings") remains genuinely open and their §12 says so in almost
our wall's vocabulary: reaching it "would require a genuinely
finite-normalized-window certificate and a sharper family counting
input." The wall as an obstruction statement is untouched by v2 and
now has empirical bite: it explains, from first principles, exactly
where their range stops.

## 4. Relation to our manuscript and letters, stated precisely

Sorted per the three-bucket test.

**(a) Plainly already in v1** (verified against our 19 Aug
assessment): the Gabor compression, rank–trace certificate,
variational layer; the graded-shell deletion Lemma 3.4 *including*
the height-dependent protection grading; the reciprocal-class
treatment (7.9)–(7.10); the endpoint-safe extraction; the
complex-sampling trace-norm tail architecture of §9 (v1 had it at
|t| ≤ 1 with qualitative Fourier decay); the order-of-limits
discipline and error-scale table.

**(b) Derivable by any competent team from their own v1 once told
the height axis matters:** the Selberg-averaged denominator (HZ's
recall of Selberg's wider range was already quoted in their v1 —
p. 6 — as our recon's J3 noted); the quantitative Gevrey upgrade of
their own §9 decay (standard integration-by-parts technology); the
local–remote split; the uniform-in-T bookkeeping. Everything in v2
falls in (a) or (b).

**(c) No v1 antecedent AND matching our letters specifically:
nothing found.** The specific contents of our letters do not appear:
no wall or obstruction statement, no Ingham/plateau windows, no
Lemma-4.4-style weights, no Proposition W1, no flat-deletion-level
construction, no additive D0 buffer. Their buffer is the
θ-proportional margin they already had; their deletion is v1's. The
timeline is consistent with Yang's independence claim: letter 2
(height-axis findings, deletion-shells posed as a joint question)
went out 23 Aug 20:25 UTC; a finished, internally consistent 35-page
revision was announced 04:38 and posted 05:49 the next morning —
that mathematics predates letter 2. What our correspondence
demonstrably contributed is what they acknowledge in print: letter 1
(19 Aug) told them the polylog cell had been carried out (DOI
included) and pointed to Alpoge–Furman; "his questions about the
height range prompted the authors to re-examine the uniformity of
their argument." The prompt was ours; the mathematics is theirs.
There is no grievance to manufacture here, and none is warranted:
this is a fast, honest extension of their own machinery.

One unavoidable caveat, recorded without weight: we cannot *prove*
letter 2 influenced nothing in the final hours before posting; but
every device in v2 has a v1 pedigree, and nothing in v2 resembles
letter 2's specific content. ZONE-D-RECON was never shared.

## 5. What remains ours

| item | independent of v2? | standing value |
|---|---|---|
| Main theorem (2/3, 5/6 at (log q)^{2+ε} ≤ T ≤ (log q)^A; MT variant 0.6725/0.8363) | statement now subsumed (their range contains ours; constants equal our MT variant) | as a THEOREM: superseded. As a PROOF: an independent second route (plateau windows + envelope decay + Lemma 4.4 weights; no deletion, no Selberg average) — corroborating value, and the substrate the Lean formalization certifies. Priority record: our deposit (17 Aug) carried the polylog cell seven days before their v2; their v2 is first to the full range |
| Lean formalization (ZetaGap) | fully independent | intact, arguably increased: it can certify the shared certificate layer for BOTH proofs; nobody else has the family theorem in Lean |
| Two-sided wall (VERDICT-V2) + telescoped version | fully independent — v2 contains no obstruction result, only an honest limitation paragraph | REAL and now empirically confirmed: it predicts their floor (with w ≍ L ramps) and explains the residual (log log q)^{1+} via Denjoy–Carleman. Candidate for a short obstruction-theorem paper or a section of ours; needs the O3 audit and the w ≍ L instantiation written out |
| Proposition W1 (explicit (8+6√2)Q bound) | independent; unused by them (CS suffices for their route) | modest standalone value; keep |
| Part II strip-conditional theorem | different hypothesis class; untouched | unchanged |
| J1 currency finding | internal to our bookkeeping; v2's uniform M-currency accounting publicly demonstrates the (R-a) direction | repair value for our article (A8 over-charge, Table 2 recompute) — not publication novelty |
| Height-axis map, explicit-constants culture, audit trail | ours | the map's Zone D verdict needs one correction (sliver artifact, §3 above) |

## 6. Citations — findings

1. **Our deposit IS cited**, in the introduction body (p. 2): "After
   the first version of the present paper appeared, Fredrik
   Prüzelius drew our attention to [17] and communicated a
   contemporaneous manuscript on the polylogarithmic-height regime,
   archived at https://doi.org/10.5281/zenodo.21980224. That
   communication prompted us to re-examine the height dependence of
   our argument." The concept DOI is correct and resolves to the
   latest version. It is NOT a numbered bibliography entry
   (references are [1]–[25]; we are not among them).
2. **Acknowledgements** (p. 33): "The authors thank Fredrik
   Prüzelius for drawing their attention to the Alpöge–Furman
   preprint and for communicating his related manuscript. His
   questions about the height range prompted the authors to
   re-examine the uniformity of their argument." Accurate and
   courteous.
3. **Alpöge–Furman is now cited** as [17] (arXiv:2608.13637v2, 19
   Aug 2026) with the Lean repo URL — our first letter's suggestion,
   adopted. Attribution chain in the intro: compression/inertia/
   rank–trace to the Anthropic manuscript [19]; AF "subsequently gave
   a verified account... together with a Lean 4 formalization."
4. **The delicate point:** the polylog *sketch* is attributed to the
   Anthropic manuscripts ("An earlier manuscript had sketched a
   possible character-family extension at polylogarithmic heights
   without carrying it out [18, 20]"), and our deposit is described
   only as "a contemporaneous manuscript on the polylogarithmic-
   height regime" — no verb says the deposit *proves* the polylog
   case for the same family with the same constants, which it does.
   A reader who does not follow the DOI will conclude v2 is the
   first proof at any polylogarithmic height. The dated record says
   otherwise for the cell (log q)^{2+ε} ≤ T ≤ (log q)^A. A factual
   characterization ("which establishes the range (log q)^{2+ε} ≤ T ≤
   (log q)^A for the same family") and a numbered reference would be
   the normal convention.
5. Still no AI-assistance disclosure; Declarations now list funding
   and data availability only (v1's "no computer-assisted proof"
   code declaration was dropped). New related-work citations added
   ([7], [9], [15], [16], [21]–[25]), including Dickinson [9] —
   the reference our recon checked and found inapplicable; they
   cite it as related work only, consistent with our reading.

## 7. Consequences for us (action-shaped, for PLAN/PLAN-HUMAN)

- The article's comparison section and Table 3 row must be rewritten
  for v2 (the v1 row and the regime-disjointness paragraph are
  obsolete); frame: independent contemporaneous proof of the polylog
  cell (deposit 17 Aug), subsumed in range by their 24 Aug v2,
  distinct method (envelope vs deletion), Lean arm unique to us.
- The wall material is now our sharpest publishable asset: it
  predicts their floor and names the remaining obstruction. O3
  audit + the w ≍ L instantiation should be prioritized if any
  wall publication is contemplated.
- MAP.md's Zone D sliver claim needs the correction of §3 above.
- Follow-up verification item: fetch HZ arXiv:2512.14907v2 and
  verify the Selberg Theorem 8 recall ((3.3) here), the one
  external input of v2 this read could not check at source.
- The J1-repair items for our own article (A8 over-charge, Table 2)
  are unaffected by v2 and still queued.

*House rule note: this section is a READ of an external paper —
assessment, not citable candidate mathematics of ours. The wall
instantiation at w ≍ L in §3 is new derivation-level content and
must pass hostile verification before any external use.*

---

## Their reply to the referee notes (25 Aug 07:50 UTC)

Yang's response, paraphrased (private mail is not quoted here, per the
23 Aug redaction rule):

- The reading is described as exceptionally careful and the detail as
  extremely useful, singling out the independent checks of §§3, 7, 9,
  12 and the source-level verification of the Selberg and Hiary–Zhao
  inputs.
- **All five editorial points are accepted**, with the terminology
  clarification and the ineffectivity statement named specifically.
- The Denjoy–Carleman improvement is called especially interesting;
  they judge that exp(−cD/log²(2+D)) addresses exactly the remaining
  loss at their lower endpoint and, if the estimates close as
  indicated, would give a genuinely sharper theorem.
- **They ask for the complete details**: the cutoff construction, the
  Fourier–Laplace estimate, and the modified proof of Proposition 9.2.
  They want to check it independently before deciding how to
  incorporate it.
- **On provenance they moved first**: they state that since this would
  be a substantive strengthening originating from our observation,
  they want any eventual revision to reflect the mathematical
  contribution and provenance appropriately. We asked for nothing;
  the initiative is theirs and stays theirs.
- On the wall: they agree it suggests H = O(1) is not another
  quantitative refinement of the present localization argument but
  likely needs a genuinely different certificate/localization
  mechanism.

**Consequence.** We now owe a self-contained technical note. The
internal material (TAIL-REWRITE §4, the referee notes' Part B,
HeightAxis.lean) is working documentation, not something to hand a
colleague. What goes out must be: their notation, every constant
computed, the Fourier–Laplace estimate derived rather than asserted,
and the modified Prop 9.2 written so they can verify it line by line —
and hostilely verified before sending. Having promised an improvement,
delivering one that does not close would be worse than never
mentioning it.
