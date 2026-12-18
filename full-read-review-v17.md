# Full-read referee report — `latex/family-theorem.tex`, Version 1.7-draft (29 pp.)

**Mode:** cold single-pass read of the whole document as a document, hunting for
patch interaction. Line numbers refer to the `.tex` source.
**Numbering convention used below** (as LaTeX will render it, given
`\newtheorem{theorem}{Theorem}[section]` with `lemma`/`corollary` sharing the
counter): §3 → Lemma 3.1 `lem:blocks`, 3.2 `lem:ranktrace`, 3.3 `lem:gevrey`,
3.4 `lem:tail`, Corollary 3.5 `cor:tail`; §4 → Lemma 4.1 `lem:trace`,
4.2 `lem:chars`, 4.3 `lem:diag`, 4.4 `lem:offdiag`; §10 → Theorem 10.1
`thm:strip`; §11 → Lemma 11.1 `lem:D`.

---

## Severity summary

| | count |
|---|---|
| CRITICAL | 2 |
| MAJOR | 9 |
| MINOR | 19 |
| NIT | 15 |

---

## CRITICAL

### C1. The document gives two contradictory verdicts on whether the argument is circular, and the Declared-Gaps section reports only one of them.

§6, step (R5), lines 1417–1422:

> "The dependency chain is strictly one-directional — source (5.10) → weight
> extraction (this step) → Lemma~\ref{lem:offdiag}'s counting — and no output of
> Lemma~\ref{lem:offdiag} feeds back into the weight extraction; **together with
> Appendix~B's decoupling of (R2), no cyclic dependency remains in the
> reduction.**"

Appendix B.5, lines 2066–2072:

> "First, Lemma~F removes (R2) from the cycle; it does *not* by itself prove that
> the pair Lemma~\ref{lem:offdiag} ↔ (R5) is well-founded — that pair is now a
> leaf consumed only by the assembly of Section~\ref{sec:assembly}, and **whether
> *that* pairing is itself circular is a separate question.**"

These are flatly incompatible: (R5) asserts the exact proposition B.5 declares
undecided, and neither passage cross-references the other. Then §7, lines
1441–1448:

> "**One analytic proof step remains open, and we state it as such** … the
> verification that the source paper's Lemma~5.4 accepts the function-valued
> majorant … **This is Part~I's only self-declared remaining analytic gap.**"

So the gaps section adopts (R5)'s optimistic verdict and never mentions B.5's
open question at all. A referee who reads §6 and §7 believes circularity is
settled; one who reads Appendix B discovers it is not. Whichever is true, the
document must say one thing. This is the single most damaging finding, because
freedom from circularity is precisely what the whole R2-decoupling patch was
introduced to establish, and the abstract's "the prime side is complete modulo
one explicitly declared … step" (lines 55–57) inherits the optimistic reading.

*Fix:* either (a) promote B.5's second honesty point to §7 and to the status
note, and soften (R5) to "no cyclic dependency remains *through (R2)*"; or (b)
if (R5)'s one-directionality argument is genuinely complete, delete B.5's
"separate question" sentence and say so there.

### C2. The scope restriction added to Lemma 4.4 (and the hypothesis of Lemma F) excludes exactly the regime Part II's Theorem 10.1 says it is running in — and no section declares this.

Lemma 4.4, lines 1117–1129:

> "*Scope of the uniformity claim.* The bound is asserted only in the regime
> Theorem~1.1 uses, namely $X < q/2$ … Uniformity over the wider range $T \ge 1$
> — in particular over the regime $X \ge q$, in which all four classes are live —
> is *not* claimed here. … in it Lemma~F, whose hypothesis is $X < q/2$ … does
> not apply, so the weight certification would have to be redone before any such
> uniformity could be asserted."

Lemma F, line 1832: "Let $q \ge 5$ be prime and let $2 \le X < q/2$."

Now §10, lines 1590–1592:

> "*Proof architecture and status* … : **the zero side is
> Section~\ref{sec:reduction}'s machinery at bandwidth $\lambda$ (complete;
> Lean-checked at the corners)**"

Section 6 (`sec:reduction`) *is* the (R1)–(R6) reduction, whose (R2) rests on
Lemma F ($X<q/2$) and whose (R5) feeds Lemma 4.4 ($X<q/2$). At bandwidth
$\lambda \in (1,2)$ with $X = Q^\lambda$ the condition $X<q/2$ fails by a power
of the conductor — this is not a marginal violation, it is the maximal one, and
it is the very case Lemma 4.4 says "would have to be redone." §9 makes the same
move (lines 1521–1524: "At bandwidth $\lambda \in (1,2)$ … the certificate of
Lemma~\ref{lem:ranktrace} evaluates in closed form"), and §11 line 1591 is
echoed by the abstract's "A closing section states the Part~II program."

Two readings are possible and the document picks neither:

* If "the zero side" means only Lemma 3.1 + Lemma 3.2 + the tail (all of which
  *are* bandwidth-agnostic), then §10 must say so, because "Section 6's
  machinery" names the wrong section — §6 is not the zero side, it is the
  averaged second moment.
* If it means §6 literally, then Theorem 10.1 is asserted on machinery whose own
  scope note excludes it, and §7 is wrong that Part I's Lemma-5.4 matching is
  the only open analytic item — there is a second, in Part II, undeclared.

Note also that Part II is a *different family* (conductor-averaged primitive
characters, CLLR normalization) in which the congruence classes $m \equiv \pm n
\pmod q$ are not even the right objects, so a straight transplant of §6 cannot
be what is meant. The sentence as written will read to an expert as a scope
violation the authors did not notice.

*Fix:* state explicitly in §10 which numbered pieces of §3/§6 are imported and
under which bandwidth hypotheses, and add the Part II weight-certification item
to §7.

---

## MAJOR

### M1. §5's justification of the $o(1)$ is false, and Lemma 4.4 says so 150 lines earlier.

§5, lines 1281–1285:

> "choosing $\lambda(q) = 1 - 1/\log\log q$ makes **every congruence error factor
> $q^{(\lambda-1)/2} = \exp(-\log q/(2\log\log q))$ decay faster than any power of
> $\log q$**"

Lemma 4.4, lines 1130–1139:

> "Quantitatively, the $(\log qX)^3$-term is $o(Tl)$ at rate
> $O((\log q)^{-\varepsilon_0})$ relative to the budget … — an explicit rate in
> place of the bare $o(\cdot)$; **it is the slowest-decaying error in the
> assembly**"

The standalone $(\log qX)^3$ term carries no $q^{(\lambda-1)/2}$ factor at all.
It decays only like $(\log q)^{-\varepsilon_0}$, i.e. *slower* than some powers
of $\log q$, and §1's own error display (lines 249–253) correctly records it as
$8\pi/(\log q)^{\varepsilon_0}$ — the dominant error for all accessible $q$.
So §1 and Lemma 4.4 agree with each other and §5 contradicts both. This is a
textbook patch interaction: the rate patch landed in §1 and §4 and the older §5
sentence was never revisited.

Compounding it, the uniformity table row (lines 1315–1317):

> "off-diagonal $m \equiv \pm n$ & $o(T\ell)$ & each class carries
> $q^{(\lambda-1)/2} = e^{-\log q/(2\log\log q)}$, beating every $\log$-power"

justifies by a decay factor a set of classes that Lemma 4.4 proves **empty** in
the theorem's own regime (lines 1120–1121, 1253–1254). The table is defending
the wrong thing.

The theorem survives (A8 carries the correct $8\pi(\log q)^{-\varepsilon_0}$),
but the assembly's stated reason is wrong and a referee will read it as the
authors not knowing which error dominates.

### M2. Lemma 3.2's statement is false as written; only the $\widehat A_\chi$ form is proved.

Statement, lines 513–517:

> "Per character, $s_1(\chi) \ge 4\tr \Ghat_\chi - 2N_\chi(I') -
> \Frob{\Ghat_\chi}^2$"

Proof, Step 3, lines 626–629, proves
$s_1(\chi) \ge 4\tr\widehat A_\chi - 2N_\chi(I') - \Frob{\widehat A_\chi}^2$,
and Step 4 (lines 636–645) then says:

> "both displays hold for $\Ghat_\chi$ **up to**
> $O(\lVert\widehat E_\chi\rVert_1(1+\Frob{\Ghat_\chi})) = O((\log q)^{-K})$"

An error term that the statement omits. §5 then applies the *statement* to
$\Ghat_\chi$ (line 1268). The repair is trivial (state it for $\widehat A_\chi$
and let §5 do the tail passage, or carry an explicit $+O((\log q)^{-K})$), but
as printed the lemma is not true.

I checked Step 1's matrix inequality line by line and it is **correct**,
including the equality case: for $P=\tfrac c2\Pi_1$, $Q=c\Pi_2$ with
$\Pi_1\perp\Pi_2$, both sides equal $c^2r/4 + c^2b$. The von Neumann step, the
$x^2\ge cx-c^2/4$ / $x^2\ge 2cx-c^2$ splitting, and the
$-cn_i\ge-2cn_i$, $n_i^2\ge0\ge-2cn_i$ patches on the $i>r$ block are all
sound. Step 3's counting ($3s_1+4s_2+4p \le s_1+2N_\chi(I')$, and the
distinct-zero regrouping $3s_1+4s_2+4p = 2(s_1+s_2+p)+(s_1+2s_2+2p)$) is
correct. The defect is purely in the statement's object.

### M3. Three cross-references point outside the document while reading as internal — two of them are outright broken.

The document borrows the repository draft's and the source paper's numbering
into a namespace that collides with its own. Verified instances:

* Line 937: "using that $\mu_\kappa$ is positive and increasing on $[T-h,2T]$
  **(Appendix~B.2)**" — this article's B.2 is *"(statement)"* of Lemma F
  (line 1829), which says nothing about $\mu_\kappa$. The intended target is the
  repository draft's B.2, correctly qualified eight lines earlier at line 929
  ("repository draft, Appendix~B.2") and then not qualified here.
* Line 1018: "the $\kappa$-dependence of $\Re\frac{\Gamma'}{\Gamma}$ is
  $O(1/(1+\tau^2))$ **(Appendix~B.2)**" — same broken pointer.
* Line 1361: "the full accounting is **draft Lemma~4.5**" — §4 of this article
  ends at Lemma 4.4. A reader will hunt for a lemma that does not exist. (The
  qualifier "draft" is doing all the work and will not survive a skim.)
* Line 676: Lemma 3.3's proof header reads "*Proof (outline; constants in
  **Appendix A of the repository draft**)*" — stale: this article now *has* an
  Appendix A containing exactly those constants (A.1–A.3), cited as such at
  lines 129, 415, 1325, 2104.

Same class, higher stakes: "Lemma 5.4" appears unqualified in the most prominent
place in the document, the status note (line 147: "the Lemma-5.4 majorant
matching"), and this article's own §5 is "Assembly and the endgame". §7 and B.5
do qualify it as "the source paper's Lemma 5.4"; the status note and the
abstract do not.

*Fix:* adopt a visible convention (e.g. `[P, Lemma 5.4]`, `[D, App. B.2]`) and
apply it everywhere, or renumber this article's appendices A/B/C to something
that cannot collide.

### M4. `(R1)`–`(R4)` is used for two disjoint things in the same document.

§6 defines the six reduction steps (R1)…(R6) — lines 1352, 1367, 1396, 1402,
1406, 1424 — and these labels are cross-referenced heavily and load-bearingly
("Step (R2) of Section~\ref{sec:reduction}", line 1783; "removes (R2) from the
cycle", line 2067; "the majorant asserted in **(R2)**", line 1880).

§11 then reuses the same labels for four *blocked routes* (lines 1653–1658):

> "(R1) per-block estimates at the large-sieve crossover $E_0 = \sqrt X$; (R2)
> zero-density with absolute values at the power-versus-log wall …; (R3)
> Cauchy--Schwarz positive envelopes …; (R4) $L$-function structure at the pole
> field itself."

A reader arriving at §11 straight from Appendix B, where "(R2)" means the
end-effect step, will read "(R2) zero-density … is blocked at the
power-versus-log wall" as a statement about the decoupling lemma. Rename one set.

### M5. `$\mathcal E_1$` denotes two different errors, and both appear in the same table.

* Lemma 4.1, Step 4, line 1005–1008: "$\frac{1}{q-2}\sum_\chi \tr\Ghat_\chi =
  \avg N(1 + O(\mathcal E_1))$, $\mathcal E_1 \ll \frac{l}{T} + q^{-1/2+o(1)}$" —
  the *trace* error.
* §6 (R2), line 1368: "The paper's $\mathcal E_1, \mathcal E_2$ bounds (its
  Lemma 5.4)", and B.6, lines 2089–2092: "$\mathcal E_1 := \iint_{\mathbb R^2}
  (K_d^2 - K_\infty^2)\nu(\tau)\nu(\tau')\,d\tau\,d\tau'$" — the *lattice
  end-effect*.

The §5 uniformity table then has a row literally headed "trace error
$\mathcal E_1$" (line 1311) in a section whose neighbouring text discusses the
(R2) errors. Rename the trace error (e.g. $\mathcal T_q$).

### M6. Lemma 4.4's statement contradicts itself within twenty lines.

Line 1114–1116:

> "the standalone $(\log qX)^3$-term **carried by cases (iii)--(iv)** (dominant
> precisely in the endgame regime $X < q/2$)"

Lines 1119–1121 and 1252–1254:

> "at the endgame choice … this holds for every $q \ge q_0(\varepsilon_0)$
> (Appendix~B.4), and **there the classes of cases (i)--(iii) are empty**"
> … "so the classes of cases (i)--(iii) are **EMPTY** and the entire congruence
> burden is case (iv)"

Case (iii) cannot both carry the dominant standalone term in the $X<q/2$ regime
and be empty in it. (I verified the emptiness claim: $m,n\le X<q/2$ forces
$|m-n|<q$ and $2\le m+n<q$, so both $m\equiv n$, $m\ne n$ and $m\equiv-n$ are
impossible; case (iv) is genuinely live since $mn$ can exceed $q$.) So the
emptiness statement is the correct one and "carried by cases (iii)--(iv)" is
residue from before the scope patch.

### M7. The abstract states a Part II verdict that §11 explicitly declines to state.

Abstract, lines 100–103:

> "The prime side is driven to a complete obstruction analysis whose **final
> verdict is that the unconditional completion is quasi-RH-hard**"

§11, lines 1706–1714:

> "**any route bounding the small-conductor blocks in absolute value** is
> quasi-RH-hard at every $\lambda > 1$. **The necessity of $(\lozenge\lozenge)$
> is however not established**: the signed $\mu$-structure of the true assembly …
> may suppress the small-conductor zero-fluctuation content without per-block
> bounds."

§11 establishes hardness for one family of routes and says so; the abstract
promotes it to hardness of the completion. This is the abstract claiming more
than the document proves, on the one point where the document is otherwise
scrupulous. §9 line 1548–1550 splits the difference ("sufficiency reduces to
$(\lozenge\lozenge)$, whose unconditional proof is quasi-RH-hard") — that
formulation is defensible; the abstract's is not.

### M8. The single most load-bearing constant in the paper is imported in two lines with no import specification.

Lemma 4.3's proof, lines 1081–1088:

> "What remains is **verbatim the source paper's evaluation of $\mathcal D$ (its
> \S5.2)** with $\log\frac{T}{2\pi}$ replaced by the family density
> $l = \log\frac{qT}{2\pi}$: Montgomery's second-moment main term … yielding
> $(b + \lambda^2 J)\,\avg N\,(1+o(1))$ and hence the moment functional
> $m(\lambda) = 1/\lambda + \lambda/3$"

$m(\lambda)$ is what produces $H(\lambda) = 2 - 1/\lambda - \lambda/3$ and hence
the $2/3$ and the $5/6$. Everything else in the document is either proved or
given a written import specification (the Lemma-5.4 import gets a whole
subsection, B.6). This one gets a sentence, and the sentence contains two
undefined symbols ($b$, $J$ — see M9). Given the document's own standard
("Before any formal submission, every load-bearing step currently written out
only in repository notes is slated for inclusion in the article", line
1477–1480), Lemma 4.3 should have the same treatment as B.6: what exactly is
imported, under what hypotheses, and what the density substitution costs.

### M9. Several symbols in load-bearing displays are never defined.

* **$b$** — appears only inside "$2\pi b L\min(T, 2/|\log(m/n)|)$" (line 1094),
  "$2\pi b L \cdot 2/\log(mn)$" (line 1096), "the outer structure contributes
  $2\pi b L$" (line 1146), "the $2\pi b L\int \bar\mu^2$ term" (line 1400),
  "times the outer $2\pi b L$-structure" (line 1410), and "$(b + \lambda^2 J)$"
  (lines 1073, 1086). It is the normalisation constant on which the whole of
  Lemma 4.4 and (R5) rest, and it is never introduced.
* **$J$** — same two lines, never introduced.
* **$\widetilde G_\chi$** — line 1344, "$L^2\tr\widetilde G_\chi^2$" — a third
  Gram-matrix decoration alongside $G_\chi$ and $\Ghat_\chi$, undefined.
* **$K$** the lattice kernel (line 1346) is used before B.6 defines $K_d$
  (line 2085); and $K$ is separately the free variable of "$O((\log q)^{-K})$
  for every $K$" (lines 642, 874, 1267, 1326) and of the hybrid large sieve
  (line 2164).
* **$\bar\mu$** — line 1400, undefined (presumably the parity average of
  $\mu_\kappa$).
* **$\Phi$** — line 1348 ("$\Phi(\tau-\tau')^2$"), line 1632 ("$\Phi(p/X)$"),
  line 1610 ("$\hat\Phi(iu)$") — three different objects, none defined.
* **$S_1(\chi)$, $S_2(\chi)$** — used in Lemma 3.2 Step 2 (lines 591, 604);
  §1 defines only the counts $s_1$, $s_2$.

$b$ is the one that matters: a referee cannot check Lemma 4.4's weight
arithmetic without it.

---

## MINOR

### m1. The abstract calls the new taper a *weaker* smoothness class; the body says it is stronger than the source's.

Abstract, lines 58–60: "with the paper's window replaced by a compactly
supported Gevrey-2 taper (same support, **weaker smoothness class**, provable
transform decay)".

Lemma 4.1 Step 2, line 932: "the far range now controlled by the Gevrey envelope
of Lemma~\ref{lem:gevrey}, **stronger than the $r^{-4}$ the source uses here**".
Lemma 3.4's closing note, lines 844–848: "the source's $r^{-4}$ envelope (its
$\varphi'' \in L^1$) gives a shell sum $\asymp D_0^{-2}$ … **ours gives the
stretched exponential**".

Gevrey-2 is strictly stronger than $\varphi''\in L^1$. If "weaker" means "weaker
than analytic", say so; as written it reads as an error.

### m2. Abstract and §2 disagree about which fixed-modulus result is the most recent.

Abstract, line 72: "**most recently Dickinson** (Mathematika 2024)".
§2, lines 457–459: "Garunk\v{s}tis and Paliulionyt\.e \cite{GP25} **is the most
recent entry of the fixed-modulus $t$-aspect group**".

### m3. Abstract's novelty claim is unhedged where §2 hedges it.

Abstract, lines 79–83: "a cell that, to our knowledge after a dedicated
literature search …, **no prior theorem occupies**".
§2, lines 438–442: "The cell occupied here … **appears in the prior literature
only in a withdrawn preprint (Ji 2026**, retracted for 'a serious error in
Chapter 4,' and in any case a zero-count, not a proportion)."

The §2 formulation is the honest one; the abstract should carry the hedge, since
the withdrawn-preprint fact is exactly what an expert in the area will already
know.

### m4. The three crossover moduli in the explicit-error paragraph are computed from a criterion that drops a factor $2/3$. (Verified numerically.)

Lines 254–257:

> "the second term dominates the first **until $(\log q)^{\varepsilon_0} > 8\pi\log\log q$**,
> i.e.\ until $q > 10^{3}$ ($\varepsilon_0 = 2$), $10^{52}$ ($\varepsilon_0 = 1$),
> $10^{35012}$ ($\varepsilon_0 = 0.5$)."

The comparison is $8\pi(\log q)^{-\varepsilon_0}$ vs $(2/3)/\log\log q$, i.e.
$(\log q)^{\varepsilon_0} > 12\pi\log\log q$, not $8\pi$. I solved both:

| $\varepsilon_0$ | stated ($8\pi$) | correct ($12\pi$) |
|---|---|---|
| 2 | $10^{3.04}$ | $10^{3.97}$ |
| 1 | $10^{52.3}$ | $10^{86.8}$ |
| 0.5 | $10^{35015}$ | $10^{92994}$ |

All three stated numbers reproduce the $8\pi$ criterion exactly, confirming the
slip is in the criterion, not the root-finding. The last one is understated by
~58 000 orders of magnitude. Harmless mathematically (both terms are still
$o(1)$), but it sits in the paragraph the document offers as its honesty
showcase.

### m5. Admissibility A5's "where it is used" column omits its most important consumer.

Lines 196–200 list A5 ($X<q/2$) as needed for "the classes $m \equiv \pm n
\pmod q$ … empty on $[1,X]^2$; hypothesis of Lemma~F and hence of the (R2)
decoupling". It does **not** list Lemma 4.4, whose entire uniformity claim is now
scoped by $X<q/2$ (lines 1117–1129) — arguably the single largest consumer.
It also omits Lemma F's other hypothesis $X \ge 2$ (line 1832).

Additionally, A5's stated purpose ("the classes $m\equiv\pm n$ are empty") is
only half right: $m\equiv n$, $m\ne n$ is empty already at $X<q$; only
$m\equiv-n$ needs $X<q/2$ — which B.3 Step 2 (lines 1931–1934) states correctly
and A5 does not.

### m6. Appendix B.3 asserts that Lemma 4.3 lives at $X\ge q$, contradicting the standing condition A5.

Lines 1900–1903:

> "(Contrast: Lemma~\ref{lem:diag} pays $O((\log q)^2/q)$ for dropping the prime
> powers $n = q^j$; that cost is **a feature of the $X \ge q$ bookkeeping** and
> is *not* incurred here.)"

But A5 makes $X<q/2$ a standing condition of Theorem 1.1, so Lemma 4.3 also
operates at $X<q/2$, where $n=q^j\le X$ is impossible and the cost is zero. The
parenthesis predates the scope patch and now reads as saying the main-line
diagonal lemma runs in a regime the theorem excludes.

### m7. Appendix A.5's Lean file list omits the file Appendix B.5 cites. (Verified against the repo.)

A.5, lines 1771–1778, lists five files: `CauchyEnvelope`, `Lemma44`, `Lemma42`,
`FamilyTheorem`, `PartII`. B.5, lines 2052–2056, cites
`lean/ZetaGap/ZetaGap/DecouplingLemma.lean`, theorems
`sum_nonprincipal_normSq`, `decoupling_identity`, `decoupling_le`.

Repo check: `lean/ZetaGap/ZetaGap/` contains 7 `.lean` files;
`DecouplingLemma.lean` holds 5 of the 70 declarations and is absent from A.5's
list (as is `Basic.lean`, which holds 0). The "70 theorems / 69 closed / one
intentional `sorry`" count is **confirmed accurate** (70 top-level
`theorem`/`lemma` declarations, single `sorry` at `FamilyTheorem.lean:372`).

### m8. "at most two residue classes $r$ with $r^2 \equiv \pm 1$" — there are up to four.

Lines 1226–1229. $r^2\equiv1\pmod q$ has solutions $\{1,q-1\}$; $r^2\equiv-1$ has
two more when $q\equiv1\pmod4$. The **conclusion** ("at most one $m$ per modulus
survives" in $[1,X]$, $X<q/2$) is correct — $q-1$ and $q-r_0$ both exceed $q/2$,
and the $+1$ branch forces $m=1$ with $\Lambda(1)=0$ — but the count as stated is
wrong and an expert will stop on it.

### m9. Log-power bookkeeping in Lemma 4.4: case (i)'s displayed result appears one $\log X$ short of the lemma's statement.

Case (i), lines 1160–1162, concludes
$(i) \ll X(\log X)^2/q + \sqrt X(\log X)^2/\sqrt q$,
having established two $\log X$'s from the two prime sums. But the weight is
$2\pi bL\min(\cdot)$ with $L=\log X$ (§1: $X:=\e^L$), so each pair carries a
third $\log X$. The lemma statement's first term does have three
($X(\log X)^3/q$, line 1111) — supplied by case (ii) — while its second term has
two ($\sqrt X(\log X)^2/\sqrt q$). Either the $L$ is being silently dropped in
case (i), or the statement's second term should read $\sqrt X(\log X)^3/\sqrt q$.
Immaterial in the $X<q/2$ regime (that term is $O((\log X)^3)$ there) but it
should be consistent.

Case (iv)(a)'s Cauchy–Schwarz display (lines 1217–1220) *does* carry the weight's
$\log X$ correctly — one from the weight, one from
$(\sum\Lambda(m)^2/m)^{1/2}\asymp L$ — so the inconsistency is local to (i).

### m10. "Theorem 1.1" and "Corollary 1.1" both exist.

`\newtheorem*{theoremstar}{Theorem 1.1}` (line 13) prints the literal string
"Theorem 1.1"; `cor:bridge` (line 284) is the first `theorem`-counter
environment in §1 and will therefore print "**Corollary 1.1**". Every
`Corollary~\ref{cor:bridge}` renders as "Corollary 1.1". Confusing beside a
"Theorem 1.1" on the same page.

### m11. The bridge proof's "effective weight" remark does not match its own display.

Lines 313–321:

> "Aggregation: for any weights $w_q \ge 0$, $\sum_q w_q A_q \ge \tfrac23 \sum_q
> w_q B_q - (\sup_{w_q>0}\varepsilon_q)\sum_q w_q B_q$ … Note **the effective
> weight here is $w_q = W(q/Q)(q-2)$** — each modulus enters with its character
> count"

$A_q$ and $B_q$ are defined (line 306) as sums *over $\chi$*, so the $(q-2)$ from
Theorem 1.1's normalisation has already cancelled and the display is applied with
$w_q = W(q/Q)$. The remark is a statement about *interpretation* (CIS
normalisation) dressed as a statement about the proof, and as written it is
wrong about the proof. Also "for $Q > q_0^2$ every modulus in the support exceeds
$q_0$" (line 322–323) is true but over-strong for the weighted case — $Q>q_0$
suffices; $q_0^2$ is what the *unweighted* split needs, which the next sentence
then re-derives ("the split does double duty", line 335).

The rest of the proof is sound: I checked the $\sqrt Q$ split
($\sum_{q\le\sqrt Q} q(\log q)^{3+\varepsilon_0}\ll Q^{1+o(1)}$ against
$\gg Q^{2-o(1)}$, and $\log\log\sqrt Q = \log\log Q-\log 2$) and the
$q_0^2$ arithmetic ($10^{982}\to10^{1964}$, $10^{169}\to10^{339}$,
$10^{77}\to10^{154}$) — all correct.

### m12. A8's buffer coefficient looks like it charges the buffer once, but the proof spends it twice.

A8 (lines 210–213) carries $4D_0/T$. That is the cost of $2N_\chi(I')$ against
$\avg N$ ($2\times 2D_0/T$). But Lemma 3.2 Step 4 (lines 643–645) *also* charges
a return "$N_\chi(I'\setminus I) \ll D_0 l = o(Tl)$ **for the return from $I'$ to
$I$**" — converting $s_1$ (counted in $I'$) to $N^s_{0,\chi}(I)$, which is what
Theorem 1.1 actually asserts. That is a further $2D_0/T$, suggesting $6D_0/T$.
The $\varepsilon_0=0$ analysis (lines 258–264) uses the same coefficient 4
("ratio … tending to $(3/8)^2 = 9/64$ … $2 - 9/16 - 4/3 = 0.104$" — I verified
$4\times9/64 = 9/16$ and the arithmetic), so the choice is deliberate and
consistent, but I could not reconstruct why the $s_1\to N^s_0$ return is free.
Worth an explicit sentence.

### m13. $s_2$ is defined as "double" but must mean "multiplicity $\ge 2$".

§1, lines 135–138: "$s_1(\chi), s_2(\chi)$ count simple resp.\ **double** on-line
zeros". If literal, an on-line zero of multiplicity 3 belongs to neither class,
and (a) Lemma 3.1's "$\operatorname{rank} P_\chi \le s_1(\chi)+s_2(\chi)$"
(line 495) fails, (b) Lemma 3.2 Step 2's classification into
"$s_2(\chi)$ positive forms … and the $p(\chi)$ hyperbolic blocks **alone**"
(lines 603–606) is not exhaustive. Everything works if $s_2$ = multiplicity
$\ge 2$ (and the charge argument's $(m-1)(m-2)\ge0$ holds for all $m\ge1$). Say
"multiple" or "of multiplicity at least two".

### m14. The prior-work table files the $5/6$ under the wrong column.

Line 394: row "**this draft** … & $2/3$ (**$5/6$ distinct**)" sits under the
column header "*simple \& on-line*" (line 379). The $5/6$ is a
distinct-zero-count proportion that **includes off-line pairs** (Lemma 3.2's
$s_1+s_2+p$) and asserts nothing about the line. The body gets this right
(lines 452–455 treat distinctness as a separate axis and compare against Wu 2016
/ Qin–Wu 2022); the table does not.

### m15. Lemma 3.4's proof consumes hypotheses the statement does not carry.

* Step 2 (lines 758–760): "on the range $r \ge D_0 \gg 1$ it is
  $(1+w)^2r^2(1+O(1/D_0))$" — needs $D_0\ge1$ (the inequality
  $(1+wr)^2/r^2\le(1+w)^2$ is exactly $r\ge1$).
* Step 3 (line 775): "with $w \asymp 1$ and $D \ge 1$".
* Step 4 (lines 809–810): "smaller … by
  $\e^{-c_\varrho(\sqrt{wT} - 2\sqrt{wD_0})} \to 0$ **because $D_0 \asymp l^2 =
  o(T)$**" — but $D_0\asymp l^2$ is fixed only in Corollary 3.5, which follows.

The admissibility table lists only A6 ($D_0\le T$). Add $1\le D_0 = o(T)$, or
state Lemma 3.4 for the specific $D_0$ of Corollary 3.5.

### m16. A8's threshold at $\varepsilon_0=0.5$ did not reproduce.

Lines 229–237 give $q_0(0.5)=10^{982}$ (binding A8), $q_0(1)=10^{169}$ (A7),
$q_0(2)=10^{77}$ (A7). Recomputing from the definitions in §1:

* A7 at $\varepsilon_0=1$: threshold $10^{170}$ — **matches** ($C_\varrho^2 =
  6.559\cdot10^8$ also matches the stated $6.56\cdot10^8$, and
  $C_\varrho = 2\e^{9/2}/I_b = 2.561\cdot10^4$ matches "$\le 2.6\cdot10^4$").
* A7 at $\varepsilon_0=2$: threshold $10^{78}$ — **matches**.
* Which condition binds at each $\varepsilon_0$ — **matches** (A8 at 0.5, A7 at
  1 and 2).
* A8 at $\varepsilon_0=0.5$: I get $\approx 10^{914}$, not $10^{982}$.

Given that the A7 numbers reproduce to within one digit, the model is right and
the 7 % discrepancy in the A8 root is probably a different rounding of $l$ or a
safety margin — but it should be reproducible from the stated formula, since the
whole point of the admissibility section is auditability.

### m17. §9 claims "no use of GRH anywhere" in a sentence that also makes the result strip-conditional.

Lines 1540–1547:

> "under a single named prime-side hypothesis $P(\lambda)$ — the family trace and
> second moment asymptotics, **whose saturation main term is CLLR's exact
> $S_{L_0}$ residue identity (the identity is hypothesis-free; its evaluation
> rides on a zero-free-strip input** …) … at least $11/12 - \varepsilon$ … are
> simple and on the critical line, **with no use of GRH anywhere**."

Literally true (ZFS ≠ GRH) but the juxtaposition invites the reading
"unconditional". §10 line 1612–1616 is the honest version ("CLLR's Lemma~5 is
RH-strength as stated, so the pole-pair evaluation itself consumes
$\mathrm{ZFS}$"); §9 should point at it.

### m18. Bibliography hygiene: four works named in prose have no entry; six entries are never cited.

Named with no bibliography entry: **Ji 2026** (line 439, carrying the novelty
claim), **Hilano 1976/78** (table row, line 381),
**Khan–Mili\'cevi\'c–Ngo, Math. Z. 2022** (line 444), **Pratt** (line 445).
In the bibliography but never `\cite`d anywhere in the text: `CLLR`, `Ozluk`,
`CIS`, `CIS2`, `Dickinson`, `Wu2019`, `Wu2016`, `QinWu`, `Bauer`, `HR`, `SS`,
`Sono`. Only `paper`, `Bom00` and `GP25` are actually `\cite`d. The prose names
them ("CIS 2013", "Sono 2021", …) without linking.

### m19. Lemma 4.4's statement declares the ratio weight only for $m\equiv n$, but case (iii) applies it to $m\equiv-n$.

Statement, lines 1091–1094: "Each opposite-sign pair $(m,n)$, $m \ne n$,
**$m \equiv n \ (q)$**, enters … with weight at most
$2\pi b L\min(T, 2/|\log(m/n)|)$". Case (iii) (lines 1174–1194) treats
$m \equiv -n \pmod q$ and uses that same weight, uncertified by the statement.
(R5) covers it generically (line 1408, "the opposite-sign pair $(m,n)$,
$m\ne n$"), so the fix is in the statement.

Relatedly, "opposite-sign" and "same-sign" are used from line 1091 onward but are
not defined until (R5) (line 1411, "For the same-sign ($\chi\chi$) terms"), two
sections later; and they refer to the sign of the exponent, not to the $\pm$ in
the congruence classes, which is a live confusion.

---

## NIT

* **n1.** `$g$` is $g(D)=\sqrt D\,\e^{-2c_\varrho\sqrt{wD}}$ in Lemma 3.4 (line 776)
  and $g = \varphi^2\star\varphi^2$ in Lemma 4.3 (line 1085).
* **n2.** `$\psi$` is the envelope in B.6 (line 2100), the digamma in B.3 Step 6
  (line 1994), and Chebyshev's $\psi(X)$ in Lemma 4.4 case (ii) (line 1171).
* **n3.** `$\kappa$` is character parity throughout §4 and the dyadic block
  parameter in Appendix C ("$\kappa \le k < 2\kappa$", line 2291) and
  "$\kappa/\log$" in §11 (line 1678). `$w$` is the ramp width (§3), the prime
  weight $w(m)$ (§11, Appendix C) and the aggregation weight $w_q$ (bridge
  proof).
* **n4.** `$\ell$` is $\log q$ (line 174), the linear functional $\ell_z(c)$
  (line 582) and $\ell_1$ (line 947). The uniformity table writes "$o(T\ell)$"
  (lines 1315, 1318) where Lemma 4.4 writes "$o(Tl)$" — different quantities
  ($\log q$ vs $\log(qT/2\pi)$), asymptotically harmless, cosmetically jarring.
* **n5.** Lemma 3.4, Step 4, line 805: "the extra $\sqrt j$ is **paid for by half
  the stretched exponential**". It is actually absorbed into the polynomial:
  $\sqrt j\,\sqrt{D_0+j}\le D_0+j$. The half-exponential buys the
  $\e^{-c_\varrho\sqrt{wT}}$ prefactor from the restriction $j>T$. The display
  that follows is correct; only the prose mis-attributes.
* **n6.** Lemma 3.1, lines 491–493: "and **since** $\varphi$ is real and even,
  **so** $G_\chi$ is real symmetric and the source paper's Proposition~4.1
  holds" — dangling construction.
* **n7.** Two classes are bounded rather than observed to be empty under the
  standing A5: Lemma 4.1 Step 3(i), the class $n\equiv1\pmod q$, needs
  $n\ge q+1>X$ (lines 971–988); Lemma 4.3's prime powers $n=q^j$ (line 1080).
  Both are $\emptyset$ at $X<q/2$, as B.3 Step 0 notes for its own sum.
* **n8.** Line 935: "$+ O(\log L/T)$" — parses as $(\log L)/T$ or $\log(L/T)$.
* **n9.** $u_\rho$ is declared "$\in \mathbb R^{d}$ (real …)" in Lemma 3.2
  Step 2 (line 589–591) but is complex in Lemma 3.4 Step 2 (off-line zeros,
  $y = \beta - 1/2 \ne 0$); "$u_\rho u_\rho^{T}$" (line 728) should be
  $u_\rho u_\rho^{*}$.
* **n10.** Line 280: the $5/6$ variant "approaches its constant **twice as
  fast**". True absolutely ($1/3$ vs $2/3$; both verified: $H'(1)=2/3$,
  $H_{\rm dist}'(1)=1/3$), but relative to the constants it is $2.5\times$.
* **n11.** The abstract writes $T=(\log q)^{2+\varepsilon}$ (line 49) and
  Lemma 4.4 writes $T \ge (\log q)^{2+\varepsilon}$ (line 1113); everywhere else
  it is $\varepsilon_0$.
* **n12.** §9, line 1521–1524: "the certificate of Lemma~\ref{lem:ranktrace}
  evaluates in closed form". Lemma 3.2 is a matrix inequality; the closed form
  needs the second-moment input $m_F$, not Lemma 3.2.
* **n13.** $H_2(\lambda) = 1 - 1/(3\lambda^2)$ (line 1529) sits ten lines from
  the pair-correlation "GUE-saturated form $1 + 1/(3\alpha^2)$" (line 1671).
  Different objects, near-identical typography.
* **n14.** Lemma 3.2's proof cites "**Lemma~3.4** of the unsigned informal note"
  (line 533) — this article's own Lemma 3.4 is two lemmas later. The text does
  disclaim it ("the note's numbering is its own"), which is the right instinct;
  a different label would be better.
* **n15.** A1 ($q\ge5$) is vacuous given A2 ($LL>1 \Rightarrow q>\e^{\e}=15.15$).
  Keep it if it documents Lemma F's hypothesis, but say so.

---

## What I checked and found correct

Recorded because a referee report that only lists defects is not a review.

**Cross-references (sample of 12).** Correct: line 121 `Corollary~\ref{cor:tail}`
for $D_0\asymp l^2$; A3 → Lemma 3.4 Step 1 (the $a\ge1-2w/L\ge1/2$ at $L\ge4$ is
exactly there); A6 → Lemma 3.4 Step 4 (used at the $j\le T$ split); A5 →
Appendix B.4 (this article's, correct); A7 → Corollary 3.5; line 1120
"(Appendix~B.4)" (this article's, correct); line 1766 "the strip factor of
Lemma~\ref{lem:tail}" → Step 2; line 2145 `Theorem~\ref{thm:strip}` /
`Section~\ref{sec:stripthm}`; line 2104 "(Appendix~A)". Broken: lines 937 and
1018 ("Appendix~B.2"), line 1361 ("draft Lemma 4.5"), line 676 ("Appendix A of
the repository draft"). See M3.

**Lean claims.** 39 of the 40 `\texttt{}`-cited Lean identifiers exist as
top-level declarations in `lean/ZetaGap/ZetaGap/*.lean`; the 40th,
`sum_char_inv_mul_char_eq`, is correctly attributed to Mathlib
(`Mathlib/NumberTheory/DirichletCharacter/Orthogonality.lean:80`). "70 theorems,
69 closed, one intentional `sorry`" is accurate. The `sorry` is the main-theorem
specification, as claimed.

**Lemma 3.2, Step 1.** The matrix inequality is correct as written, including the
equality case. Verified: the $\tr(Q_+Q_-)=0$ cross-term claim, the von Neumann
application, both scalar inputs, the $i>r$ patch, and $c=2$ specialisation.

**Lemma 3.4.** The exact integrals are right:
$\int_D^\infty \e^{-2c\sqrt{wr}}dr = w^{-1}(\sqrt{wD}/c + 1/(2c^2))\e^{-2c\sqrt{wD}}$
and $\int_{D_0}^\infty \sqrt u\,\e^{-2c\sqrt{wu}}du = \frac{2}{w^{3/2}}\int_{\sqrt{wD_0}}^\infty s^2\e^{-2cs}ds \ll D_0 c^{-1}w^{-1/2}\e^{-2c\sqrt{wD_0}}$.
Monotonicity of $F$, the $F(D)\le 8\int_D^{D+1}F$ absorption
($4\e^{2/3}=7.79<8$), and the $g$-decreasing threshold $D>9/(16w)$ all check.

**Corollary 3.5.** $X^{1/2}\e^{-2c_\varrho\sqrt{D_0}} = \e^{-\lambda\varepsilon_0 l/8}$
is exactly right with $D_0=(3\lambda/8)^2(1+\varepsilon_0/4)^2l^2$.

**Lemma 4.1.** $\int S = 2\pi d/L = T+O(1)$; $\ell_1 = l + 2\log 2 - 1$ (I
re-derived it); the $\sqrt X/q \le q^{-1/2}T^{1/2}$ step at $\lambda\le1$;
$\mathcal E_1 \asymp (\log q)^{-1-\varepsilon_0}$.

**Lemma F (Appendix B).** Both parity identities re-derived from scratch and
**exact**, including the $(q-3)/2$ even-block cardinality and the $-2/(q-3)$
coefficient; the odd block genuinely carries no correction. The numerical
consequences in (iv) are right: $3/(2\pi)=0.4775$, $0.4775^2=0.228$; sharp form
$1/(2\pi)+1/(\pi\sqrt2)=0.3843$, $0.3843^2=0.148$. $\psi(1/4) = -\gamma-3\log2-\pi/2 = -4.2275$.
B.4's algebra ($X<q/2 \iff l/LL > (2+\varepsilon_0)LL - \log\pi$, sufficient
$\ell > (2+\varepsilon_0)LL^2$) is correct and matches A5.

**Certificate arithmetic.** $H(1)=2/3$, $H'(1)=2/3$, $H_{\rm dist}'(1)=1/3$;
vacuity root $(9-\sqrt{69})/2 = 0.34669$; $H(\lambda(q))\ge0.5$ at $LL=5.37$
($q=10^{93.3}$), $\ge0.6044$ at $LL=12.15$ ($q=10^{82000}$), $\ge0.6567$ at
$LL=68.2$ ($q=10^{1.8\times10^{29}}$) — all reproduce.
$\varepsilon_0=0$ degradation: $4\cdot(3/8)^2=9/16$, $2-9/16-4/3=0.104$, vacuous
at $D_0/T\ge1/6$ — all correct.

**Part II certificate.** $m_F(\lambda)=1/\lambda+\frac{2}{\lambda^2}\int_0^\lambda(\lambda-\beta)\min(|\beta|,1)d\beta$
integrates to $1+\frac{1}{3\lambda^2}$ for $\lambda\in[1,2]$, so
$H_2 = 1-1/(3\lambda^2)$, $H_2(1)=2/3$, $H_2(2)=11/12$, monotone — all correct.
And for $\lambda\le1$ it collapses to Part I's $1/\lambda+\lambda/3$ exactly.
That agreement is a genuinely good structural check and is worth stating in the
text.

**Appendix C ($C_{\rm HLS}=16$).** Every number reproduces:
$0.2\pi/\sin^2(0.2) = 15.9191$; the $X$-coefficient
$2\cdot15.9191\cdot(\e^{0.4}-1) = 15.6589$; the monotonicity argument for
$T_0\ge1$; remark (ii)'s $15.6589/2 = 7.829$; and remark (iv)'s claim that the
non-sharp $N+\delta^{-1}$ form fails for $K\le14$ — the crossover is
$\sqrt{15.9191/(16-15.9191)} = 14.03$, exactly. The Gallagher/Plancherel
bookkeeping in Step 1 and the $128/256/32$ instantiation are correct. This
appendix is the strongest-written part of the document.

---

## Verdict

The mathematics I could check is, with two exceptions, in better shape than the
prose that surrounds it: Lemma 3.2's matrix inequality, Lemma 3.4's integrals,
Lemma F's parity identities and the entire hybrid-large-sieve appendix all
verified line by line, and the Part II certificate reduces to the Part I moment
functional exactly, which is a real structural corroboration. The three newly
inlined proofs are essentially sound — the defects in them are a false lemma
*statement* (M2), a mis-attributed step in a correct display (n5), and
hypotheses consumed but not declared (m15) — none fatal. What has not survived
the accumulation of passes is the document's account of *itself*. The scope
restriction on Lemma 4.4 was propagated into §1's admissibility table and §5's
error table but not into §5's prose (M1), not into Appendix B.3's parenthetical
about Lemma 4.3 (m6), not into Lemma 4.4's own summary line (M6), and above all
not into Part II, where a formally stated Theorem invokes exactly the machinery
that restriction excludes (C2). Worse, the two passes that examined circularity
reached opposite conclusions and neither knows about the other, while the
Declared Gaps section reports only the favourable one (C1) — which means that as
the document stands, its central honesty claim ("one self-declared analytic gap
remains open") is not supported by its own appendices. That is the finding that
would cost the paper an expert reader's trust, because this document's entire
rhetorical strategy is that its declarations of ignorance are complete and
reliable. Fix C1 and C2 by deciding what is true and saying it in all four
places (abstract, status note, §7, Appendix B.5); fix M1–M6 by a mechanical
consistency sweep for the strings `X < q/2`, `(R`, `\mathcal E_1`, `Appendix B.`
and `Lemma 4.5`; and give Lemma 4.3 the same import specification that Lemma 5.4
got in B.6, because $m(\lambda)=1/\lambda+\lambda/3$ is the whole theorem and it
currently arrives in one sentence containing two undefined symbols (M8, M9).
None of this touches the mathematical core, and none of it is more than a week's
work — but until it is done the document contradicts itself in print about the
one question a referee is paid to answer.
