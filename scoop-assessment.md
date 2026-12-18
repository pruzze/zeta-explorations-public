# Scoop assessment: Alpöge–Furman, arXiv:2608.13637 (13 Aug 2026)

**Verdict: NOT SCOOPED.** The Dirichlet content of the paper is exactly
one per-character, fixed-χ, t-aspect theorem (Theorem B) with
non-uniform O_q errors and a χ-dependent threshold T₀(ψ,χ). There is no
family averaging, no character orthogonality, no fixed-modulus q → ∞
statement, and no polylog-height window anywhere in the paper. The cell
"fixed modulus + polylog window" claimed as unoccupied by
`latex/family-theorem.tex` §Relation-to-prior-work remains unoccupied —
and the published paper *deleted* the only sentence (v1 Remark 7.2(iii))
that ever pointed at it.

Source read: `external-review/alpoge-furman-2608.13637.pdf`, all 17
pages (title-page date "August 17, 2026", i.e. a light revision of the
13 Aug submission). Structurally this PDF **is** the source paper "v2"
that `source-paper-v1v2-diff.md` already mapped section-by-section, now
published under the names Levent Alpöge and Ralph Furman with the
provenance note on p. 1: *"The mathematical argument in this paper was
discovered and written by Claude, an AI developed by Anthropic. The
listed authors verified the proof and take responsibility for its
content."*

---

## (a) Exactly what they prove for Dirichlet L-functions

The entire Dirichlet content is three passages.

**Abstract (p. 1):** "The results extend to primitive Dirichlet
$L$-functions and are formally verified in Lean 4."

**Theorem B (p. 2), in full:**

> **Theorem B.** *Theorem A holds verbatim for $L(s,\chi)$ in place of
> $\zeta(s)$, for any fixed primitive Dirichlet character $\chi$.*

Theorem A (p. 1) being: as $T \to \infty$,
(i) $N_0^s(T,2T) \ge (\tfrac23 - o(1))N(T,2T)$,
(ii) $N_d(T,2T) \ge (\tfrac56 - o(1))N(T,2T)$; Montgomery–Taylor
window: $0.67250\ldots$ and $0.83625\ldots$.

**Proof of Theorem B (p. 12), in full:**

> "Replace $\zeta$ by $L(s,\chi)$, $\chi$ primitive mod $q$: in (2.1),
> $\mu$ gains $-\frac{\log q}{2\pi}$ and the $\Gamma$-factor shifts to
> $\frac{1+a_\chi}{4} + \frac{i\tau}{2}$, $\Lambda(n)$ becomes
> $\Lambda(n)\chi(n)$, and the pole terms are absent for
> $\chi \ne \chi_0$. The functional equation still pairs
> $\rho \leftrightarrow 1-\bar\rho$. Propositions 4.1–5.5 and Theorem
> 5.7 go through with $O_q(\cdot)$ errors ($|\chi| \le 1$); the chain
> (1.2) is unchanged."

(The proposition range renders in this PDF as "Propositions 4.1, 5.5" —
comma vs. en-dash is typographically ambiguous at this resolution; the
local v2 copy reads "4.1–5.5" per `source-paper-v1v2-diff.md` §5.
Either way the proof is these six lines.)

**Scope, precisely:**
- **Per-character:** "for any *fixed* primitive Dirichlet character χ".
  One L-function at a time. Nothing is summed or averaged over χ.
- **t-aspect:** the asymptotic regime is $T \to \infty$ with χ (hence
  q) held fixed. The window is $(T, 2T)$, i.e. height comparable to
  the ordinate — the classical long window, not $(\log q)^{2+\varepsilon}$.
- **No conductor uniformity:** the errors are explicitly $O_q(\cdot)$,
  and Remark 6.1 (p. 12) gives the rate only for
  "$T \ge T_0(\psi,\chi)$" — the threshold depends on the character.
  Nothing is claimed as q grows, and at $T = (\log q)^{2+\varepsilon}$
  the statement is empty (their $o(1)$ is not uniform in q, and each
  character has only $\asymp (\log q)^{2+\varepsilon}\log\log q$ zeros
  there — the regime our family average exists to handle).
- **No orthogonality:** $\Lambda(n)\chi(n)$ enters with the trivial
  bound $|\chi| \le 1$; character sums are never opened.

There is no other Dirichlet statement in the paper. Search of all 17
pages: "family/families" — absent in the mathematical sense;
"orthogonality" — absent; "conductor" — absent; "Gevrey" — absent;
"low-lying" — absent.

## (b) Coverage of our theorem: DISJOINT

Our Theorem (family-theorem.tex v2.0): at least $2/3 - \varepsilon$ of
the low-lying zeros ($T \asymp (\log q)^{2+\varepsilon_0}$) of the
$q-2$ non-principal $L(s,\chi)$ mod a fixed prime $q$, averaged over
the family, are simple and on the line, $q \to \infty$.

Against their exact statements:
1. Their asymptotic variable is T at fixed χ; ours is q with T tied to
   $(\log q)^{2+\varepsilon_0}$. Neither statement implies any instance
   of the other: their theorem says nothing before $T_0(\psi,\chi)$,
   and our window sits below any fixed χ's threshold for all large q.
2. Their proportions are per-character; ours is a family average in a
   regime where per-character proportions are not even well-posed
   statistics (too few zeros per character). No averaged quantity
   appears anywhere in their paper.
3. The two mechanisms differ exactly where our paper says they do:
   they use $|\chi| \le 1$ (trivial bound, per character); we use
   character orthogonality across the family plus the Gevrey taper.
   Both ingredients are absent from their paper.

Partial-overlap check: is there any window shorter than $(T,2T)$? No —
Remark 6.1 discusses only the cumulative $(0,T)$ variant and the
bandwidth parameter λ; §7.2's "narrow" reference [GS26] ("Zeta zeros in
a narrow vertical box", arXiv:2603.28104) is about ζ, cited for the
form-factor comparison only. **Disjoint. NOT SCOOPED.**

## (c) What our "Relation to prior work" section must now say

1. **New table row** (between the Wu 2019 row and Dickinson):
   Alpöge–Furman 2026 (arXiv:2608.13637) | single fixed primitive χ |
   $t$-aspect, $T \to \infty$, errors $O_q$ | $2/3$ simple-and-on-line,
   $5/6$ distinct (0.6725/0.8362 MT) — the strongest entry of the
   fixed-χ t-aspect group, superseding Wu's 40.74 % in that column.
   Our row is unchanged and still the only fixed-modulus + polylog
   entry.
2. **Citations must be re-pointed.** The article currently pins
   everything to the anonymous v1 PDF by hash. arXiv:2608.13637 is now
   the citable, human-verified, Lean-backed version of the same
   mathematics, and it should become the primary reference \cite{AF26}
   for: Theorem A/B themselves, Lemma 3.2 (c = 2 form), Prop 4.1,
   the tail (their Prop 4.3), the diagonal (their Prop 5.4), end
   effects (their Prop 5.2), the identity opening their §5.2, their
   (5.12), the window constant (their Lemma 5.6/Theorem 5.7), and the
   per-character transfer (their Theorem B). Renumbering map: v1
   Lemma 3.2→3.2, Prop 4.1(ii)→4.1, Prop 4.2→**4.3**, Lemma
   5.4→**Prop 5.2**, (5.6)→unnumbered §5.2 opening, Prop
   5.6→**5.4**, (5.10)→**(5.12)**, §7.3/Theorem E→Theorem B.
3. **v1 stays pinned for exactly four things** that exist only there:
   (i) Remark 7.2(iii) — the framing quote; the passage must now say
   the remark appears in the 10 Aug v1 only and was removed from the
   published version (a referee can no longer find it in AF; our
   verbatim quote + hash pin is the right practice, keep it, but
   re-word "remains served at its original URL" to reference AF as the
   published successor); (ii) the general-c form of Lemma 3.2 (AF
   states c = 2 only; our Step 1 states general c); (iii) Theorem E's
   structured per-character proof ($\nu_{X,\chi}$, parity κ,
   $\ell_{1,\chi}$) — compressed to six lines in AF; (iv) the four
   separate cross-term bounds of v1 Prop 5.7 — AF Prop 5.5 merges
   them into "$\ll_\chi L^2\sqrt X$", which for $M[P_X,\Pi_X]$ is not
   what its own proof yields ($\ll LX$; harmless downstream, but v1's
   statement is the correct citation). **Nothing in AF contradicts or
   corrects any statement we import** — every import survives verbatim
   or renumbered; the one defect flag (cross terms) is an AF/v2
   weakness, not a v1 problem, and is not on our import list.
4. The provenance paragraph (companion volume, "no run attempted the
   family argument") is unchanged in substance but should add one
   sentence: the published Alpöge–Furman version confirms the scope —
   its Dirichlet section is the per-character Theorem B only, and the
   family remark did not survive into print.

## (d) The Lean scope and repository

Formally verified (Appendix A, pp. 14–16): **both Theorem A and
Theorem B**, with the constants of the paper. Repository:
`https://github.com/anthropics/zeta-23-lean` — the **same** repo as
before, tag **v1.0**, toolchain v4.33.0-rc2, Mathlib 51e6992efd06.
Files: `Zeta23/Unconditional.lean`, `Zeta23/FinalMult.lean` (Thm A);
`Zeta23/ThmD/Mult.lean` (MT constants); `Zeta23/ThmE/Mult.lean`,
`Zeta23/ThmDE/Mult.lean` (Thm B — the v1 "Theorem E" lettering
survives in the file names); a `comparator/` directory restating all
of them against Mathlib alone. `#print axioms` returns only propext,
Classical.choice, Quot.sound; no sorry. Also formalized: Remark 7.1
(ξ′ zeros) and the §7.2 bandwidth-one ceiling
(`Zeta23.PairCeiling.ceiling_law256`) — with the caveat, stated on
p. 14, that the `EnclOK` form-factor enclosures are certified by
interval arithmetic and are *not* kernel-checked. Counting functions
are defined directly against Mathlib's `riemannZeta`; the Lean theorem
statements for Theorem B quantify over a fixed χ exactly as the paper
does — **no family statement is formalized either.**

## (e) Competition assessment

How fast could they do the family version? The deleted v1 Remark
7.2(iii) is a correct route sketch and they own every ingredient:
Lemma 3.2 is linear in tr and ‖·‖², Prop 4.1 holds per character, and
the missing pieces are exactly our two: a Gevrey-class taper in the
tail (their Prop 4.3) and the family prime side via orthogonality.
With the Claude + adversarial-review + Lean pipeline demonstrated here
(argument found "in a single interactive session", p. 3), a competent
run at the family theorem is **weeks, not months**, if anyone points
the pipeline at it. Mitigating: nothing in the paper signals intent —
§1.4 ("What the results are not") discusses only the off-line third,
Davenport–Heilbronn, and sharpness; §7.3's extensions are
RH-conditional third-moment refinements in the t-aspect; the family
remark was cut rather than developed. Aggravating: the acknowledgments
put Goldston and Conrey on the manuscript as readers, and
Goldston–Suriajaya (GS25, GS26) are actively iterating in the adjacent
cells — and our 11 Aug mail to Goldston/Suriajaya disclosed our
program. Net: moderate urgency; the disjointness is stable but the
route is public (in v1) and the toolchain is proven. Post, or at
minimum get the draft into Alpöge's hands, promptly.

**Kurlberg reply / Alpöge contact:** Kurlberg's suggestion has become
strictly better. Alpöge is now a *listed author* of the verified paper
our article extends — he is simultaneously the most qualified referee
for the ports and a witness that the published version contains no
family statement. Concrete line for the reply/contact mail: "Theorem B
of arXiv:2608.13637 is the fixed-χ t-aspect statement; our result is
the family-averaged analogue at fixed prime modulus in the window
$T \asymp (\log q)^{2+\varepsilon}$, the regime sketched in Remark
7.2(iii) of the 10 Aug preprint and not pursued in the published
version." Cite AF as the primary source; this also cleanly resolves
the awkwardness of citing an anonymous, silently-revised PDF —
Kurlberg's likely first objection. The pending Goldston/Suriajaya
follow-up draft (r-5793595380278651071) should be updated the same
way before sending: reference AF by arXiv number, not "the Anthropic
paper".
