# Review prompt for the OpenAI pass on CARLEMAN-NOTE (25 Aug 2026)

**Upload with this prompt:**
1. `hua-yang-note/CARLEMAN-NOTE.pdf` (14 pp — the target)
2. `external-review/hua-yang-2608.16034v2.pdf` (35 pp — the paper it modifies)

House protocol for the result: applied SELECTIVELY — every claim
source-verified before acceptance, rejections reasoned, the assessment
archived in a critique file.

---

You are asked to break a technical note before it is sent.

**The situation.** Hua and Yang (arXiv:2608.16034v2) prove a family
theorem for Dirichlet L-functions in the height range
(log Q)^{1+η}/Q ≤ T ≤ Q^{A₀}, where Q = log q. The attached note claims
their floor can be lowered to T ≥ (log log q)(log log log q)^{2+η}/log q
with all constants unchanged — including their C_MT = 0.6725… — by
replacing their Gevrey window class with a Carleman class
M_m = m!(log(m+2))^{2m}. The authors have asked for these details and
will check them line by line. If the note is wrong, we will have
promised a strengthening of their theorem and delivered something
broken, which is worse than never having raised it.

**The note has already survived one adversarial pass.** Do not assume
it is therefore correct; assume instead that whatever is wrong with it
is something a first reading missed. Two things in particular were
NOT covered by that pass and are the freshest material in the
document:

1. **The paragraph beginning "One point of care"** in the section on
   preserving C_MT (the application of the algebra lemma to
   (v*_λ)^{1/2}, which lies in the class only on [−1/2,1/2] because
   cos changes sign outside). Is the argument — compact support of
   ζ_n, pointwise Leibniz, derivatives vanishing off the support —
   actually sufficient, and is it stated correctly?

2. **The containment argument in the closing status section**: that
   C(C,R) ⊂ G^s_c for every s > 1, hence any consumer of Hua–Yang's
   (2.5.1) that the note's enumeration may have missed is still
   satisfied by a Carleman window. Verify the containment
   (uniformity in m, the role of the constants) and — more important
   — verify that the CONCLUSION drawn from it is legitimate: does a
   smaller class really discharge every hypothesis of the form
   "ψ ∈ G^s_c", or are there hypotheses in their paper that a smaller
   class could fail?

**Then attack the load-bearing mathematics**, which the authors will
check hardest:

3. **The Fourier–Laplace estimate.** Re-derive it: the m-fold
   integration by parts, the choice m = ⌊c₁Ω(D′)⌋ with
   c₁ = 1/(3eR₀), the resulting decay exp[−cΩ(L·dist)], and every
   constant. Check the small-D′ and m = 0 branches, and check the
   lattice sum step.

4. **The preservation of C_MT.** This is what makes the improvement
   free. Read Hua–Yang §11 and judge independently whether their
   approximation argument really runs verbatim with the new class.

5. **The modified Proposition 9.2.** Does each of their four pieces
   still close? Are the pieces the note calls "unchanged" genuinely
   independent of the window class, or does one of them use Gevrey
   structure rather than just decay?

6. **Accuracy about their paper.** Every reference to a numbered
   Hua–Yang result: does it say what the note claims?

Deliver a verdict per section (SOUND / SOUND-WITH-EDITS / DEFECTIVE)
with computations for each objection, and — required even if you find
nothing — name the two or three steps you consider least robust.
Uncertainty is never SOUND.
