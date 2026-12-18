# Whole-article consumer scan (main-session complement to the hermetic briefs)

The V1/V2 briefs are hermetic by design; this scan covers what they cannot:
every consumer of Lemma 4.4's display and of the Gevrey envelope across the
FULL article. Grep base: `lem:offdiag`, `log qX`, `Gevrey`, v2.4 tex.

## Consumers of the (log qX)^3 display (B1 side)

All quantitative consumers divide by the budget Tl — none consumes the
(log q)^3 *form*:
- tex:449 — A8's first term is built as 2pi*(display)/(Tl) -> 16pi(log q)^{-eps0}.
  Under R-B1 this becomes ~ 2piC(log q)^{5/2}/(Tl); A8's numeric roots move
  (recompute), shape unchanged.
- tex:493 — assembly display, same ratio.
- tex:577-580 — the T-range audit's gate (b), same ratio.
- tex:2001-2005 — endgame discussion in the assembly, narrative reference.
Verdict: (C4) architecture confirmed at whole-article level; A8 thresholds
must be recomputed, nothing breaks structurally.

## Consumers of the Gevrey envelope / window beyond lem:tail (B2 side)

1. **tex:1663 — the source's §7.1 hypothesis list** (the real one):
   phi in C_c^2, even, 0 <= phi <= 1, supp = [-L/2, L/2], NONINCREASING in
   |u|, ||phi''||_1 and ||(phi^2)''||_1 << 1. Check for the Ingham flat-top
   phi = 1_{[-P,P]} * mu:
   - mu = infinite convolution of symmetric boxes: symmetric, log-concave
     (boxes are log-concave; log-concavity is closed under convolution),
     hence unimodal; phi(u) = mu([u-P, u+P]) is then nonincreasing in |u|. OK
   - C^infty: each box factor adds one derivative; infinitely many. OK
   - ||phi''||_1 = int |m'(u+P) - m'(u-P)| du <= 2 TV(m'), m = density of mu;
     peeling the widest box a_1: TV bounded by ~2/a_1, a_1 = c0 w / log^2 3
     ~ 0.5w, so ||phi''||_1 = O(1) at w = 1. OK (same shape for (phi^2)'').
   Verdict: PASSES on tonight's derivation — must be part of any article-level
   verification of the swap.

2. **tex:2122 — B.6/G1 end-effect matching**: envelope absorbs the
   archimedean log(2+|tau|/T) growth on the unbounded region. Any
   superpolynomial decay suffices; Ingham is weaker than Gevrey-2 only in
   the band r < ~log^4 r (finite), stronger beyond. Constants in B.6 must be
   re-run; direction safe.

3. **tex:2762 — Part II (Theorem S) imports the window as a STANDING
   hypothesis** at quadrupled D0 (<= 0.57 l^2). The swap would propagate:
   Theorem S's D0 becomes ~4 C l (log l)^2, same relative gain. Out of
   tonight's scope; flag for the Part II ledger if the swap lands.

## Empirical note (case_iv_numeric.py, this directory)

W(q) — the endgame same-sign object with its 2/log(mn) weight — is
empirically FLAT (~2.4) from q = 10^3 to 3*10^6 (pairs 22 -> 8769):
truth looks like O(1), CS delivers (log q)^{5/2}, the display states
(log q)^3. Slack budget for the future: Weil/Kloosterman equidistribution
of pbar (mod q) (X ~ q^{1-o(1)} > q^{3/4} is inside bilinear range —
Fouvry–Michel-type ingredients) might buy the provable bound down toward
(log q)^2; not pursued tonight.
