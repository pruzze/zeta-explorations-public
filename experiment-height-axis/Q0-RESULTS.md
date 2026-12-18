# Exact q0 for the integrated theorem — results (night 23-24 Aug)

Script: `q0_exact.py` (log: `q0_exact.log`). This is the computation
VERDICT-W1 item 4 required before any admissibility-table entry.
Model: A8-analogue ERR(q) < H(lambda(q)) with VERDICT-W1's corrected
off-diagonal (2pi*c_pair*4pi*16.485*(log q)^2/(Tl)), W1's lens and
bulk error terms, the window's D0 (Ingham honest slope / K-box), trace
and buffer terms; A7-analogue as a separate condition with the v2.1
constants. CANDIDATE until the integration edition re-derives it.

| window | T = (log q)^x | c_pair | log10 q0 |
|---|---|---|---|
| K-box | x = 1.5 | 1 | 2.1e6 |
| K-box | x = 2.0 | 1 | 3710 |
| K-box | x = 2.5 | 1 | 2087 |
| K-box | x = 3.0 | 1 | 2061 |
| Ingham | x = 2.0 | 1 | 4507 |
| Ingham | x = 3.0 | 1 | 2061 |
(c_pair = 2 raises the x = 2.0 rows to 5136/5910; full grid in the log.)

**Reading.** (1) The eps-level floor statement carries exploding
thresholds as the window exponent approaches 1 — same shape as the
published theorem's own eps0 = 0.5 row (10^3357). (2) At and above
x = 2.5 the binder is NEITHER the off-diagonal nor the tail: it is
**W1's bulk-error constant 39.41/sqrt(log q) against H** (the plateau
at 10^2060 is exactly 39.41/sqrt(lq) = H(lambda)). (3) That binder is
improvable for free: the lens cutoff W = (2+log q)^9 is a free
parameter — raising the exponent shrinks the bulk error
(39.41*(2+lq)^4/sqrt(W)) at the cost of a lens demand that has orders
of magnitude of slack at these heights. A one-line optimization at
integration (e.g. W = (2+log q)^13 gives bulk ~ (2+lq)^{-2.5},
root ~ 10^40) should bring the x >= 2 rows BELOW the published
10^77.14. Queue this for the integration edition.

**Honest summary for the table:** the integrated theorem's constants
are dominated by W1's error terms, all polynomial-in-log and tunable;
with the W-optimization the practical thresholds are expected to
IMPROVE on the published ones at every window exponent x >= 2, while
the new range 1 < x < 2 carries genuinely astronomical q0 — to be
stated plainly, as the article's threshold convention requires.
