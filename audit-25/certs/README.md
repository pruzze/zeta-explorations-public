# Certificates C1–C3 for the Zeta session

Written 17 Nov 2026 by the TwinPrime session from the specification sent by the Zeta session, with own code
(no code from the Zeta project). Rigorous ball arithmetic: Arb through python-flint 0.9.0, 128–160 bits.
Internal only; nothing published.

| | claim | certified enclosure | verdict |
|---|---|---|---|
| C1 | I_b in [7.0298584066e-3, 7.0298584067e-3) | [0.00702985840660965623925 ± 8.8e-24] | YES |
| C1 | C_rho^2 = (2e^{9/2}/I_b)^2 <= 6.56e8 | [655869104.0304179818 ± 1.2e-12] | YES |
| C1 | 1.05^2 C_rho^2 <= 7.24e8 | [723095687.1935358250 ± 4.9e-12] | YES |
| C1 | e^{-4}/I_b in [2.6054, 2.6055) | [2.6054065145200277248 ± 2.6e-20] | YES |
| C2 | sup_{kappa in {0,1}, \|tau\| >= 1} F_kappa(tau) <= 0.02981 | sup <= 0.0298099970 (compact part); tail tau >= 20: <= 0.01189 | YES |
| C2 | (value at tau = 1, kappa = 0) | F_0(1) = [0.0298048072018719 ± 2.1e-17] | (point value) |
| C3 | a(6,1) in [0.7636, 0.76363) | [0.763627445927, 0.763627454924] | YES |
| C3 | 1/a(6,1) <= 1.31 | [1.3095391 ± 1.4e-8] | YES |
| C3 | a(2.3745,1) >= 1/2 | lower end 0.500004890225 | YES |

Not certified: that the supremum in C2 is attained exactly at tau = 1 (only sup <= 0.02981 and the value F_0(1)).

## Methods

**C1** (`cert_c1_c3.py`). `acb.integral` (Petras' rigorous Gauss–Legendre with analytic error bounds) on
[1/50, 49/50]; each end piece of int g lies in [0, d e^{-1/d}], d = 1/50, since 0 <= g(t) <= e^{-1/t} on [0, d].

**C3** (`cert_c1_c3.py`). The reduction a(L,1) = √2 sin(√2(1/2 − 1/L)) + (2/L) ∫₀¹ cos(√2(1/2 − t/L)) ρ_B(t)² dt
(valid for L >= 2). The outer integral on [d, 1−d] by the midpoint rule on N = 4000 subintervals with the
rigorous remainder h³/24 · sup|F''|, F = c ρ², where F'' = c''ρ² + 4c'ρρ' + 2c(ρ'² + ρρ'') is enclosed on each
whole subinterval (ρ enclosed by its values at the ends, ρ increasing; ρ at the midpoints from cumulative
`acb.integral` values). On [0, d] the piece is a ball of radius d·ρ(d)²; on [1−d, 1] it is ∫c times [1 − 2e_d, 1], which uses c > 0 there (the argument √2(1/2 − t/L) lies in (−π/2, π/2) for L in {6, 2.3745}; checked by hand by the Zeta session's reviewer, not by the script).
The total remainder bound is 1.4e-8 (L = 6) and 1.5e-8 (L = 2.3745).
Cross-check (not rigorous, `float_check.py`): the ORIGINAL definition of a(L, λ) evaluated with scipy quad gives
a(6,1) = 0.7636274505119822 and a(2.3745,1) = 0.5000049032570424, inside the balls.

**C2** (`cert_c2.py`). Compact part τ in [1, 20]: adaptive bisection; F is enclosed on each subinterval by
`acb.digamma` evaluated on the complex ball α + i[a, b]/2 (Arb encloses the range over the input ball); a piece
is accepted when its upper end is <= 0.02981 (338 914 pieces for κ = 0, 296 194 for κ = 1).
Tail τ >= 20 from Binet's formula (DLMF 5.9.13) ψ(z) = log z − 1/(2z) − ∫₀^∞ φ(t)e^{−zt}dt,
φ(t) = 1/(e^t−1) − 1/t + 1/2. Three integrations by parts (φ(0) = 0, φ'(0) = 1/12, φ''(0) = 0; φ is bounded, tending to 1/2, and its derivatives tend to 0, so the boundary terms at infinity vanish since Re z > 0) give
∫φe^{−zt} = 1/(12z²) + z^{−3}∫φ'''e^{−zt}, and the last term is at most M3/|z|³ with M3 = ∫₀^∞|φ'''| <= 0.0817
(rigorous Riemann upper sum: Bernoulli series with explicit truncation bound on [0,1], closed form on [1,40],
explicit tail beyond 40). With s = 1/τ and |z| >= τ/2:
τ²(Re ψ(z) − log(τ/2)) = Q(s) + R, |R| <= 8·M3·s,
Q(s) = log(1+4α²s²)/(2s²) − 2α/(1+4α²s²) − (4α²s² − 1)/(3(1+4α²s²)²),
with the log term enclosed by [2α² − 4α⁴s², 2α²]. Q → 2α² − 2α + 1/3 = −1/24 for both α, consistent with the
limit given. F <= (|Q| + 8M3 s)/(2π) enclosed on s in [0, 1/20] in 400 pieces: <= 0.0119.
Sanity checks in the log: the closed form and the series of φ''' agree at t = 1; the tail formula agrees with
`acb.digamma` at τ = 40 and 200 within the remainder bound.

## Files

`cert_c1_c3.py`, `cert_c2.py`, `float_check.py`; logs `log_c1_c3.txt`, `log_c2.txt`, `log_float_check.txt`.
Run with any Python 3 with python-flint 0.9.0 (C1–C3) and scipy (float check). Runtimes: under a second for C1/C3,
about 10 s for C2.

## Review by the Zeta session (17 Nov 2026)

An adversarial reader in the Zeta session rebuilt python-flint 0.9.0, reran the scripts from a copy (logs identical
apart from timestamps), rederived the C2 tail argument and the C3 reduction, and checked that the known FLINT 3.6.0
bug (fmpz_poly products) is not on this path. Verdict: all three RIGOROUS, no correction needed
(/Users/pruzze/Dev/zeta-explorations/audit-25/CERT-REVIEW.md). Notes taken from it:
- M3 <= 0.0817 is rigorous but about three times too loose: the true value is M3 = −2φ''(t*) = 0.0264909 (φ''' changes
  sign once, t* = 2.7508). The inflation comes from the dependency problem of the closed form on whole cells.
- φ tends to 1/2, not 0, at infinity (corrected above; harmless for the argument).
- The integrands passed to acb.integral ignore its `analytic` flag. That is sound here (only poles and essential
  singularities at 0 and 1, where the enclosures are not finite), but must not be copied to integrands with branch cuts.
