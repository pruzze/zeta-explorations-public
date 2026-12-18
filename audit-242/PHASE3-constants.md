# Final audit of v2.4.3 — Phase 3: the constants ledger

**Date:** 5 September 2026. **Object:** `latex/family-theorem.tex`, Version
2.4.3-draft (September 4, 2026), build id `13d84fe`, 3735 lines.
**Method:** every printed numerical constant was recomputed from the tex's own
definitions by independent code written for this audit
(`audit-242/scripts/`, python3 + mpmath/numpy/sympy in a scratch venv). No tex
or Lean file was touched. Existing repository scripts (`gevrey_constants.py`,
`gevrey_decay.py`) were run only as cross-checks, after the independent
recomputation, and are named where they are relevant.

**Inventory.** `scripts/inventory.py` greps every numeral with a decimal point,
every `10^{...}`/`\cdot10^{...}`, every percentage and every closed-form
constant with a printed value: **582 raw matches**;
`scripts/inventory_filter.py` drops cross-references (`Lemma~5.4`,
`Prop.~4.1`, `(5.10)`, `\S7.2`), arXiv/DOI ids, version strings, table column
widths and the bibliography, leaving **266 load-bearing tokens**, which
collapse to the **133 distinct constants and numerical claims** tabulated below
(many are printed at several line numbers; the table gives all of them).

**Verdict classes.** **MATCH** — recomputed value agrees with the printed one
to the printed precision, including a stated or evident round-up convention.
**MISMATCH** — the printed value is not reproduced, with the discrepancy given.
**NOT RECOMPUTABLE** — with the reason.

**Totals: 115 MATCH, 6 MISMATCH, 12 NOT RECOMPUTABLE (133 rows).**
All six mismatches are in the last printed digit or in a non-load-bearing
figure; only one makes a printed inequality false as stated, and nothing
downstream consumes it. They are listed again in the summary.

---

## Scripts

| file | covers |
|---|---|
| `scripts/inventory.py`, `scripts/inventory_filter.py` | the numeral inventory |
| `scripts/common.py` | I_b, C_rho, M_0, rho_B, l/lambda/L/D_0/T, H, A7, A8, root finder, the profile functional m_lambda |
| `scripts/sec1_constants.py` | Section 1 (window, ramp convention, A5, A6, Table 2, crossovers, H-thresholds, vacuity) |
| `scripts/sec34_constants.py` | Sections 3 and 4 (tail Step 3, Cor. 3.5, the Lemma 4.3 identity, digamma) |
| `scripts/appA_gevrey.py`, `scripts/appA3_fit.py` | Appendix A (Cauchy chain, exact P_k recursion, transform fit) |
| `scripts/appB_lemmaF.py` | Appendix B (Lemma F constants, Chebyshev–Mertens, B.7) |
| `scripts/appC_hls.py` | Appendix C (hybrid large sieve) |
| `scripts/appD_mt.py`, `scripts/appD_extra.py` | Appendix D (Montgomery–Taylor variant, Richardson extrapolation, A7 shift) |
| `scripts/precision_checks.py` | the borderline constants at 50 digits |
| `scripts/finite_q.py` | Lemma 4.4 and Lemma F at finite q |

`m_lambda` was validated before use: it returns `1/lambda + lambda/3` on
`v = 1` and `m*(lambda)` on `v = cos(sqrt2 lambda s)` to 12 digits.

---

## Section 1 — setup and admissibility

| constant | tex line | printed | recomputed | verdict |
|---|---|---|---|---|
| `I_b = int_0^1 h(t)h(1-t)dt`, `h = e^{-1/t}` | 210, 2347 | `7.0299e-3` | `0.0070298584066` | MATCH |
| `C_rho = 2e^{9/2}/I_b` | 870 | `<= 2.6e4` | `25609.9415` | MATCH |
| `C_rho^2` | 389, 1105, 3375 | `6.56e8` | `6.55869104e8` | MATCH |
| proportional taper, `m_{0.9}(v_eta)` at `eta=0.2` | 240 | `1.5038` | `1.5038037` | MATCH |
| `m(0.9) = 1/0.9 + 0.9/3` | 240 | `1.4111` | `1.4111111` | MATCH |
| A5 `eps0* ` (sharp criterion for all `log q >= 3`) | 369, 2626 | `1.509810` | `1.5098104` | MATCH |
| A5 failure band at `eps0 = 2` (in `log q`) | 2621 | `[7.06, 32.18]` | `[7.0555, 32.1790]` | MATCH (rounded outward) |
| A5 band upper end in `log10 q` | 369 | `10^{13.98}` | `10^{13.9749}` | MATCH (round-up) |
| A5 `X >= 2` threshold, all `eps0 <= 2` | 370 | `log q > 3.34` | root `3.1122` (eps0=2), `3.2763` (0.5), `3.3437` (0.1), `3.3629` (eps0 -> 0) | **MISMATCH** (see M1) |
| A6 limit `D_0/T` at `eps0 = 0` | 374, 453 | `(3/8)^2 = 9/64 = 0.1407` | `0.140625` | MATCH (round-up) |
| Part II `D_0` coefficient at `lambda = 2-delta` | 2255 | `0.57 l^2` | `0.5625 l^2` | MATCH (round-up) |
| Part I `D_0` coefficient | 2256, 2260 | `0.14 l^2` | `0.140625 l^2` | MATCH |
| `q_0(0.5)`, binding A8 | 387 | `10^{3356.95}` (`10^{3357}`) | `10^{3356.95308}` | MATCH |
| `q_0(1)`, binding A7 | 390 | `10^{169.45}` (`10^{170}`) | `10^{169.44675}` | MATCH |
| `q_0(2)`, binding A7 | 391 | `10^{77.14}` (`10^{78}`) | `10^{77.13556}` | MATCH |
| A8 root at `eps0 = 1` | 404 | `10^{47.42}` | `10^{47.41787}` | MATCH |
| A8 root at `eps0 = 2` | 404 | `10^{6.77}` | `10^{6.77010}` | MATCH |
| superseded `8pi` A8 root at `eps0 = 0.5` | 402 | `10^{914}` | `10^{913.7347}` | MATCH (round-up) |
| squares of the exact roots | 421 | `10^{6713.91}`, `10^{338.89}`, `10^{154.27}` | `6713.90615`, `338.89351`, `154.27112` | MATCH |
| rounded squares | 419, 420 | `10^{6714}`, `10^{339}`, `10^{155}` | round-ups of the above | MATCH |
| crossover `16pi(log q)^{-eps0} = (2/3)/loglog q` | 448, 449 | `10^{6.137}`, `10^{200.961}`, `10^{477768.96}` | `6.136964`, `200.960949`, `477768.963521` | MATCH |
| rounded crossovers | 446, 447 | `10^{7}`, `10^{201}`, `10^{477769}` | round-ups of the above | MATCH |
| off-diagonal rate constant | 357, 433, 505, 1445–1451 | `16pi` | `2pi * 8(log q)^3/(Tl) = 16pi (log q)^{-eps0}`, symbolic identity | MATCH |
| crossover criterion constant | 445 | `16pi * 3/2 = 24pi` | `75.398224`; identity exact | MATCH |
| degraded bound at `eps0 = 0` | 454 | `2 - 9/16 - 4/3 = 0.104` | `0.1041667` | MATCH |
| vacuity of the degraded bound | 455 | `D_0/T >= 1/6` | `2 - 4/6 - 4/3 = 0` exactly | MATCH |
| `H >= 0.5` threshold (loglog) | 464 | `5.37` | `5.37228` | MATCH (3 s.f.) |
| `H >= 0.5` threshold (log10 q) | 464 | `10^{93.5}` | `10^{93.5269}` | **MISMATCH** (see M2) |
| `H >= 0.6044` threshold | 466 | `12.15`; `10^{81905}`; exact `81904.13` | `12.14734`; `81904.1262` | MATCH |
| `H >= 2/3 - 0.01` threshold | 468–470 | `68.16`; `10^{10^{29.24}}`; `1.7276e29 = 10^{29.238}` | `68.15574`; `1.727616e29`; `10^{29.23742}` | MATCH |
| `5/6` vacuity | 477 | `(9 - sqrt69)/2 = 0.3467` | `0.34668807`, and `(3 - m)/2 = 0` there | MATCH |
| `H'(1)`, and the `1/3` rate of the `5/6` variant | 439, 475 | `2/3`, `(1/3)/loglog q` | `H'(lambda) = 1/lambda^2 - 1/3`, `H'(1) = 2/3`; series exact | MATCH |
| `H_2(lambda) = 1 - 1/(3 lambda^2)` from `m_F` | 2126–2131 | `2/3` at 1, `11/12` at 2 | sympy: `m_F = 1 + 1/(3 lambda^2)`, exact | MATCH |

## Section 3 — the tail lemma and Corollary 3.5

| constant | tex line | printed | recomputed | verdict |
|---|---|---|---|---|
| `F(D)/F(D+1) <= 4e^{2/3}`, absorbed as `<= 8` | 968 | `4e^{2/3}` | `7.790936 <= 8` | MATCH |
| combined exponent | 1090–1100 | `X^{1/2} e^{-2c_rho sqrt(D_0)} = e^{-lambda eps0 l/8}` | symbolic identity, exact | MATCH |
| `lambda >= 8/9` threshold | 1115 | `q >= e^{e^9} ~ 10^{3519}` | `10^{3519.1246}` | MATCH |
| `lambda >= 1/2` threshold | 1122 | `e^{e^2} > 1617` | `1618.178` | MATCH |
| crude Gevrey exponent | 888, 2352 | `2/sqrt18 = 0.4714` | `0.4714045` | MATCH |

## Section 4 — the diagonal lemma and the (G3)(b) archimedean constant

| constant | tex line | printed | recomputed | verdict |
|---|---|---|---|---|
| `m(l1) - m(l) = ((2log2-1)/L)(1 - lambda l1/3)` | 1353–1356 | identity | verified to 40 digits at three `(lambda, l)` | MATCH (exact) |
| its value at `log q = 100` | 1357 | `3.7e-3` | `3.660e-3` (eps0=0), `3.583e-3` (0.5), `3.510e-3` (1), `3.371e-3` (2) | **MISMATCH** (see M3) |
| margin `1/loglog q` at `log q = 100` | 1358 | `0.217` | `0.217147` | MATCH |
| the "factor ~ 60" | 1357 | `~60` | `59.3` (eps0=0) to `64.4` (eps0=2) | MATCH |
| `|Re psi(1/4+kappa/2+i tau/2) - log(|tau|/2)|/(2pi)` for `|tau|>=1` | 1957 | `<= 0.02980 tau^{-2}` | sup `= 0.029804807202` at `tau=1, kappa=0` | **MISMATCH** (see M4) |
| the same at `kappa = 1` | 1957 | (sup over both parities at `kappa=0`) | `0.013328562` at `tau=1` — the claimed maximiser is right | MATCH |
| asymptote | 1959 | `-tau^{-2}/(48pi)`, both parities | `-0.0066314560`, identical for `kappa = 0, 1` (coefficient `2a^2 - 2a + 1/3 = -1/24` at both `a = 1/4, 3/4`) | MATCH |
| `psi(1/4)` | 2589 | `-gamma - 3log2 - pi/2 > -4.23` | `-4.22745353` | MATCH |
| the downstream form used in B.3 Step 6 | 1963 | `<= tau^{-2}` | `0.0298 <= 1`, holds with a factor 33 to spare | MATCH |

## Appendix A — the Gevrey constants

| constant | tex line | printed | recomputed | verdict |
|---|---|---|---|---|
| `k!(9k)^k e^{-k} <= (k!)^2 9^k` via `k^k <= e^k k!` | 2338–2342 | inequality | exact; checked `k = 1..200` | MATCH |
| disc supremum and the crude replacement | 2334–2337 | true sup `e^{-2/(3t)}` at `z=3t/2`; crude `Re(1/z) >= 2/(9t)` | `min Re(1/z) = 2/(3t)` on `|z-t|=t/2`; `2/3 >= 2/9` | MATCH |
| margin of the Cauchy bound against the exact `P_k` recursion | 2344 | `>= 16x` for `k <= 16` | min margin `16.6254` at `k = 1`; grows to `1.5e12` at `k = 16` | MATCH |
| A.3 measured transform fit | 2361 | `e^{2.85 - 1.444 sqrt(beta)}`, `R^2 = 0.995` | `e^{2.88 - 1.529 sqrt(beta)}`, `R^2 = 0.99986` (beta in [20,400]); slope drifts `1.559 -> 1.511` with the fit window | **MISMATCH** (see M5) |
| "conservative by a factor ~2.2" | 2362 | `~2.2` | `1.444/(2/3) = 2.166`; from my slope `2.29` | MATCH |
| Lean declaration counts (163 / 1063), file list | 2364–2380 | — | out of scope of a constants audit; covered in Phase 0 | NOT RECOMPUTABLE |

## Appendix B — Lemma F and the (R1) accounting

| constant | tex line | printed | recomputed | verdict |
|---|---|---|---|---|
| `Bbar(tau) <= (1/2pi + 1/pi) l` on `|tau| <= 2T` | 2473, 3534 | `0.478 l` | `0.47746483 l` | MATCH (round-up) |
| its square | 1729, 1824, 2473, 2745, 3534 | `0.229 l^2` | exact `0.22797266`; `0.478^2 = 0.22848400` | MATCH (round-up of the rounded value; conservative) |
| sharp form with `L^2/2` | 2474 | `0.385 l` | `0.38423402 l` | MATCH (round-up) |
| its square | 2475 | `0.148 l^2` | `0.14763578` | MATCH (round-up) |
| `1/2pi`, `1/pi` | 2604, 2605 | `0.15916`, `0.31831` | `0.1591549`, `0.3183099` | MATCH |
| prime-power tail | 2541 | `sum_p log p/(p(p-1)) < 0.7554` | `0.75536651` (to `p <= 10^7`, tail `< 1.7e-6`) | MATCH |
| `sum_{n<=x} Lambda(n)/n <= log x + 2`, `2 <= x <= 10^6` | 2542 | holds | max of `sum - log x` is `-0.34657` at `x = 2`; margin `>= 2.347` | MATCH |
| "range `x < 319` by direct evaluation" | 2543 | `319` | RS62 Thm 6's own validity range, not a computed quantity; numerically the bound holds on both sides (`-0.5576` at 318, `-0.5607` at 319) | NOT RECOMPUTABLE (citation hypothesis) |
| `sum_{n<=X} Lambda(n)^2/n <= L(L+2)`, `X <= 10^6` | 2446, 2540 | holds | holds everywhere; tightest slack `1.6265` at `X = 2` | MATCH |
| sharp form `L^2/2 + O(L)` | 2543 | `L^2/2 + O(L)` | at `X = 10^6`: `(LHS - L^2/2)/L = -0.114` | MATCH |
| `psi(x) < 1.03883 x`, max at `x = 113` | 2892 | `1.03883`, `x = 113` | `max psi(x)/x = 1.03882058` at `x = 113` | MATCH (round-up) |
| `sum Lambda(n)/sqrt n < 2.08 sqrt X` | 2891, 2902, 2936 | `2.08` | `2 * 1.03883 = 2.07766`; partial-summation identity exact; empirical max ratio `1.9977` | MATCH |
| the `O_2` constant | 2902 | `(2.08)^2/(pi log 2) < 2` | `1.98678712` | MATCH |
| the `O_1` composite constant | 2946–2951 | `6 b L`, then `6.3` | `(4/2pi^2)(3pi/2)(pi bL)(2) = 6bL` exact; `6 * 1.03883 = 6.23298` | MATCH (round-up) |
| inner product-frequency bound | 2900 | `2/log 4 = 1/log 2` | `1.44269504` | MATCH |
| spacing input `delta_n^{-1} <= 2n` | 2929–2935 | inequality | `log(1+1/n) >= 1/(2n)` verified `n <= 10^6` | MATCH |
| parity coefficient | 2988 | `2/(q-3) <= 3/(q-2)`, `q >= 5` | holds, equality at `q = 5` | MATCH |
| Montgomery–Vaughan constant `3pi/2` | 2938 | `3pi/2` | imported constant (MV 1974 Thm 2) | NOT RECOMPUTABLE (literature) |

## Appendix C — the hybrid large sieve

| constant | tex line | printed | recomputed | verdict |
|---|---|---|---|---|
| `K^2 T_0` coefficient at `h = 1/(5T_0)` | 3117 | `15.9191` | `pi(1/5)/sin^2(1/5) = 15.919089` | MATCH |
| `X` coefficient at `h = 1/(5T_0)` | 3123 | `15.6589` | `2pi(1/5)(e^{2/5}-1)/sin^2(1/5) = 15.658802` | MATCH |
| both `< 16` | 3124 | `< 16` | `15.9191 < 16` | MATCH |
| method optimum | 3126 | `~15.7103` | `15.710299` | MATCH |
| optimising `hT_0` | 3127 | `~0.202733` | `log(3/2)/2 = 0.2027326` (the exact crossing `e^{2u} = 3/2`); numerical min of the max confirms | MATCH |
| remark (ii), support `[1,N]` | 3131 | `7.829 < 8` | `pi(1/5)(e^{2/5}-1)/sin^2(1/5) = 7.829401` | MATCH |
| remark (iv), the sharp Selberg form is necessary | 3141 | fails for `K <= 14` | `f1(1/5)(1+1/K^2) <= 16` needs `K >= 14.0267`; `K=14` gives `16.000309 > 16`, `K=15` gives `15.98984` | MATCH |
| `C_0 = e^gamma` | 3161 | `<= 2` | `1.78107242` | MATCH |
| instantiation `16(8k^2T + X) = 128k^2T + 16X`; `128/256/32` | 3165–3172 | — | exact arithmetic and geometric sums | MATCH |
| `1/varphi(k) <= C_0 loglog(4k)/k` (RS62 Thm 15) | 3160 | — | imported; only `C_0 <= 2` is numerical, checked above | NOT RECOMPUTABLE (literature) |

## Appendix D — the Montgomery–Taylor variant

| constant | tex line | printed | recomputed | verdict |
|---|---|---|---|---|
| `1/sqrt2` | 3206 | `0.70710` | `0.70710678` | MATCH |
| `cos(1/sqrt2)` | 3207 | `0.760244` | `0.760244597` | MATCH |
| `M_0 = cosh(4/5)^{1/2}` | 3280 | `1.1564752` | `1.1564752251` | MATCH |
| `pi/2 - 1/sqrt2 > 4/5` | 3282 | `0.863690` | `0.863689546` | MATCH |
| `A = 5 sqrt2 lambda/(4L)` | 3293 | `<= 1.767767/L` | `1.7677670/L` | MATCH |
| `A/9` at `L >= 6` | 3299, 3327 | `0.0328`, `0.0327364` | `0.0327364251` | MATCH |
| `kappa_ramp` | 3331 | `<= 1.041536` | `1.0415354560` | MATCH (round-up, 1 ulp) |
| `Xi_1` | 3349 | `<= 6.90e-3` | `6.8992815e-3` | MATCH |
| `Xi_{n+1}/Xi_n = A/(9n)` | 3346 | `<= 0.033` | `0.032736` | MATCH |
| `kappa_MT = kappa_ramp(1+Xi_1)` | 3352 | `<= 1.048722 < 1.05` | `1.0487213024` | MATCH (round-up, 1 ulp) |
| `C_rho^{MT}` | 3371 | `<= 2.7e4` | `26857.69` | MATCH |
| `(C_rho^{MT})^2` | 3372, 3587 | `7.24e8`, factor `1.1025` | exact `7.2134e8` (`kappa_MT^2 = 1.099816`); the printed pair is `1.05^2 = 1.1025` times `6.56e8 = 7.2324e8` | MATCH (conservative; derived from the rounded `kappa_MT <= 1.05`) |
| "moves by 5%" | 3301 | `5%` | `4.87%` | MATCH |
| `||rho_B'||_inf = e^{-4}/I_b` | 3252 | `2.6054` | `2.6054065` | MATCH |
| `int|rho''| = 4||rho_B'||_inf` | 3253, 3259 | `<= 10.43` | `10.421626` | MATCH (round-up) |
| `int|(rho^2)''|` | 3255, 3261, 3264, 2155 | `<= 31.3` | `31.264878` | MATCH (round-up) |
| `||phi_MT''||_1` | 3259 | `10.43 + 15.5/L <= 13.1` (`L>=6`) | Leibniz assembly (ramps `2w`, flat `L-2w`): `10.4216 + 15.4055/L`; `= 12.9892` at `L=6` | MATCH |
| `||(phi_MT^2)''||_1` | 3261 | `31.3 + 7.7/L <= 32.6` (`L>=6`) | `31.2648 + 7.6569/L`; `= 32.5410` at `L=6` | MATCH |
| "`c_rho` moves by 4%" | 3267 | `4%` | `4.08%` | MATCH |
| `m*(1) = 1/2 + (1/sqrt2)cot(1/sqrt2)` | 3414 | `1.3274992963` | `1.3274992963206` | MATCH |
| `H*(1)` | 3421, 3450, 3601 | `0.6725007037` / `0.6725007` | `0.67250070368` | MATCH |
| `(3 - m*(1))/2` | 3423, 3452 | `0.8362503518` / `0.8362503` | `0.83625035184` | MATCH |
| `(H*)'(1) = (1/2)cot^2(1/sqrt2)` | 3424, 3455, 3601 | `0.6847550854` / `0.684755` | `0.68475508541` | MATCH |
| `m_lambda` rate constant, MT at `lambda = 1` | 3431 | `0.704570/L` | Richardson from `L = 800..6400`: `0.7045698` | MATCH |
| `m_lambda` rate constant, MT at `lambda = 0.9` | 3431 | `0.847935/L` | `0.8479355` | MATCH |
| `m_lambda` rate constant, flat profile | 3432 | `0.6429136/L` | `0.6429136` | MATCH |
| `m(1) - m*(1) = H*(1) - 2/3` | 3435, 3605 | `0.0058341` / `0.0058` | `0.0058340370` | MATCH (round-up, 1 ulp) |
| `a -> sqrt2 sin(1/sqrt2)` | 3560 | `0.9187253` | `0.91872537` | MATCH |
| `a` at `L = 6` | 3562 | `0.7636` | `0.763627` | MATCH |
| `a >= 1/2` threshold | 3563 | `L >= 2.3745` | root `L = 2.37447` | MATCH (round-up) |
| `1/a` at `L >= 6` | 3565 | `<= 1.31` | `1.3095` | MATCH |
| `b -> 1/2 + sin(sqrt2)/(2 sqrt2)` | 3575, 1385 | `0.8492280` / `0.84923` | `0.84922800` | MATCH |
| A7 shift, `eps0 = 1` | 3592 | `10^{169.45} -> 10^{169.88}` | with the printed `7.24e8`: `10^{169.88317}`; with the exact `kappa_MT^2 C_rho^2`: `10^{169.86689}` | MATCH |
| A7 shift, `eps0 = 2` | 3593 | `10^{77.14} -> 10^{77.35}` | `10^{77.35559}` (printed constant) / `10^{77.34739}` (exact) | MATCH |
| shift heuristic | 3590 | `Delta log10 q ~ 0.43/eps0` | actual root shifts `0.4364` (`eps0=1`), `0.2200` (`eps0=2`) | MATCH |
| `(H*)'(1) - H'(1)` | 3605 | `0.0180884` | `0.0180884187` | MATCH |
| the A8 crossover ratio | 3605 | `3.1006` | exact `3.100498`; from the printed rounded pair `3.100603` | **MISMATCH** (see M6, 5th s.f.) |
| the A8 crossover modulus | 3606, 3610 | `q > 10^{9.65}` | `10^{9.64525}` | MATCH (round-up) |
| `H(lambda(q)) = 0.6666667 - 0.6666667/loglog q` | 3601–3602 | `0.6666667` | `2/3` | MATCH |
| ceiling gap `0.6819 - 2/3` | 3486 | `0.0152` | `0.0152333` | MATCH |
| ceiling gap `0.6819 - H*(1)` | 3488 | `0.0094` | `0.0093993` | MATCH |
| the ceiling `0.6819` itself | 3485 | `<= 0.6819` | cited from `[AF26, §7.2]`; interval-arithmetic form-factor enclosure, not reproducible here | NOT RECOMPUTABLE (literature) |
| plateau optimisation gain | 3483 | `~0.08/L^2` | the constrained variational problem (what is held fixed on the ramp, what varies) is stated only in `window-hunt.md` §6, not in the tex | NOT RECOMPUTABLE (setup underdetermined in the tex) |
| `||phi_MT'||_1 = ||(phi_MT^2)'||_1 = 2` | 3245 | `2` | total variation of a monotone profile from 1 to 0, exact | MATCH |

## Literature and attribution figures (not arithmetic)

| figure | tex line | verdict |
|---|---|---|
| `56%`–`60.44%` (Conrey–Iwaniec–Soundararajan, Sono) | 127, 600 | NOT RECOMPUTABLE (literature) |
| `38.2%` (Dickinson) | 133 | NOT RECOMPUTABLE (literature) |
| `41%` (the source's earlier constant) | 153 | NOT RECOMPUTABLE (literature) |
| `67.25%` (the source's optimised-window constant) | 153 | MATCH — it is `H*(1) = 0.6725007`, recomputed above |
| hostile-referee credence `~0.4` | 2119 | NOT RECOMPUTABLE (attribution) |
| blind-protocol line counts (1150, 847, 854) | 2144, 2054 | NOT RECOMPUTABLE (process record) |
| Lean counts 163 / 1063 / 162 / 42 nodes / 18 | 55, 2036, 2364 | NOT RECOMPUTABLE here (Phase 0 checked the build) |
| `C_HLS = 16` module ledger placeholders `16/32/4` | 3172 | MATCH (arithmetic verified above) |

---

## Finite-q verification of Lemma 4.4 and Lemma F

`scripts/finite_q.py`. All primes `5 <= q <= 2000` (301 primes), at
`X = floor((q-1)/2)` and also at `X = floor((q-1)/4)` and `X = floor(sqrt q)`.

| claim (tex) | result |
|---|---|
| A5 / Lemma 4.4 cases (i)–(iii): the classes `m = +-n (mod q)`, `m != n`, are empty on the `Lambda`-support of `[1,X]^2` (lines 331–341, 1416) | **HOLDS** for every `(q, X)` tested — no exceptions |
| case (iv): `mn >= q-1` on `mn = +-1 (mod q)` for `(m,n) != (1,1)` (line 1466) | **HOLDS** for every `(q, X)` tested |
| case (iv)(a): at most one `Lambda`-weighted `m` in `[1,X]` with `m^2 = +-1 (mod q)`, and it satisfies `m^2 >= q-1` (lines 1497–1504) | **HOLDS** for every `(q, X)` tested. The class is non-empty as the tex says: `q=5, m=2`; `q=17, m=4`; `q=41, m=9` all appear |
| case (iv) fiber count: `sum_{m<=X} 1/r_sigma(m) <= (X/q + 1)(2 + log q)`, each sign (line 1487) | **HOLDS** for every `(q, X, sigma)`. Tightest: ratio LHS/RHS `= 0.36664` at `q = 359`, `X = 179`, `sigma = +1` (LHS `4.3314`, RHS `11.8140`) — the bound has a factor `2.7` of slack throughout |

**The same-sign class total.** `S_q := sum a_m a_n * 2/log(mn)` over the
`mn = +-1 (mod q)` classes with the `m^2 = +-1` diagonal included,
`a_n = Lambda(n)/sqrt n`, at `X = floor((q-1)/2)`:

- `max_q S_q/(log qX)^3 = 2.8389e-2` at `q = 5` (runners-up `2.459e-2` at `q=7`,
  `1.502e-2` at `q=11`, `8.172e-3` at `q=13`) — the ratio is decreasing in `q`
  and is `< 4e-3` for every `q >= 47`.
- `max_q S_q/((log X)^2 (log q)^{1/2}) = 5.6860e-1` at `q = 5`, and
  `< 7e-2` for every `q >= 47`.
- `S_q` itself is bounded, not growing: the largest values in the range are
  `1.2553` (`q=47`), `1.2310` (`q=223`), `1.1875` (`q=353`), `1.1613`
  (`q=643`). `S_q > 0` for all 301 primes.

Both normalisations are therefore comfortably `O(1)` over the whole range, with
the maximum at the smallest admissible modulus and monotone decay after it —
consistent with the lemma's `(log qX)^3` third term being an over-estimate at
accessible `q`, and with the diagonal's own `(log q)^2 q^{-1/2}` bound.

**Lemma F(i)–(iii), brute force over the full character group.** For
`q = 101` and `q = 211`, at `X = floor((q-1)/2)` and `X = floor((q-1)/4)`, and
at `tau = 0` and `tau = 3.7`, the average `avg_chi |S_chi(tau)|^2` was computed
by enumerating all `q-2` non-principal characters (via a primitive root) and
compared with the closed forms:

| identity | agreement |
|---|---|
| (i) full family: `(q-1)/(q-2) sum Lambda^2/n - (q-2)^{-1}|sum Lambda n^{-1/2-i tau}|^2` | exact to `<= 1.1e-13` in all 8 cases |
| (ii) odd block `= sum Lambda(n)^2/n` exactly (`tau`-free) | exact to `<= 9.3e-14`; block size `(q-1)/2`, as stated |
| (ii) even block `= (q-1)/(q-3) sum Lambda^2/n - 2(q-3)^{-1}|...|^2` | exact to `<= 1.1e-13`; block size `(q-3)/2`, as stated |
| (iii) `sum_{n<=X} Lambda(n)^2/n <= L(L+2)` | holds in all cases (e.g. `9.7648 <= 30.9673` at `q=211`, `X=105`) |

The `tau`-independence asserted in (ii) for the odd block is visible directly:
the odd-block average is the same number at `tau = 0` and `tau = 3.7`.

---

## The six mismatches

**M1 — `log q > 3.34` for A5's `X >= 2` half (line 370), "for every
`eps0 <= 2`".** The root of `lambda(q) l = log 2` decreases in `eps0`:
`3.3629` as `eps0 -> 0+`, `3.3437` at `eps0 = 0.1`, `3.2763` at `eps0 = 0.5`,
`3.2091` at `eps0 = 1`, `3.1122` at `eps0 = 2`. So `3.34` is correct for the
tabulated `eps0 in {0.5, 1, 2}` but not uniformly over `eps0 in (0, 2]`; the
supremum is `3.3629`. Discrepancy `0.023` in `log q`. Non-binding: A1–A4
already require `log q >= 9.2`, and the text itself says the condition "never
binds". Fix: `3.37`, or restrict the claim to `eps0 >= 0.5`.

**M2 — `q >= 10^{93.5}` for `H(lambda(q)) >= 0.5` (line 464).** The exact
requirement is `log10 q >= 93.5269`, so `10^{93.5}` is rounded **down**. Read
strictly as the necessary condition the word "needs" states, it is true; read
as the threshold the sentence is delivering, it is `0.027` short in `log10 q`
and `q = 10^{93.5}` does not give `H >= 0.5`. It is also inconsistent with its
two sibling rows in the same sentence, which round up and name the exact
requirement (`10^{81905}` for `81904.13`; `10^{10^{29.24}}` for `10^{29.238}`).
Fix: `10^{93.53}`, or add the exact figure as the siblings do.

**M3 — `3.7e-3` for `m(lambda_1) - m(lambda)` at `log q = 100` (line
1357).** With `l = log(qT/2pi)`, `T = (log q)^{2+eps0}` the value is
`3.660e-3` at `eps0 = 0`, `3.583e-3` at `eps0 = 0.5`, `3.510e-3` at
`eps0 = 1`, `3.371e-3` at `eps0 = 2`. Only `eps0 = 0` — excluded by the
theorem's hypothesis — rounds to `3.7e-3`. The error is in the conservative
direction (the printed figure over-states the correction it is dismissing) and
the accompanying claim "a factor `~60` below `0.217`" holds at every `eps0`
(`59.3` to `64.4`). Fix: state the `eps0` and print `3.5e-3` (`eps0 = 1`).

**M4 — `0.02980 tau^{-2}` for the archimedean deviation (line 1957).** The
supremum over `|tau| >= 1` and `kappa in {0,1}` is
`0.0298048072019`, attained at `tau = 1`, `kappa = 0` — exactly where the tex
says it is attained — so the printed `0.02980` is a round-**down** and is not
an upper bound; it is exceeded by `4.81e-6` (relative `1.6e-4`). Fix:
`0.02981`. Nothing downstream is affected: B.3 Step 6 consumes only the
crude `<= tau^{-2}`, which holds with a factor 33 to spare.

**M5 — the A.3 measured fit `e^{2.85 - 1.444 sqrt(beta)}`, `R^2 = 0.995`
(line 2361).** Recomputing `J(beta) = int_0^1 rho_B'(y) e^{-i beta y} dy` for
the article's own integral-of-bump ramp by 160 000-node composite
Gauss–Legendre and fitting the envelope of `|J|` over its local maxima gives
`e^{2.882 - 1.529 sqrt(beta)}` with `R^2 = 0.99986` on `beta in [20, 400]`
(and `1.559` on `[20,200]`, `1.511` on `[100,400]` — the slope is fit-window
dependent, so a pure `e^{-c sqrt(beta)}` is not the exact asymptotic shape).
The repository's own `gevrey_constants.py`, which reproduces `1.4442`, fits on
`beta in [100, 1800]` from a 2 000 001-point Simpson sum: above `beta ~ 400`
the true `|J|` is below `1e-12` and the measurement is at the
double-precision roundoff floor, which flattens the fitted slope. The
intercept `2.85` reproduces well (`2.59`–`3.19` across windows). Nothing
rigorous depends on this: the proved exponent is `2/3` and the sentence's
point — that `2/3` is conservative — is confirmed, with factor `2.29` rather
than `2.2`.

**M6 — the A8 crossover ratio `3.1006` (line 3605).** The exact value of
`((H*)'(1) - H'(1))/(H*(1) - H(1)) = 0.0180884187/0.0058340370` is
`3.100498`. The printed `3.1006` is what the two *rounded* printed numerators
and denominators give (`0.0180884/0.0058341 = 3.100603`), the round-up of the
denominator at its seventh digit doing the work. Discrepancy `1.0e-4`, fifth
significant figure. The consequence `q > 10^{9.65}` is unaffected (exact
`10^{9.64525}`).

---

## Summary (ten lines)

1. 133 distinct printed constants and numerical claims were recomputed from
   the tex's own definitions by independent code: **115 MATCH, 6 MISMATCH,
   12 NOT RECOMPUTABLE**.
2. Every threshold in Table 2 and every crossover reproduces to the printed
   digit, including the exact squares `10^{6713.91}`, `10^{338.89}`,
   `10^{154.27}` — which are *not* twice the rounded roots, and which check.
3. The Appendix D constants are the strongest part of the ledger: `m*(1)`,
   `H*(1)`, `(3-m*)/2`, `(H*)'(1)` all to 11 digits, and the three `O(1/L)`
   rate constants `0.704570`, `0.847935`, `0.6429136` reproduce to seven
   digits under Richardson extrapolation of an independently written window
   functional.
4. The ramp-convention number `1.5038` — previously only a repository claim —
   is confirmed: it is `m_{0.9}` of the proportional-taper profile at
   `eta = 0.2`, `= 1.5038037`.
5. Appendix C is exact throughout, including the two structural claims:
   the optimum sits at the crossing `e^{2hT_0} = 3/2`, and the weaker Selberg
   form really does fail at `K = 14` and hold at `K = 15`.
6. All four counting claims of Lemma 4.4 hold at every prime `5 <= q <= 2000`
   at three values of `X`; the fiber bound has a factor `2.7` of slack, and
   the same-sign class total is `O(1)` under both normalisations, maximal at
   `q = 5` and decaying.
7. Lemma F(i)–(ii) verify as **exact identities** to `1.1e-13` under
   brute-force enumeration of the full character group at `q = 101, 211`, at
   two `X` and two `tau`, including both parity blocks and their sizes.
8. Four of the six mismatches are last-digit rounding defects that go the
   wrong way against the document's own stated round-up convention (M1, M2,
   M4, M6); M3 is a value computed at an `eps0` the theorem excludes, in the
   conservative direction, and M5 is an empirical fit measured off a
   roundoff-contaminated range.
9. **M4 is the only one that makes a printed inequality false as stated**
   (`0.02980` is not an upper bound for a supremum of `0.0298048`); it should
   read `0.02981`. Nothing downstream consumes it.
10. Recommended edits, all one-token: `3.34 -> 3.37` (line 370),
    `10^{93.5} -> 10^{93.53}` (464), `3.7\cdot10^{-3} -> 3.5\cdot10^{-3}`
    with `eps0 = 1` named (1357), `0.02980 -> 0.02981` (1957),
    `3.1006 -> 3.1005` (3605); and the A.3 fit slope (2361) re-measured off
    a roundoff-free range or the sentence softened.
