# Chain audit C — the averaged second moment, end to end

Manuscript: `latex/family-theorem.tex`, Version 2.4.7-draft, build 8cf25ff.
Auditor: Claude (Fable 5.1), 6 September 2026. Mode: one quantity followed end
to end, rewritten as a derivation with every constant and cited input, every
mismatch reported. Nothing in the manuscript was edited.

Quantity: `avg_chi ||Ghat_chi||_F^2`, the claim
`avg_chi ||Ghat_chi||_F^2 = m(lambda) avg N (1 + o(1))`, `m(lambda) = 1/lambda + lambda/3`,
and the complete list of error terms this feeds into the `O(1/log q)` remainder
of the explicit display of Section 1.

Sources checked at source: `latex/2608.13637v1.pdf` (AF26 v1),
`external-review/alpoge-furman-2608.13637v2.pdf` (AF26 v2),
`claude-2026-more-than-two-thirds.pdf` (the preprint, `\cite{paper}`; the
Section-5 numbering (5.6), (5.7), (5.10), (5.12)-(5.13), Lemma 5.4,
Props 5.5-5.7, Remark 5.9 is this file's).

Line numbers below refer to `latex/family-theorem.tex` at build 8cf25ff.

---

## Part 1. The chain as a derivation

Notation as in Section 1: `T = (log q)^{2+eps0}`, `l = log(qT/2pi)`,
`lambda = 1 - 1/loglog q`, `L = lambda l`, `X = e^L`, `w = 1`,
`a = L^{-1} int phi^2`, `b = L^{-1} int phi^4`, `Ghat = G/(aL^2)`,
`ell_1 = l + 2 log 2 - 1`, `lambda_1 = L/ell_1`, `c_0 = 2 log 2 - 1 = 0.386294`,
`avg N = (T/2pi) ell_1 + O(l)` (Lemma 4.1, Step 2; Riemann-von Mangoldt).

Three scales occur and must be kept apart. Every mismatch found below is a
scale mismatch or an omission, never a wrong constant inside one scale.

| scale | object | main term | relation |
|---|---|---|---|
| S1 (double integral) | `(aL^2)^2 ||Ghat||_F^2 = ||G||_F^2 = iint K^2 nu nu'` (source (5.6)) | `L^2 Mbar ~ (b/2pi) L^3 T l^2` | S1 = `L^2` x S2 |
| S2 (the reduced second moment) | `M = iint_{I x I} Phi(tau-tau')^2 nu nu'` (source (5.8)/(5.10), `tr Gtilde^2` in the preprint's units) | `Mbar ~ (b/2pi) L T l^2`, i.e. `a^2 L^2 m(lambda) avg N` | S2 = `a^2 L^2` x S3 |
| S3 (the certificate) | `||Ghat||_F^2 = M/(a^2 L^2) + (E_1+E_2)/(aL^2)^2` | `m(lambda) avg N` | the scale of `avg N`, `tr Ghat`, Lemma 3.2 |

**Step 0 (S1, exact).** Per character, `||G_chi||_F^2 = iint_{R^2} K(tau,tau')^2
nu_chi(tau) nu_chi(tau') d tau d tau'` with `K = sum_{k<d} phihat(tau-tau_k)
phihat(tau'-tau_k)`, `K_infty = L Phi(tau-tau')`, `Phi = (phi^2)^hat`. Checked
against the preprint's (5.6) (`L^2 tr Gtilde^2 = sum G_kl^2`, `Gtilde = G/L`) and
AF26 v1 §5.2 (`(aL^2)^2 ||Gtilde+Etilde||_HS^2 = iint K^2 nu nu'`): identical.
Section 6's opening display transcribes it correctly.

**Step 1 (S1 -> S2, the end effects (R2)).** `||G||_F^2 = L^2 M + E_1 + E_2`,
`E_1 = iint_{I x I}(K^2 - K_infty^2) nu nu'`, `E_2 = iint_{(I x I)^c} K^2 nu nu'`
(B.6, = the preprint's Lemma 5.4 proof). Averaged, with the majorant
`|avg_chi nu_chi(tau) nu_chi(tau')| <= Bbar(tau) Bbar(tau')`, `Bbar_I^2 <= l^2/4`
(Lemma F(iv), `l >= 60`):
`|Ebar_1| << C_2 L^3 Bbar_I^2 Psi_0`, `|Ebar_2| << L^3 Bbar_I^2 Psi_0 log T`.
Relative to `L^2 Mbar ~ (b/2pi) L^3 T l^2`:
`(Ebar_1+Ebar_2)/(L^2 Mbar) << C_2 Psi_0 (log T)/T`. With `Psi_0 ~ log L ~ loglog q`
(asymptotically) and `log T = (2+eps0) loglog q` this is the printed
`(2+eps0)(loglog q)^2 (log q)^{-(2+eps0)}`. Transcription onto S3: a relative error
of `||Ghat||_F^2` is a relative error of `m(lambda) avg N`, same order. CORRECT as an
order; the implied constant is `C_2 Psi_0`-sized and is discussed in Finding 6.
The source's printed `l` in `|E_2| << L^3 B^2 l log L` is produced as `log T` in its
proof (`<= 2B(Psi_0 + c_rho L log T)`, preprint p.16); the manuscript's claim to that
effect is verified at source.

**Step 2 (S2, the evaluation of Mbar).** `nu_chi = mu_kappa + P_{X,chi}`, no pole term.
`Mbar = avg M[mu,mu] + avg M[P,P] + 2 avg M[mu,P]`.

(R3) `avg_chi M[mu_kappa,mu_kappa] = 2 pi b L int_T^{2T} mu^2 + O(l^2 log L)
= (bLT/2pi) ell_1^2 (1 + O(l^{-2})) + O(l^2 log L)` (preprint Prop 5.5 = AF26 Prop 5.3,
per parity; parity difference `O(tau^{-2})`, Prop 7.3(b)). Verified: (2.10) gives
`int_T^{2T} mu^2 = (T/4pi^2) ell_1^2 (1+O(l^{-2}))`, and `2 pi b L x T ell_1^2/4pi^2 =
bLT ell_1^2/2pi`.

(R4) diagonal `m = n` of the `chi chibar` block, coefficient `[(q-1)-1]/(q-2) = 1`
exactly (Lemma 4.2): `D = (T/pi) sum_{n<=X} Lambda(n)^2 n^{-1} g(log n) + O(L^2 log L)`,
`g = phi^2 * phi^2` (preprint Prop 5.6 "D." = AF26 Prop 5.4). With the sandwich
`(L-2w)^3/6 + O(L^2) <= sum a_n^2 g(y_n) <= L^3/6 + O(L^2)` (preprint (2.16)+(5.2)):
`D = (TL^3/6pi)(1 + O(w/L) + O(1/L))`. Write `J_T := 2L^{-3} sum a_n^2 g(y_n)` (the
preprint's Remark 5.9), so `D = (TL^3/2pi) J_T + O(L^2 log L)`, `J_T = 1/3 + O(1/L)`.
Prime powers of `q`: void under A5. Lemma 4.3's display matches.

(R5)+Lemma 4.4, the classes `mn = +-1 (mod q)`: per pair, on S2,
`(1/2pi^2) a_m a_n |c^prod_{mn}| |int Phi(x)^2 n^{ix} int (mn)^{i tau'} d tau' dx|
<= (bL/pi)(1+O(1/q)) (2/log mn) a_m a_n` (Prop 7.2, verified from (5.10): the outer
`1/2pi^2` times `int Phi^2 = 2 pi b L`). The manuscript uses the lossier `2 pi b L`
(admitted factor `2pi^2`). Under `X < q/2`: `mn >= q-1 > X`, so `2/log mn < 2/L`, at most
one partner per `m`, involution `sigma`, AM-GM, Mertens:
`|class| <= 4 pi b sum_M a_m a_{sigma m} <= 4 pi b sum_{m<=X} Lambda(m)^2/m
<= 4 pi b L(L+2)` ON S2. Verified; the counting is sound. Classes `m = +-n`: empty
under `X < q/2`. Verified.

(R1) the `-(q-2)^{-1}`-weighted full sums: `|O_1| <= 6.3 L^2 X/(q-2)`,
`|O_2| < 2 XL/(q-2)` on S2 (B.7; Montgomery-Vaughan with `3pi/2`, Chebyshev `2.08`,
verified against preprint Prop 5.6 O_1/O_2 and Lemma 5.2). Relative to `Mbar`:
`<< X/((q-2) T l)`, `X/((q-2) T l^2)`; at `lambda(q)`, `X/q = exp(-(1+o(1)) log q/loglog q)`.

(R6) cross terms: under A5 only the `-(1+-1)/(q-1)` remainder survives;
`|avg M[mu,P]| << l sqrt X/(q-2)` on S2 (preprint Prop 5.7's `M[mu,P_X] << l sqrt X`
applied to the q-free density). Relative `<< sqrt X/(q L T l)`.

Collecting on S2:
`Mbar = (bLT/2pi) ell_1^2 (1+O(l^{-2})) + (TL^3/2pi) J_T + O(L^2 log L) + O(l^2 log L)
+ Theta_1 + O(L^2 X/q) + O(XL/q) + O(l sqrt X/q)`, `0 <= Theta_1 <= 4 pi b L(L+2)`.

**Step 3 (S2 -> S3, divide by `a^2 L^2`, then by `avg N = (T/2pi) ell_1 (1+O(1/T))`).**
`avg ||Ghat||_F^2 / avg N = a^{-2} [ b/lambda_1 + lambda_1 J_T ] (1 + O(1/T))
+ Theta_1/(a^2 L^2 avg N) + O(log L/(LT)) + [super-polylog] + [(R2)] + [tail]`.
Check at the limit: `a, b -> 1`, `J_T -> 1/3`: `1/lambda_1 + lambda_1/3 = m(lambda_1)`.
Against the preprint's §6 display `||Ghat||_F^2 <= (1/lambda_1 + lambda_1/3) N (1+O(E'_T))`
and Remark 5.9's exact factor `a^2(1+lambda_1^2/3)/(b + lambda_1^2 J_T)`: identical.

**Step 4 (the tail, S3).** `avg |tr Ehat| <= theta_0`,
`avg | ||Ahat||_F^2 - ||Ghat||_F^2 | <= 2 theta_0 (m avg N)^{1/2} + theta_0^2`;
relative to `avg N`: `O(theta_0/sqrt(avg N))`, `theta_0 = O((log q)^{-K})` (Cor. 3.5).

**Step 5 (assembly into Section 1's display).** From Lemma 3.2 averaged,
`avg s_1 >= 4 avg tr Ahat - 2 avg N(I') - avg ||Ahat||_F^2`, with
`avg tr Ahat >= avg N (1+O(T_q)) - theta_0`, `2 avg N(I') = 2 avg N (1 + (2D_0/T)(1+O(1/l)))`,
the return `avg N(I' \ I) = (2D_0/T)(1+O(1/l)) avg N`:
```
2/3 - avg N^s_0/avg N <= (2/3 - H(lambda))                 [explicit]
   + [m(lambda_1) - m(lambda)]                              = (c_0/L)(1 - lambda lambda_1/3)
   + [a^{-2}(b/lambda_1 + lambda_1 J_T) - m(lambda_1)]     = taper, ~ +1.03/L at lambda ~ 0.78
   + Theta_1/(a^2 L^2 avg N)                                <= 8 pi^2 b (L+2)/(a^2 L T l) (1+o(1))
   + 6 D_0/T                                                [explicit]
   + 4 T_q + (R2) + tail + O_1,O_2 + cross + O(l^{-2}) + O(log L/(LT)) + (D_0/T) O(1/l)
```
The identity `m(lambda_1) - m(lambda) = (c_0/L)(1 - lambda lambda_1/3)`: verified
symbolically (`1/lambda_1 - 1/lambda = c_0/L`, `lambda_1 - lambda = -c_0 lambda lambda_1/L`)
and numerically (identity = direct difference to 6 digits at four values of `eps0`).
Sign: positive, so `H(lambda_1) < H(lambda)` and the term is an additive loss charged
against `H(lambda(q))`, as the display now does. CORRECT.

### Table of every error term of the second moment (S3, relative to avg N)

Orders at `T = (log q)^{2+eps0}`, `lambda = lambda(q)`, `L ~ l ~ log q`.

| # | term | proved where | order | value at log q = 100 (eps0 = 0.5 / 1) | lands in the display | named in the "namely" list? |
|---|---|---|---|---|---|---|
| 1 | reconciliation `m(lambda_1)-m(lambda) = (c_0/L)(1-lambda lambda_1/3)` | Lemma 4.3 proof; Prop 7.3(c); Prop 5.1(h) | `1/log q`; `-> 0.2575/L` as `lambda -> 1` | 3.58e-3 / 3.51e-3 (3.66e-3 at eps0 = 0; printed "< 3.7e-3", "3.5e-3 at eps0 = 1": consistent) | `O(1/log q)` | yes |
| 2 | taper `a^{-2}-1` | Lemma 3.4 Step 1 (`a >= 1-2w/L`), A3 | `1/log q`; `(1-a)L = 1.1581` exactly for `rho_B` | `a^{-2}-1 = 2.7e-2` at L = 86 | `O(1/log q)` | yes ("a = 1-O(1/L)") |
| 3 | taper `b-1` | Section 4 notation paragraph (`b in [1-2w/L,1]`) | `1/log q`; `(1-b)L = 1.2872` | 1.5e-2 | `O(1/log q)` | yes |
| 4 | taper+arithmetic `J_T - 1/3` (g against the triangle, plus the `O(L)` of `sum Lambda^2/n = L^2/2+O(L)`) | only through the source's Remark 5.9, quoted in Lemma 4.3's proof; order never stated in the article | `1/log q`; `(1/3-J)L -> 1.158` (continuous part) | 1.3e-2 | `O(1/log q)` | **no** (Finding 3) |
| 2-4 net | `a^{-2}(b/lambda_1+lambda_1 J) - m(lambda_1)` | repository (`certificate-empirical-check.md` §3.3(b): `1.029 w/(lambda L)`) | `(1.029/lambda - 0.386 lambda)/L`, positive | +1.03/L = 1.2e-2 at lambda = 0.78; +0.65/L at lambda = 1 | `O(1/log q)` | (sign and size not stated) |
| 5 | (R2) end effects | Prop 7.1, B.6 | `(2+eps0)(loglog q)^2 (log q)^{-(2+eps0)}` with an undischarged constant `~ C_2 Psi_0` | order 5e-4 / 6e-5 times the constant (Finding 6) | `O(1/log q)` | yes |
| 6 | classes `mn = +-1` | Lemma 4.4, Prop 7.2, Prop 5.1(c) | **`8 pi^2 b (L+2)/(a^2 L T l) ~ (log q)^{-3-eps0}`** on S3; the manuscript prints `8 pi^2 lambda(lambda l+2)/T ~ (log q)^{-1-eps0}`, which is the S2 bound divided by an S3 main term | corrected 7.7e-6 / 7.5e-7 (with the lossy `2 pi b L`; 3.9e-7 / 3.8e-8 with `bL/pi`); printed 5.4e-2 / 5.5e-3 | printed as an explicit term; belongs inside `O(1/log q)` (indeed inside `O(1/T)`) | n/a (Finding 1) |
| 7 | classes `m = +-n`, `m != n` | Lemma 4.4, Prop 5.1(b) | 0 under A5 | 0 | -- | -- |
| 8 | prime powers of q in the diagonal | Lemma 4.3 | 0 under A5 (`X < q`) | 0 | -- | -- |
| 9 | `O_1` | B.7 | `<< X/((q-2)Tl)`, super-polylog | `~ q^{-0.22}` | `O(1/log q)` | no (harmless) |
| 10 | `O_2` | B.7 | `<< X/((q-2)Tl^2)` | smaller | `O(1/log q)` | no (harmless) |
| 11 | cross terms `mu x P` | (R6), B.7(1), Lemma 4.1 Step 3(ii) | `<< sqrt X/(qLTl)` | `~ q^{-0.6}` | `O(1/log q)` | no (harmless) |
| 12 | archimedean remainders `O(l^{-2})`, `O(l^2 log L)/Mbar` | (R3), the "two restrictions" after Prop 7.3 | `1/log^2 q`, `log L/(LT)` | 8e-5, tiny | `O(1/log q)` | no (harmless) |
| 13 | diagonal remainder `O(L^2 log L)/Mbar` | Lemma 4.3 | `log L/(TL)` | tiny | `O(1/log q)` | no (harmless) |
| 14 | tail `theta_0` (trace and Frobenius passages) | Lemma 3.2 Step 4, Section 5, Cor. 3.5 | `(log q)^{-K}` asymptotically | not small at `q_0` with `C_rho^2` restored (A7 is exactly `theta_0 <= 1`) | `O(1/log q)` | no |
| 15 | normalisation `avg N = (T/2pi) ell_1 (1+O(1/T))` | Lemma 4.1 Step 2 | `1/T` | 6e-5 | `O(1/log q)` | no (harmless) |

Terms of the display that are not second-moment terms, checked in passing:

| term | proved where | printed order | actual order from the proof | note |
|---|---|---|---|---|
| trace error `4 T_q` | Lemma 4.1 Steps 2, 4 | `4l/T ~ (log q)^{-1-eps0}` | `O(l)/avg N ~ 1/T ~ (log q)^{-2-eps0}` (the manuscript says "converted lossily") | factor `l/(2pi) ~ 18` lossy at log q = 100 |
| prime part of the trace | Lemma 4.1 Step 3 | `q^{-1/2+o(1)}` | same | in A8 as `4q^{-1/2}`, not in the "namely" list |
| buffer `6 D_0/T` | Prop 5.1(d), A8 | `(27/32)(1+eps0/4)^2 (log q)^{-eps0}(1+o(1))` | same; the `(1+o(1))` is `lambda^2 (l/log q)^2 = 0.75` at log q = 1000 | fine |
| `(D_0/T) O(1/l)` and the spurious `O(1/l)` of Prop 5.1(d)'s second display | Prop 5.1(d) | -- | `2 avg N(I') = 2 avg N(1 + (2D_0/T)(1+O(1/l)))` exactly; the printed `2(1+2D_0/T) avg N (1+O(1/l))` is true but lossy by an `O(1/l)` on the leading 2 | Finding 8 |
| `2/3 - H(lambda(q))` | Prop 5.1(g) | `(2/3)/LL + LL^{-2} + O(LL^{-3})` | verified by Taylor expansion | fine |

**Answers to the specific questions of the brief.**

- Every error term is named somewhere with its order EXCEPT `J_T - 1/3` (term 4), whose
  order is never stated in the article, and the sizes/signs of the taper terms are not
  stated (they are in the repository). Everything lands inside `O(1/log q)` correctly
  EXCEPT the off-diagonal term, which is printed as an explicit term on the wrong scale.
- `a, b = 1 - O(1/L)`: established, `lambda`-free, from `1_{[-L/2+w,L/2-w]} <= phi^4 <= phi^2
  <= 1_{[-L/2,L/2]}` (Lemma 3.4 Step 1 for `a`; Section 4's notation paragraph for `b`);
  Appendix A does not itself state them, contrary to Prop 5.1(h)'s proof pointer.
- The reconciliation is an error relative to `H(lambda(q))`, positive, correctly placed;
  `0.2575/L` is its `lambda -> 1` limit, `0.31/L` at `lambda = 0.78`; the printed
  `3.7e-3` (sup over `eps0 >= 0`, attained at `eps0 = 0`) and `3.5e-3` (`eps0 = 1`) reproduce.
- Prime part `q^{-1/2+o(1)}` and tail `theta_0`: land in the remainder, yes; not named in
  the "namely" sentence.
- (R2): correctly transcribed as an order; constant undischarged (Finding 6).
- The rate `8 pi^2 lambda(lambda l+2)/T` is exactly `2 pi . 4 pi b L(L+2)/(Tl)` with `b <= 1`,
  `L = lambda l` (arithmetic verified), and `avg N = (T/2pi)(l + 2 log 2 - 1) + O(l)` is what
  Lemma 4.1 gives (verified); BUT `4 pi b L(L+2)` lives on S2 and `avg N` on S3, and the
  factor `a^2 L^2` between them is dropped. See Finding 1.

---

## Part 2. Findings

Severity scale: FATAL (the theorem's proof breaks), SERIOUS (a printed claim is
wrong in substance; the theorem survives), MINOR (a bound, list or attribution is
wrong or incomplete but the display's placement is right), TASTE.

### F1 — SERIOUS. The off-diagonal term of the explicit display is on the wrong scale, by the factor `a^2 L^2` (~7000 at log q = 100).

Lines 1286-1295 (Lemma 4.4, scope paragraph):
> "Normalized by the average zero count $\avg N \asymp Tl/2\pi$ (Lemma~4.1, Step~4) and with $b \le 1$, the bound gives the rate $\frac{2\pi \cdot 4\pi b\,L(L+2)}{Tl} \le \frac{8\pi^2\lambda(\lambda l + 2)}{T} = 8\pi^2\lambda^2(1+o(1))\,(\log q)^{-1-\varepsilon_0}$ at the parameter choice. This is the term of condition A8 and of the error display of Section~1."

Also lines 1473-1475 (Prop 5.1(c): "contribute at most $4\pi bL(L+2)$, i.e.\ at most $(1+o(1))\,8\pi^2\lambda(\lambda l + 2)/T$ times $\avg N$"), 1438-1441 (Section 5: "$o(Tl)$ at the rate $8\pi^2\lambda(\lambda l + 2)/T \asymp (\log q)^{-1-\varepsilon_0}$, the same order as the trace error $4l/T$"), 327-338 (the display and "where the off-diagonal term is $8\pi^2\lambda^2(1+o(1))(\log q)^{-1-\varepsilon_0}$"), 345-352 (the crossover sentences), 3467 (A8), 3506-3508 (A8's roots); `review-package.tex` line 473 carries the same normalisation in its narrative of the superseded `16\pi` term.

Defect. The bound `4 pi b L(L+2)` is a bound on S2, the reduced second moment `Mbar = iint_{I x I} Phi^2 nu nu'` (Prop 7.2 derives the per-pair weight from the source's (5.10), whose left side is `M[P_X,P_X]`, and Lemma 4.4's counting sums those weights). `avg N` is on S3, the scale of `||Ghat||_F^2 = Mbar/(a^2 L^2)`. Dividing an S2 bound by an S3 main term drops the factor `a^2 L^2`. The manuscript makes the S2 -> S3 passage for the diagonal ("which after normalization is the prime part $\lambda/3$", Lemma 4.3, line 1163) and compares `O_1, O_2` with `Mbar` on S2 (B.7, "one scale"); only Lemma 4.4's bound crosses scales. The hostile verifier of Lemma 4.4 recorded the step as outside its scope (`audit-242/PHASE2-involution-verdict.md`: "Not checked ... the normalization avg N ~ Tl/(2 pi)").

Consequences. The direction is safe (`a^2 L^2 >= 4` under A3), so the display, A8 and Theorem 1.1 remain valid inequalities. But: (i) the actual order of the term is `Theta_1/(a^2 L^2 avg N) <= 8 pi^2 b (L+2)/(a^2 L T l)(1+o(1)) ~ (log q)^{-3-eps0}`, not `(log q)^{-1-eps0}`; with the derived per-pair constant `bL/pi` in place of `2 pi b L`, a further `2 pi^2` smaller. At log q = 100: 7.7e-6 / 7.5e-7 / 7.2e-9 (eps0 = 0.5 / 1 / 2) against the printed 5.4e-2 / 5.5e-3 / 5.8e-5. (ii) "the same order as the trace error" (line 1441) is false under either accounting (Finding 5). (iii) The five crossover moduli of lines 345-352 (`10^{19.53}`, `10^{6.18}`; `10^{29.43}`, `10^{22.76}`, `10^{13.98}`) and the three A8 roots (`10^{16.33}`, `10^{7.65}`, `10^{4.69}`) reproduce to the printed digits from the mis-scaled formula (recomputed), so `audit-242/PHASE3-constants.md`'s MATCH verdicts certify internal consistency only. With the corrected term the off-diagonal never exceeds `(2/3)/loglog q` or `6D_0/T` for `log_10 q >= 4` (maximal ratios 0.19 and 0.27, both at `log_10 q = 4`, decreasing), and A8's largest roots move to `10^{7.83}`, `10^{5.32}`, `10^{4.40}` (with `a >= 1 - 2/L`). (iv) The claim that the buffer is "the larger of the two" beyond the crossovers is true at every q in range.

Proposed replacement (Lemma 4.4, scope paragraph): "The bound is on the scale of the reduced second moment; on the scale of $\Ghat_\chi$ it is divided by $a^2L^2$ (the passage Lemma~4.3 makes for the diagonal). Normalized by $\avg N \ge Tl/2\pi$ (Lemma~4.1, Step~2) and with $b \le 1$ this gives the rate
$\dfrac{4\pi b\,L(L+2)}{a^2L^2\,\avg N} \le \dfrac{8\pi^2(L+2)}{a^2L\,Tl} = \dfrac{8\pi^2(\lambda l+2)}{a^2\lambda\,l^2T} \asymp (\log q)^{-3-\varepsilon_0}$
at the parameter choice, two powers of $\log q$ below the trace error and inside the $O(1/\log q)$ of the display of Section~1." Then: in Section 1 either fold the term into `O(1/log q)` and delete the crossover sentences (lines 345-352), or keep it explicit in the corrected form; Prop 5.1(c): "i.e.\ at most $(1+o(1))\,8\pi^2(\lambda l+2)/(a^2\lambda l^2T)$ times $\avg N$"; Section 5, lines 1438-1441: "which is $o(\avg N)$ at the rate $\asymp 1/(Tl)$"; A8: first term replaced accordingly, roots `10^{7.83}, 10^{5.32}, 10^{4.40}` (to be recomputed with the final constants); Introduction line 109: "contribute $O(L^2)$ to the reduced second moment, $O(1)$ to $\Frob{\Ghat_\chi}^2$".

### F2 — MINOR (the display is right; the constant is not what B.6 says). The B.6 envelope as defined does not have the mass and tail that its accounting uses.

Line 2468 ff.:
> "For (a) take $\psi(r) := \min\{\|\varphi\|_1, C_\varrho(1+w|r|)|r|^{-1}\e^{-\frac23\sqrt{w|r|}}\}$ ... This is the same device the source uses in its own (2.17), $\psi = \min\{L, 2/|r|, C_2/(wr^2)\}$ ... The constant $C_2$ is the source's $c_\varrho$, renamed"

and line 2560: "the $C_2/r^2$ branch absorbs it without the stretched exponential"; lines 1574, 2561 and Prop 7.1: "$\Psi_0 \asymp \log L$".

Defect. With the two-branch definition, the Gevrey branch (`C_rho = 2.56e4`) lies below `||phi||_1 = L - 1` only for `r > r_0` with `r_0 = 73.7` at `L = 86` and `39.4` at `L = 400`; hence `Psi_0 = 8.8e3` and `2.5e4` there (recomputed), and `Psi_0 ~ C_rho log(L/C_rho)` only once `L >> C_rho = 2.6e4`. The tail constant `C_2 := sup_Delta Delta int_Delta^infty psi` is `2.3e5`-`3.9e5`, not the source's `c_rho` (which for `rho_B` is `4||rho'||_inf + 4||rho''||_1 = 31.3`). The accounting's "$C_2/r^2$ branch" does not exist in the definition. Under the definition as printed, the (R2) relative error with constants restored is `~ C_2 Psi_0 (log T)(2 pi/b)/T ~ 10^6` at `log q = 100`, `eps0 = 0.5`: the `O(1/log q)` of the display is vacuous at the printed `q_0(eps0)` for this term, and the disclosure of line 316-318 ("parts of the tail estimates carry implicit constants") does not name it. The asymptotic statement (Prop 7.1) is unaffected.

Proposed replacement: "$\psi(r) := \min\{\|\varphi\|_1,\; 2/|r|,\; c_\varrho/(wr^2),\; C_\varrho(1+w|r|)|r|^{-1}\e^{-\frac23\sqrt{w|r|}}\}$, the source's (2.17) — valid for this window with $c_\varrho = 4\|\varrho_B'\|_\infty + 4\|\varrho_B''\|_1 = 31.3$ by its (2.13) — intersected with the Gevrey bound of A.3. Then $\Psi_0 \le 4 + 2\log(c_\varrho L/4w)$ ($= 17.0$ at $L = 86$), $\int_{|r| \ge \Delta}\psi \le \min(\Psi_0, c_\varrho/(w\Delta))$ and $\int\psi^2 \le 8L$ exactly as in the source's (2.18), with $C_2 = c_\varrho$." And in Section 1 or Appendix E: "the implied constant of the (R2) term is $\ll c_\varrho\Psi_0$ and is not discharged in the thresholds".

### F3 — MINOR. A third taper term of order `1/L`, the diagonal's `J_T - 1/3`, is not in the list of what `O(1/log q)` carries; the sign and size of the taper terms are not stated.

Lines 339-341: "The last term carries the taper terms of order $1/L$, namely the normalisation factors $a, b = 1 - O(1/L)$ and the reconciliation $m(\lambda_1) - m(\lambda) = O(1/L)$"; Prop 5.1(h) lines 1487-1490; Section 5 line 1444.

Defect. On S3 the main term is `a^{-2}(b/lambda_1 + lambda_1 J_T)` with `J_T := 2L^{-3} sum Lambda(n)^2 n^{-1} g(log n)` (the source's Remark 5.9, quoted in Lemma 4.3's proof without its order). `J_T = 1/3 - O(1/L)`: the continuous part `(1/3 - J)L -> 1.158` (recomputed; equal to `(1-a)L` to first order since `J = 1/3 - (1-a) + O(L^{-2})`), plus the arithmetic remainder of `sum_{n<=X} Lambda(n)^2/n = L^2/2 + O(L)` as the article states it (Lemma F(iii)), also `O(1/L)` relative. It lands in `O(1/log q)`, so the display is right, but "namely" is not exhaustive. Recomputed for the `rho_B` window at `w = 1`: `(1-a)L = 1.1581`, `(1-b)L = 1.2872`, `(1/3-J)L = 1.14`-`1.16`; net `a^{-2}(b/lambda + lambda J) - m(lambda) = (1.029/lambda - 0.386 lambda)/L (1+o(1))`, i.e. `+1.03/L` at `lambda = 0.78` (`1.2e-2` at `log q = 100`) and `+0.64/L` at `lambda = 1`; positive, so the certificate loses it (the repository's `certificate-empirical-check.md` §3.3(b) has the `1.029 w/(lambda L)` part). At `eps0 = 2` and `log q = 100` this single term is 75 times the buffer term and 200 times the printed off-diagonal term.

Proposed replacement (line 339-341): "namely the normalisation factors $a, b = 1 - O(1/L)$ of the archimedean square, the autocorrelation factor $J_T = 1/3 - O(1/L)$ of the diagonal (the source's Remark~5.9; together they lift the second moment by $(1.03/\lambda - 0.39\lambda)/L\,(1+o(1))$ above $m(\lambda_1)$ for the window of Appendix~A) and the reconciliation $m(\lambda_1) - m(\lambda) = (0.386/L)(1 - \lambda\lambda_1/3)$ of Lemma~4.3". Prop 5.1(h) and line 1444 likewise.

### F4 — MINOR. The "namely" list omits four terms that do land in `O(1/log q)`.

Lines 339-344. The tail passage `Ahat -> Ghat` (Section 5: `theta_0` on the trace, `2 theta_0 (m avg N)^{1/2}` on the Frobenius side), the (R1) sums `O_1, O_2` of B.7, the (R6) cross terms, and the prime part `q^{-1/2+o(1)}` of the trace (carried by A8 as `4q^{-1/2}`) are all inside `O(1/log q)` but unnamed; the sentence reads as an enumeration. Proposed: append "the remaining terms — the tail passage of Section~5, the sums $\mathcal O_1, \mathcal O_2$ of B.7, the cross terms of (R6) and the prime part $q^{-1/2+o(1)}$ of the trace — are $O((\log q)^{-K})$ for every $K$".

### F5 — MINOR. The trace error is printed as `4l/T ~ (log q)^{-1-eps0}`; the proof gives `O(1/T)`.

Lines 1046-1049: "$= \int_T^{2T}\mu_\kappa + O(l) = N_\chi(T,2T)\bigl(1 + O(l/T)\bigr)$"; lines 1101-1106: "$\mathcal T_q \ll l/T + q^{-1/2+o(1)} \asymp (\log q)^{-1-\varepsilon_0}$ ... converted lossily to $O(l/T)$"; consumed at lines 342, 1441, 3467, 3509.

Defect. `O(l)/N_chi(T,2T) = O(l)/((T/2pi)ell_1) = O(1/T)`: the conversion loses a factor `l/2pi` (`~ 18` at `log q = 100`, recomputed). The manuscript says "lossily" and then uses the lossy order in three comparisons, one of them ("the same order as the trace error", line 1441) false under the exact accounting as well (Finding 1). Proposed: "$\mathcal T_q \ll 1/T + q^{-1/2+o(1)} \asymp (\log q)^{-2-\varepsilon_0}$", A8's third term `4l/T` replaced by `4 c/T` with the R-vM constant `c`, or kept as `4l/T` with the words "a deliberately lossy budget".

### F6 — MINOR. Prop 5.1(d)'s second display introduces a spurious `O(1/l)` on the leading term.

Lines 1478-1480: "$\avg_\chi N_\chi(I' \setminus I) = (2D_0/T)(1 + O(1/l))\avg N$ and $2\avg_\chi N_\chi(I') = 2(1 + 2D_0/T)\avg N\,(1 + O(1/l))$".

Defect. `N_chi(I') = N_chi(I) + N_chi(I' \ I)` exactly, so `2 avg N(I') = 2 avg N (1 + (2D_0/T)(1 + O(1/l)))`. As printed the `(1+O(1/l))` also multiplies the leading `2 avg N`, an error `O(1/log q) avg N` that nothing produces but which the display's `O(1/log q)` must then carry. Proposed: "$2\avg_\chi N_\chi(I') = 2\avg N\bigl(1 + (2D_0/T)(1 + O(1/l))\bigr)$".

### F7 — MINOR. Lemma 4.3's statement says the diagonal carries "density $l$"; its proof says it carries no density factor.

Lines 1157-1158: "they reproduce the source paper's diagonal $\mathcal D$ with density $l$"; lines 1197-1199 (proof): "It does not live in $\mathcal D$, which carries no density factor." The density enters only through `avg N ~ T ell_1/2pi` in the normalisation. Proposed: delete "with density $l$", or "whose normalisation by $a^2L^2\avg N$, $\avg N = (T/2\pi)\ell_1 + O(l)$, gives".

### F8 — TASTE. Two-sided `\asymp` where only `\ll` is proved.

Prop 7.1's display (lines 1673-1674), B.6's closing ratio (line 2578) and Prop 5.1(f) (line 1484): "a relative error $\asymp (2+\varepsilon_0)(\log\log q)^2(\log q)^{-(2+\varepsilon_0)}$". `E_2` is bounded only from above. Replace `\asymp` by `\ll` (the display of Section 1 already writes `O(...)`).

### F9 — TASTE. The reconciliation's printed sizes are right but their `eps0` is not stated.

Line 1214: "less than $3.7\cdot10^{-3}$ at $\log q = 100$ ($3.5\cdot10^{-3}$ at $\varepsilon_0 = 1$)". Recomputed: 3.66e-3 (eps0 = 0), 3.58e-3 (0.5), 3.51e-3 (1), 3.37e-3 (2); the `3.7e-3` is the supremum over `eps0 >= 0`. Prop 7.3(c) line 1822 "a factor $\approx 60$ below the $O(1/\log\log q)$" is `1/loglog q = 0.217` over `3.58e-3` (60.6); against `(2/3)/loglog q` it is 40 and against `2/3 - H(lambda(q)) = 0.192` it is 54. Say "for every $\varepsilon_0 \ge 0$" and name the comparator.

### F10 — TASTE. Prop 5.1(h)'s proof points to Appendix A for `a, b`, which contains no such statement.

Line 1517-1518: "(h) is the window of Section~1 and Appendix~A at fixed $w = 1$". The bounds `1 - 2w/L <= b <= a <= 1` are stated in Lemma 3.4, Step 1 (for `a`) and in the notation paragraph of Section 4 (for `b`); both are `lambda`-free (they use only `w = 1` and `L`). Point there.

### F11 — TASTE. Condition A3 (`L >= 4`) is weaker than the source's (2.11) at `w = 1` (`L >= 8w`), under which Remark 5.9, (2.16)-(2.18) and Theorem 5.8 are stated and imported (Lemma 4.3, lines 1230-1236). Immaterial at every threshold (`L >= 10^3`), but the import should carry its hypothesis.

### F12 — TASTE. Introduction line 109 "the classes $mn \equiv \pm 1 \pmod q$ contribute $O(L^2)$ (Lemma~4.4)" is an S2 statement; on the scale of the certificate the classes contribute `O(1)` absolute. Add "to the reduced second moment" (see F1).

---

## Part 3. Summary

Counts: FATAL 0, SERIOUS 1, MINOR 6, TASTE 5 (12 findings).

The chain `(5.6) -> (R2) -> (R3)-(R6) -> Lemma 4.3 -> Lemma 4.2 -> Section 5 -> Section 1` is
sound in every constant inside each scale: the exact identity, the end-effect matching,
the archimedean square `b/lambda_1`, the diagonal `lambda_1 J_T` and its exact coefficient 1,
the involution bound `4 pi b L(L+2)`, the (R1) constants 6.3 and 2, the reconciliation
identity and its printed values, `a, b in [1-2w/L, 1]`, and `avg N = (T/2pi)(l + 2 log 2 - 1) + O(l)`
all verify against the sources and by recomputation. The claim
`avg ||Ghat||_F^2 = m(lambda) avg N (1+o(1))` is correct, with `o(1) = O(1/log q)`
(taper `+1.03/L`, reconciliation `+0.31/L` at `lambda = 0.78`) once `q` is large enough
for the undischarged (R2) and tail constants.

The three worst items:

1. **F1 (SERIOUS).** The explicit off-diagonal term `8 pi^2 lambda(lambda l+2)/T` divides a
   bound on the reduced second moment (scale `Mbar`) by a main term on the scale of `Ghat`
   (`= Mbar/(a^2 L^2)`), dropping the factor `a^2 L^2 ~ 7000` at `log q = 100`. The true
   term is `<= 8 pi^2 (lambda l+2)/(a^2 lambda l^2 T) ~ (log q)^{-3-eps0}`, inside `O(1/T)`.
   Safe direction, so Theorem 1.1, the display and A8 stay valid; but the printed order,
   "the same order as the trace error", all five crossover moduli and the three A8 roots
   describe a phantom. Lines 1286-1295, 1473-1475, 1438-1441, 327-352, 3467, 3506-3508.
2. **F2 (MINOR, but the largest undischarged constant in the remainder).** B.6's envelope as
   defined (two branches) has mass `Psi_0 ~ 10^4` and tail constant `~ 3 x 10^5` at accessible
   `L`, not `~ log L` and `c_rho = 31`; the accounting invokes a "`C_2/r^2` branch" the
   definition lacks. With those constants the (R2) term is `~ 10^6` at `log q = 100`. The fix
   is the source's four-fold minimum, valid for this window. Lines 2468-2478, 2560, 1574.
3. **F3 (MINOR).** The diagonal's autocorrelation factor `J_T = 1/3 - O(1/L)` (with
   `(1/3 - J)L -> 1.158`) is a third taper term of the named order, absent from the
   "namely" list of Section 1 and from Prop 5.1(h); the taper terms' sign (positive, a
   loss) and size (`(1.03/lambda - 0.39 lambda)/L`) are nowhere stated. Lines 339-341,
   1487-1490, 1444.

Recomputations: `/private/tmp/.../scratchpad/chainC.py`, `chainC2.py`, `chainC3.py`
(venv python, `audit-242/scripts/common.py`); logs `chainC.log`, `chainC2.log`.
Nothing in the manuscript, the review package or the repository was edited.
