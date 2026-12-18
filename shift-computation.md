# The shifted-argument cancellation: U₀ vs L₀ under the τ-twist

> **CORRECTION (referee round 4, 14/8 evening).** §1's "Proof, written
> out" of Lemma 5′ claims unconditional ζ′/ζ-control on the line
> Re w′ ≈ ½ + 2ε — INSIDE the critical strip. That is RH-strength:
> unconditionally the contour shift crosses every zero with
> β > ½ + 2ε, each contributing up to X^{1/2−o(1)}, and (3.6) with
> error O(X^ε) forces β ≤ ½ + ε in the window. CLLR's paper stands
> on GRH throughout; Lemma 5 rides on that. THE REPAIR (now written
> as (P2′) in `strip-theorem.md` §4): under ZFS(λ,δ,B), conductor 1
> is in range, window zeros give ≤ X^{1/λ−1/2}·polylog, the high
> tail dies by the B > 2-separation argument; Lemma 5′ holds with
> error O(X^{1/λ−1/2}(log Q)^{O(1)}) and the pole/residue IDENTITY —
> hence every cancellation below — is untouched. Budget: U₀ cross
> terms X^{1/λ} = Q·polylog ✓; L₀ contour discipline
> ε′ ≪ (ε−ε_C)/(4λ). Two blemishes also noted: Lemma 5′ is applied
> at real parts up to 3ε (silent ε-rescale, same as CLLR's X^{4ε});
> the §5.2 obligation must carry the unimodular phase X^{−i(τ−τ′)}
> entrywise (it drops in ‖·‖²_F). The algebra of §§2–5 was verified
> line-by-line against CLLR and stands.

**Written 14/8, discharging §6 item 2 of `strip-theorem.md` (the (P3) caveat of
Lemma P).** Every Mellin step, contour, and residue written out against CLLR
(Chandee–Lee–Liu–Radziwiłł, *Simple zeros and the asymptotic large sieve*),
their §3.3–3.4, (3.3)–(3.10), Lemmas 5–6. Notation is theirs; the twist is ours.

---

## VERDICT

**The cancellation SURVIVES the twist, pointwise in (τ, τ′), exactly.**

With twisted weights $a_p\,p^{-i\tau}$ (p-side) and $a_r\,r^{-i\tau'}$ (r-side),

$$S_{U_0}^{\mathrm{tw}} \;=\; -\,\widehat\Phi(\tfrac12-i\tau)\,\widehat\Phi(\tfrac12-i\tau')\;X^{\,1-i(\tau+\tau')}\;\widehat W(0)K(0)\sum_{c\le C}\frac{\mu(c)R_0(c)}{\varphi(c)} \;+\; O(\cdots),$$

$$\bigl[S_{L_0}^{\mathrm{tw}}\bigr]_{s=0\text{-residue}} \;=\; +\,\widehat\Phi(\tfrac12-i\tau)\,\widehat\Phi(\tfrac12-i\tau')\;X^{\,1-i(\tau+\tau')}\;\widehat W(0)K(0)\sum_{c\le C}\frac{\mu(c)R_0(c)}{\varphi(c)}.$$

Same two shifted $\widehat\Phi$-arguments, same $X$-phase, same arithmetic factor, opposite
sign: the sum vanishes identically as a function of $(\tau,\tau')$. No
$X^{i(\tau\pm\tau')}$-phase mismatch (the phase appears on **both** sides), no
$\widehat\Phi(\tfrac12+i\tau)\widehat\Phi(\tfrac12+i\tau')$ vs $\widehat\Phi(\tfrac12+i\tfrac{\tau+\tau'}{2})^2$-type
mismatch. The Gabor-averaged fallback is **not needed**; the pointwise claim of
(P3) holds as stated.

Two findings worth recording (details in §5):

1. **The one genuine subtlety.** CLLR's factor 2 in the $S_{L_0}$ double
   integral comes from symmetrizing the two terms $p^{z-s}r^{-z}+r^{z-s}p^{-z}$
   of the $|p-r|^{-s}$ Mellin identity under $p\leftrightarrow r$. The twist
   with $\tau\neq\tau'$ **breaks that symmetry term-by-term**: the two terms give
   *different* functions of $z$. Carrying "2 × first term" through the twisted
   computation is wrong (it produces a spurious Hilbert-transform-type term).
   Keeping both terms honestly, their sum $G(z)$ is **even in $z$** (the twist
   swaps the terms under $z\to-z$), which is exactly what the half-residue
   $z$-collapse needs, and $G(0)$ degenerates to twice the same product — so
   the collapse lands on precisely the $U_0$-side factor pair.
2. **Consistency bonus.** The surviving $s=1$ (saturation) residue acquires the
   twist as a *cross-correlation*: $\int|\widehat\Phi(it)|^2dt$ becomes
   $\int\widehat\Phi(it)\,\widehat\Phi(-i(t+\tau+\tau'))\,dt$ — in the conjugated
   convention of the actual application, $\int\widehat\Phi(it)\overline{\widehat\Phi(i(t+\tau-\tau'))}\,dt$,
   i.e. exactly the diagonal-localized Gabor kernel in $\tau-\tau'$ that
   (P-mom) expects the saturation term to carry.

---

## 0. Conventions and setup

Mellin convention (as in CLLR's Lemma 4 proof):
$$\widehat\Phi(w)=\int_0^\infty \Phi(x)\,x^{w-1}\,dx,\qquad \Phi(x)=\frac{1}{2\pi i}\int_{(c)}\widehat\Phi(w)\,x^{-w}\,dw .$$
$\Phi$ smooth, real, compactly supported in $(a,b)\subset(0,\infty)$ (our
standing hypothesis: the Part I Gevrey-2 ramp), so $\widehat\Phi$ is **entire**
with super-polynomial decay on every vertical strip. In particular
$\widehat\Phi(\tfrac12-i\tau)=\int_0^\infty\Phi(x)\,x^{-1/2-i\tau}dx$, confirming the
"$\int\Phi(x)x^{-1/2-i\tau}$" form anticipated in the task.

CLLR's weights and local factors ((3.1), Lemmas 5–6):
$$a_p=\frac{\log p\;\Phi(p/X)}{\sqrt p},\qquad
B_s(m)=\prod_{p\mid m}\Bigl(1-\frac{1}{p^{s+1}}\Bigr),\qquad
R_s(m)=\prod_{p\mid m}\Bigl(1+\frac{1}{(p-1)p^{s+1}}\Bigr)^{-1},$$
$$K(s)=\prod_p\Bigl(1+\frac{1}{(p-1)p^{s+1}}\Bigr).$$

**Twisted weights.** The application (height-$T$ localization; two states at
heights $\tau,\tau'$ in the polylog window $|\tau|,|\tau'|\le(\log Q)^B$) replaces
$$a_p \longrightarrow a_p\,p^{-i\tau}\quad(p\text{-side}),\qquad
a_r \longrightarrow a_r\,r^{-i\tau'}\quad(r\text{-side}).$$
We compute the general bilinear form with these two independent twists. (In
the physical quadratic form the $r$-side is conjugated, $\overline{a_r r^{-i\tau'}}
= a_r r^{+i\tau'}$; that is the relabeling $\tau'\to-\tau'$, applied at the end,
§5.3. Since everything below holds for *arbitrary* pairs $(\tau,\tau')$, the
sign convention is immaterial to the verdict.)

Useful trivial facts used throughout: $|p^{-i\tau}|=1$, so every *absolute-value*
bound of CLLR ($\sum_p a_p\ll\sqrt X$, $\sum_p a_p^2\ll\log X$, the
$(c,pr)=1$-removal cost $X^{1/2+\varepsilon}$, Lemma 7's $S_{U_E}$ bound, the diagonal
subtractions) transports verbatim.

---

## 1. The twisted Lemma 5 (the single-prime-sum evaluation)

**Claim (Lemma 5′).** For $|\mathrm{Re}\,z|\le\varepsilon$, $\mathrm{Re}\,s<0$ (and $s=0$, see
remark), and any real $\tau$:
$$\sum_p \frac{\log p\;\Phi(p/X)}{p^{1/2+z+i\tau}}\,B_{-s}(p)R_{-s}(p)
=\widehat\Phi\bigl(\tfrac12-z-i\tau\bigr)\,X^{1/2-z-i\tau}
+O\bigl(X^{2\varepsilon}\log(2+|z|+|\tau|)\bigr).$$

**Proof, written out.** This is CLLR's Lemma 5 with $z$ replaced by $z+i\tau$ —
legitimate because the lemma's hypothesis constrains only $\mathrm{Re}\,z$, which the
twist does not change — but we re-run the steps to see where $\tau$ lands.

*Step 1 (Mellin inversion).* For $c>\tfrac12+\varepsilon$,
$$\sum_p \frac{\log p\,\Phi(p/X)}{p^{1/2+z+i\tau}}B_{-s}(p)R_{-s}(p)
=\frac{1}{2\pi i}\int_{(c)}\widehat\Phi(w)\,X^w \sum_p\frac{\log p\;B_{-s}(p)R_{-s}(p)}{p^{1/2+z+i\tau+w}}\,dw,$$
absolutely convergent since $\mathrm{Re}(\tfrac12+z+i\tau+w)>1$ on the line.

*Step 2 (analytic continuation of the prime sum).* With CLLR's
$$H(w,s):=\frac{\zeta'}{\zeta}(w)+\sum_p\frac{\log p\,B_{-s}(p)R_{-s}(p)}{p^{w}},$$
analytic in $\mathrm{Re}\,w>\tfrac12$ and bounded on $\mathrm{Re}\,w\ge\tfrac12+\varepsilon'$
(because $B_{-s}(p)R_{-s}(p)=1+O(p^{\mathrm{Re}\,s-1})$, so the difference from
$-\zeta'/\zeta$ is a convergent Dirichlet series there; at $s=0$,
$B_0(p)R_0(p)=\frac{(p-1)^2}{p^2-p+1}=1-\tfrac1p+O(p^{-2})$, same conclusion —
this is CLLR's "(3.6) similarly"), the inner sum equals
$$-\frac{\zeta'}{\zeta}\bigl(\tfrac12+z+i\tau+w\bigr)+H\bigl(\tfrac12+z+i\tau+w,\;s\bigr).$$

*Step 3 (contour shift, the pole).* Shift $\mathrm{Re}\,w$ from $c$ to $2\varepsilon$. The
only singularity crossed is the pole of $-\zeta'/\zeta(u)$ at $u=1$, i.e. at
$$w_0=\tfrac12-z-i\tau ,$$
a **simple pole with residue 1** (since $-\zeta'/\zeta(u)=\frac{1}{u-1}+O(1)$ near
$u=1$). Its contribution is
$$\widehat\Phi(w_0)\,X^{w_0}=\widehat\Phi\bigl(\tfrac12-z-i\tau\bigr)\,X^{1/2-z-i\tau}.$$
This is the *only* place the twist acts: it translates the pole **vertically**
by $-i\tau$. The pole's real part — which is what the contour arithmetic and
the $X$-power care about — is untouched. (This is the precise content of
(P3)'s "the shifts are vertical translations at the pole's scale".)

*Step 4 (the shifted line).* On $\mathrm{Re}\,w=2\varepsilon$ the integrand is
$\widehat\Phi(w)X^{2\varepsilon}\times O(\log(2+|z+i\tau+w|))$ (standard $\zeta'/\zeta$ and $H$
growth off the pole), and the decay of $\widehat\Phi$ in $\mathrm{Im}\,w$ gives
$O(X^{2\varepsilon}\log(2+|z|+|\tau|))$. $\square$

*Remark (τ-cost).* The only degradation is $\log(2+|z|)\to\log(2+|z|+|\tau|)$.
With $|\tau|\le(\log Q)^B$ this is $\ll B\log\log Q$: a polylog, absorbed in
every error budget below. Uniformity in $\tau$ over the polylog window is
therefore free.

**Corollary (twisted (3.6)).** Taking $z=0$, $s=0$:
$$\boxed{\;\sum_p a_p\,p^{-i\tau}\,B_0(p)R_0(p)
=\widehat\Phi\bigl(\tfrac12-i\tau\bigr)\,X^{1/2-i\tau}+O\bigl(X^{\varepsilon}\log(2+|\tau|)\bigr).\;}$$
Note carefully: **both** an argument shift ($\widehat\Phi$ at $\tfrac12-i\tau$) **and** a
phase ($X^{-i\tau}$). Either alone would be a bookkeeping error; tracking both
is what makes the comparison in §4 non-vacuous.

---

## 2. The U₀ side, twisted

### 2.1 $U_0(p,r)$ itself is twist-blind

CLLR (3.3)→p. 9–10: $U_0(p,r)$ is built from the $\Psi=\Psi_0$ layer of the
mod-$d$ character rewriting, and depends on $(p,r)$ only through the coprimality
conditions and, after Lemma 6 and the Mellin in $s$, through $B_s(pr)R_s(pr)$:
$$U_0(p,r)=-\sum_{\substack{c\le C\\(c,pr)=1}}\frac{\mu(c)}{\varphi(c)}\frac{1}{2\pi i}\int_{(2)}\widehat W(s)\frac{Q^s}{c^s}\zeta(1+s)K(s)B_s(pr)R_s(pr)R_s(c)\,ds .$$
Shifting to $\mathrm{Re}\,s=-1+\varepsilon$ crosses the **simple pole at $s=0$** (from
$\zeta(1+s)$, residue 1):
$$U_0(p,r)=-\widehat W(0)K(0)B_0(pr)R_0(pr)\sum_{\substack{c\le C\\(c,pr)=1}}\frac{\mu(c)R_0(c)}{\varphi(c)}+O\Bigl(\frac CQ Q^\varepsilon\Bigr).$$
The twist multiplies the **outer weights only**; nothing in this display
changes. The $s$-contour, the pole at $s=0$, and the residue are verbatim CLLR.

### 2.2 The twisted (3.4)–(3.5)

$$S_{U_0}^{\mathrm{tw}}=\sum_{\substack{p,r\\p\ne r}} a_p\,p^{-i\tau}\,a_r\,r^{-i\tau'}\,U_0(p,r)
=-\widehat W(0)K(0)\!\!\sum_{\substack{p,r,\;p\ne r}}\!\! a_pa_r\,p^{-i\tau}r^{-i\tau'}B_0(pr)R_0(pr)\!\!\sum_{\substack{c\le C\\(c,pr)=1}}\!\!\frac{\mu(c)R_0(c)}{\varphi(c)}
+O\Bigl(\bigl|\sum_p a_p\bigr|^2\frac CQ Q^\varepsilon\Bigr),$$
the error term via $|\sum_p a_p p^{-i\tau}|\le\sum_p a_p\ll\sqrt X$ (twist
unimodular). Dropping $(c,pr)=1$ costs $X^{1/2+\varepsilon}$ exactly as in CLLR
(again: unimodular twist, absolute-value estimate). By multiplicativity
$B_0(pr)R_0(pr)=B_0(p)R_0(p)B_0(r)R_0(r)$ for $p\ne r$, and completing the
square with two *different* single sums:
$$\sum_{\substack{p\ne r}} \bigl(a_pp^{-i\tau}B_0R_0(p)\bigr)\bigl(a_rr^{-i\tau'}B_0R_0(r)\bigr)
=\Bigl(\sum_p a_pp^{-i\tau}B_0(p)R_0(p)\Bigr)\Bigl(\sum_r a_rr^{-i\tau'}B_0(r)R_0(r)\Bigr)
-\sum_p a_p^2\,p^{-i(\tau+\tau')}B_0(p)^2R_0(p)^2 .$$
The diagonal is $\ll\sum_p a_p^2\ll\log X=O(X^\varepsilon)$ (CLLR Lemma 3; twist
unimodular). By the boxed Corollary, twice:
$$\Bigl(\widehat\Phi(\tfrac12-i\tau)X^{1/2-i\tau}\Bigr)\Bigl(\widehat\Phi(\tfrac12-i\tau')X^{1/2-i\tau'}\Bigr)
=\widehat\Phi(\tfrac12-i\tau)\,\widehat\Phi(\tfrac12-i\tau')\;X^{1-i(\tau+\tau')},$$
with cross error $O(X^{1/2+\varepsilon}\,\mathrm{polylog})$.

### 2.3 Twisted (3.7)

$$\boxed{\;S_{U_0}^{\mathrm{tw}}=-\,\widehat\Phi(\tfrac12-i\tau)\,\widehat\Phi(\tfrac12-i\tau')\;X^{1-i(\tau+\tau')}\;\widehat W(0)K(0)\sum_{c\le C}\frac{\mu(c)R_0(c)}{\varphi(c)}
+O\Bigl(X^{1/2+\varepsilon}+\frac{XC}{Q}Q^\varepsilon\Bigr)\;}$$
(errors carrying an extra $\mathrm{polylog}(2+|\tau|+|\tau'|)$, harmless). This is (3.7)
with $\widehat\Phi(\tfrac12)^2X\to\widehat\Phi(\tfrac12-i\tau)\widehat\Phi(\tfrac12-i\tau')X^{1-i(\tau+\tau')}$.

---

## 3. The L₀ side, twisted

### 3.1 The $(s,z)$ double Mellin (p. 12)

$L_0(p,r)$ (the $\Psi=\Psi_0$ layer of the mod-$ae$ rewriting) is twist-blind
for the same reason as $U_0$. Following CLLR p. 12 verbatim:
$$S_{L_0}^{\mathrm{tw}}=\sum_{\substack{p\ne r}}a_pa_r\,p^{-i\tau}r^{-i\tau'}
\sum_{\substack{a,c,e:\;a|c,\,c\le C\\(ce,pr)=1}}\frac{\mu(a)}{a\varphi(ae)}\frac{\mu(c)}{\varphi(c)}\,W\Bigl(\frac{c|p-r|}{eQ}\Bigr)
=\frac{1}{2\pi i}\int_{(-\varepsilon)}\widehat W(s)\sum_{\substack{p\ne r}}a_pa_rp^{-i\tau}r^{-i\tau'}\sum_{a,c,e}\frac{\mu(a)}{a\varphi(ae)}\frac{\mu(c)}{\varphi(c)}\Bigl(\frac{c|p-r|}{eQ}\Bigr)^{-s}ds .$$
Separate $p$ from $r$ by CLLR's Mellin identity (their (p. 12), valid for
$p\ne r$, $\delta>0$, $\mathrm{Re}\,s<0$):
$$|p-r|^{-s}=\frac{1}{2\pi i}\int_{(\delta)}\frac{\Gamma(1-s)\Gamma(z)}{\Gamma(1-s+z)}\bigl(p^{z-s}r^{-z}+r^{z-s}p^{-z}\bigr)\,dz .$$

**The symmetrization point.** Untwisted, CLLR replace
$p^{z-s}r^{-z}+r^{z-s}p^{-z}$ by $2\,p^{z-s}r^{-z}$, using that the outer sum
$\sum_{p\ne r}a_pa_r(\cdots)$ is symmetric under $p\leftrightarrow r$ — hence
their prefactor $\frac{2}{(2\pi i)^2}$. With $\tau\ne\tau'$ **the outer sum is no
longer symmetric** and this replacement is illegal. We keep both terms and the
prefactor $\frac{1}{(2\pi i)^2}$. After the $e$-sum (Lemma 6:
$\sum_{(e,pr)=1}\frac{e^s}{\varphi(ae)}=\frac{1}{\varphi(a)}\zeta(1-s)K(-s)B_{-s}(pr)R_{-s}(a)R_{-s}(pr)$)
and the $a$-sum ($\sum_{a|c}\frac{\mu(a)R_{-s}(a)}{a\varphi(a)}=\prod_{\ell|c}(1-\frac{R_{-s}(\ell)}{\ell(\ell-1)})$),
and removing $(pr,c)=1$ at cost $O(C^{2\varepsilon}Q^{-2\varepsilon}X^{1/2+3\varepsilon})$:
$$S_{L_0}^{\mathrm{tw}}=\frac{1}{(2\pi i)^2}\int_{(-2\varepsilon)}\int_{(\varepsilon)}\widehat W(s)Q^s\,\zeta(1-s)K(-s)\,\frac{\Gamma(1-s)\Gamma(z)}{\Gamma(1-s+z)}\;
\Sigma^{\mathrm{tw}}(s,z)\;\sum_{c\le C}\frac{\mu(c)}{c^s\varphi(c)}\prod_{\ell|c}\Bigl(1-\frac{R_{-s}(\ell)}{\ell(\ell-1)}\Bigr)\,dz\,ds+O(\cdots),$$
where the twisted double prime sum keeps **both** kernel terms:
$$\Sigma^{\mathrm{tw}}(s,z):=\sum_{\substack{p\ne r}}a_pa_r\,p^{-i\tau}r^{-i\tau'}\bigl(p^{z-s}r^{-z}+r^{z-s}p^{-z}\bigr)B_{-s}(p)B_{-s}(r)R_{-s}(p)R_{-s}(r).$$

### 3.2 Factorization and Lemma 5′ at the four shifted arguments

Write $A(u):=\sum_p\frac{\log p\,\Phi(p/X)}{p^{1/2+u}}B_{-s}(p)R_{-s}(p)$. Since
$a_p\,p^{-i\tau}p^{z-s}=\frac{\log p\,\Phi(p/X)}{p^{1/2+(s-z+i\tau)}}$ etc., completing each
term's square (diagonals $\sum_p a_p^2p^{-s-i(\tau+\tau')}B_{-s}^2R_{-s}^2=O(X^\varepsilon)$
as before):
$$\Sigma^{\mathrm{tw}}(s,z)=A(s-z+i\tau)\,A(z+i\tau')\;+\;A(z+i\tau)\,A(s-z+i\tau')\;+\;O(X^\varepsilon).$$
On the contours $\mathrm{Re}\,s=-2\varepsilon$, $\mathrm{Re}\,z=\varepsilon$ all four real parts are
$O(\varepsilon)$, so Lemma 5′ applies to each factor:
$$A(s-z+i\tau)=\widehat\Phi\bigl(\tfrac12-s+z-i\tau\bigr)X^{1/2-s+z-i\tau}+O(X^{4\varepsilon}\log(2+|s-z|+|\tau|)),$$
$$A(z+i\tau')=\widehat\Phi\bigl(\tfrac12-z-i\tau'\bigr)X^{1/2-z-i\tau'}+O(X^{4\varepsilon}\log(2+|z|+|\tau'|)),$$
and the $(\tau\leftrightarrow\tau')$-swapped pair for the second term. The
$X$-powers multiply to the **same** $X^{1-s-i(\tau+\tau')}$ in both terms (the
$\pm z$ cancels within each product; the $\tau$-phases add identically). Hence
$$\Sigma^{\mathrm{tw}}(s,z)=\Bigl[T_1(s,z)+T_2(s,z)\Bigr]\,X^{1-s-i(\tau+\tau')}+O\bigl(X^{1/2+4\varepsilon}\,\mathrm{polylog}\bigr),$$
$$T_1(s,z):=\widehat\Phi\bigl(\tfrac12-s+z-i\tau\bigr)\widehat\Phi\bigl(\tfrac12-z-i\tau'\bigr),\qquad
T_2(s,z):=\widehat\Phi\bigl(\tfrac12-s+z-i\tau'\bigr)\widehat\Phi\bigl(\tfrac12-z-i\tau\bigr).$$
The error terms contribute $O(Q^{-2\varepsilon}C^{2\varepsilon}X^{1/2+4\varepsilon}\,\mathrm{polylog}(\tau,\tau'))$
to $S_{L_0}^{\mathrm{tw}}$, exactly as in CLLR p. 13 (the extra $\log(2+|\tau|)$
integrates harmlessly against the Γ-kernel's $|z|^{-1+\mathrm{Re}\,s}$ decay).

### 3.3 The $s$-contour shift: pole structure is twist-invariant

$$S_{L_0}^{\mathrm{tw}}=\frac{1}{(2\pi i)^2}\int_{(-2\varepsilon)}\int_{(\varepsilon)}\widehat W(s)Q^s\zeta(1-s)K(-s)\frac{\Gamma(1-s)\Gamma(z)}{\Gamma(1-s+z)}\bigl[T_1+T_2\bigr]X^{1-s-i(\tau+\tau')}\sum_{c\le C}\frac{\mu(c)}{c^s\varphi(c)}\prod_{\ell|c}\Bigl(1-\frac{R_{-s}(\ell)}{\ell(\ell-1)}\Bigr)dz\,ds+O(\cdots).$$
The twist sits **only** inside $T_1,T_2$ (entire in both variables, decaying on
vertical strips — Gevrey $\Phi$) and in the constant phase $X^{-i(\tau+\tau')}$.
Therefore the meromorphic structure in $s$ is *identical* to CLLR's:
$\zeta(1-s)$ has a simple pole at $s=0$; $\Gamma(1-s)$ and $K(-s)$ have simple
poles at $s=1$. Case 1 ($X=Q^\alpha$, $1<\alpha<2$ — ours, $\alpha=\lambda\in(1,2)$): shift
$\mathrm{Re}\,s\to1+\varepsilon$, so
$$S_{L_0}^{\mathrm{tw}}=-(\text{Res at }s=0)-(\text{Res at }s=1)+O\bigl(Q^{1+\varepsilon}X^{-\varepsilon}+Q^{-2\varepsilon}C^{2\varepsilon}X^{1/2+4\varepsilon}\bigr).$$

### 3.4 The residue at $s=0$

$\zeta(1-s)=-\tfrac1s+O(1)$ near $s=0$ (from $\zeta(w)=\frac{1}{w-1}+\gamma+\cdots$ at
$w=1-s$). At $s=0$: $\widehat W(0)$, $Q^0=1$, $K(0)$,
$\frac{\Gamma(1)\Gamma(z)}{\Gamma(1+z)}=\frac1z$, and (CLLR's identity, checked:
$R_0(\ell)=\frac{\ell(\ell-1)}{\ell^2-\ell+1}$ gives
$1-\frac{R_0(\ell)}{\ell(\ell-1)}=1-\frac{1}{\ell^2-\ell+1}=\frac{\ell^2-\ell}{\ell^2-\ell+1}=R_0(\ell)$)
the $c$-sum becomes $\sum_{c\le C}\frac{\mu(c)R_0(c)}{\varphi(c)}$. Collecting the
prefactor: $\frac{1}{(2\pi i)^2}\cdot 2\pi i\cdot(-1)=-\frac{1}{2\pi i}$, so
$$\text{Res}_{s=0}=-\frac{1}{2\pi i}\int_{(\varepsilon)}\frac{G(z)}{z}\,dz\;\cdot\;\widehat W(0)K(0)\,X^{1-i(\tau+\tau')}\sum_{c\le C}\frac{\mu(c)R_0(c)}{\varphi(c)},$$
$$G(z):=T_1(0,z)+T_2(0,z)
=\widehat\Phi\bigl(\tfrac12+z-i\tau\bigr)\widehat\Phi\bigl(\tfrac12-z-i\tau'\bigr)
+\widehat\Phi\bigl(\tfrac12+z-i\tau'\bigr)\widehat\Phi\bigl(\tfrac12-z-i\tau\bigr).$$
(Untwisted sanity check: $G=2\widehat\Phi(\tfrac12+z)\widehat\Phi(\tfrac12-z)$ and
$-\frac{1}{2\pi i}\cdot2\int\frac{\cdots}{z}=-\frac{1}{\pi i}\int$, matching CLLR p. 13 line 1
of the residue display.)

### 3.5 The $z$-collapse: half-residue via evenness

**The key structural observation.** Under $z\to-z$ the two terms of $G$ swap:
$$T_1(0,-z)=\widehat\Phi\bigl(\tfrac12-z-i\tau\bigr)\widehat\Phi\bigl(\tfrac12+z-i\tau'\bigr)=T_2(0,z).$$
Hence $G(-z)=G(z)$: **the symmetrized integrand is even in $z$ even though
neither term separately is.** This is exactly the input the collapse needs.

*The collapse lemma.* Let $F$ be entire, with $F(\sigma+it)\to0$ super-polynomially
as $|t|\to\infty$ uniformly for $|\sigma|\le\varepsilon$ (true for $G$: each $\widehat\Phi$-factor
decays super-polynomially in its own imaginary part, and $|\tau|,|\tau'|$ are
finite, so beyond $|{\rm Im}\,z|>2\max(|\tau|,|\tau'|)$ both factors decay; on the
intermediate compact range the product is bounded — the shift below is
legitimate). Put $I:=\frac{1}{2\pi i}\int_{(\varepsilon)}\frac{F(z)}{z}dz$. Shifting
$(\varepsilon)\to(-\varepsilon)$ across the simple pole at $z=0$ (residue $F(0)$):
$$I=F(0)+\frac{1}{2\pi i}\int_{(-\varepsilon)}\frac{F(z)}{z}\,dz .$$
In the last integral substitute $w=-z$; the upward line $\mathrm{Re}\,z=-\varepsilon$ maps to
the *downward* line $\mathrm{Re}\,w=\varepsilon$, and $\frac{F(z)}{z}dz=\frac{F(-w)}{-w}(-dw)=\frac{F(-w)}{w}dw$;
restoring upward orientation flips the sign:
$$\frac{1}{2\pi i}\int_{(-\varepsilon)}\frac{F(z)}{z}dz=-\frac{1}{2\pi i}\int_{(\varepsilon)}\frac{F(-w)}{w}\,dw .$$
If $F$ is **even** this equals $-I$, whence $I=F(0)-I$, i.e.
$$\frac{1}{2\pi i}\int_{(\varepsilon)}\frac{F(z)}{z}\,dz=\tfrac12F(0)\qquad(F\text{ even}).$$
(For odd or general $F$ the leftover is a principal-value/Hilbert-transform
term — see §5.1 for why this matters.)

Apply with $F=G$ (even ✓):
$$\frac{1}{2\pi i}\int_{(\varepsilon)}\frac{G(z)}{z}\,dz=\tfrac12G(0)
=\tfrac12\cdot2\,\widehat\Phi\bigl(\tfrac12-i\tau\bigr)\widehat\Phi\bigl(\tfrac12-i\tau'\bigr)
=\widehat\Phi\bigl(\tfrac12-i\tau\bigr)\widehat\Phi\bigl(\tfrac12-i\tau'\bigr),$$
because at $z=0$ **the two terms coincide**: $T_1(0,0)=T_2(0,0)
=\widehat\Phi(\tfrac12-i\tau)\widehat\Phi(\tfrac12-i\tau')$. So the $\frac1z$-pole at $z=0$
picks $\widehat\Phi$ at the arguments $\tfrac12-i\tau$ and $\tfrac12-i\tau'$ — one factor
per prime variable, each at *its own* state's shift, no mixing.

### 3.6 The $s=0$ contribution to $S_{L_0}^{\mathrm{tw}}$

$$\text{Res}_{s=0}=-\,\widehat\Phi\bigl(\tfrac12-i\tau\bigr)\widehat\Phi\bigl(\tfrac12-i\tau'\bigr)\,\widehat W(0)K(0)\,X^{1-i(\tau+\tau')}\sum_{c\le C}\frac{\mu(c)R_0(c)}{\varphi(c)},$$
$$\boxed{\;\bigl[S_{L_0}^{\mathrm{tw}}\bigr]_{s=0}=-\text{Res}_{s=0}
=+\,\widehat\Phi\bigl(\tfrac12-i\tau\bigr)\widehat\Phi\bigl(\tfrac12-i\tau'\bigr)\,X^{1-i(\tau+\tau')}\,\widehat W(0)K(0)\sum_{c\le C}\frac{\mu(c)R_0(c)}{\varphi(c)}.\;}$$

---

## 4. The comparison

$$S_{U_0}^{\mathrm{tw}}+\bigl[S_{L_0}^{\mathrm{tw}}\bigr]_{s=0}
=\Bigl(-1+1\Bigr)\,\widehat\Phi\bigl(\tfrac12-i\tau\bigr)\widehat\Phi\bigl(\tfrac12-i\tau'\bigr)\,X^{1-i(\tau+\tau')}\,\widehat W(0)K(0)\sum_{c\le C}\frac{\mu(c)R_0(c)}{\varphi(c)}
=0,$$
**identically in $(\tau,\tau')$** — no phase left over, no argument mismatch, up to
the transported CLLR error terms
$O\bigl((X^{1/2+\varepsilon}+XCQ^{\varepsilon-1}+Q^{1+\varepsilon}X^{-\varepsilon}+Q^{-2\varepsilon}C^{2\varepsilon}X^{1/2+4\varepsilon})\cdot\mathrm{polylog}(\tau,\tau')\bigr)$,
each within the $Q^{1+\varepsilon-\varepsilon_C}$ budget for $X=Q^\lambda$, $\lambda<2$, $C=Q^{\varepsilon_C}$
(the §5-checked arithmetic, now with polylog-in-$\tau$ decorations only).

**Why it had to work (the structural reason, now computed rather than
asserted):** both $\widehat\Phi$-factors on both sides are produced by the *same two
single prime sums* — the $a_pp^{-i\tau}$-sum and the $a_rr^{-i\tau'}$-sum — evaluated
by (the twisted) Lemma 5 at whatever argument the respective machinery
presents: $(0,0)$ directly on the $U_0$ side, $(s-z,\,z)$ on the $L_0$ side.
The $L_0$ residue extraction then sets $s=0$ (the $\zeta(1-s)$-pole) and $z=0$
(the $\frac1z$-pole), degenerating the $L_0$ arguments to exactly the $U_0$
ones. The twist rides along as a vertical translation of each Lemma-5 pole,
identical on both routes because it is attached to the *weights*, not to the
machinery. Cancellation is therefore exact wherever the untwisted one was.

The Gabor-kernel integration over $(\tau,\tau')$ is **not needed** for the
cancellation (it remains available as slack for the error terms, where the
polylog-in-$\tau$ losses are absorbed anyway).

---

## 5. Recorded subtleties and checks

### 5.1 The symmetrization trap (the one place a naive transport fails)

CLLR's "$\frac{2}{(2\pi i)^2}$ × single term $p^{z-s}r^{-z}$" shorthand is only
valid for $p\leftrightarrow r$-symmetric outer weights. Twisted with
$\tau\ne\tau'$, the single-term integrand $2T_1(0,z)$ is **not even**:
$2T_1(0,-z)=2T_2(0,z)\ne2T_1(0,z)$. The collapse lemma then leaves
$$\frac{1}{2\pi i}\int_{(\varepsilon)}\frac{2T_1(z)}{z}dz=T_1(0)+\frac{1}{2}\cdot\frac{1}{2\pi i}\,\mathrm{PV}\!\int_{(0)}\frac{2T_1(z)-2T_2(z)}{z}\,dz,$$
a non-vanishing Hilbert-transform-type extra term — which would masquerade as
a "cancellation defect". It is an artifact: the honest kernel is $T_1+T_2$,
whose odd part is zero. **Any future re-derivation must symmetrize first.**
(This is presumably what the task's anticipated "$X^{i(\tau\pm\tau')}$-phase or
argument mismatch" scenario would have been: it arises only from the illegal
shorthand, not from the mathematics.)

### 5.2 The saturation ($s=1$) residue under the twist — consistency check

Running CLLR's $s=1$ computation (double pole from $\Gamma(1-s)K(-s)$, leading
term) with $[T_1+T_2]$ and the phase: at $s=1$, $X^{1-s-i(\tau+\tau')}=X^{-i(\tau+\tau')}$
and on $\mathrm{Re}\,z=\tfrac12$, $z=\tfrac12+it$:
$$T_1\bigl(1,\tfrac12+it\bigr)=\widehat\Phi\bigl(i(t-\tau)\bigr)\,\widehat\Phi\bigl(-i(t+\tau')\bigr),\qquad
T_2\bigl(1,\tfrac12+it\bigr)=\widehat\Phi\bigl(i(t-\tau')\bigr)\,\widehat\Phi\bigl(-i(t+\tau)\bigr).$$
Substituting $u=t-\tau$ (resp. $u=t-\tau'$) shows both terms integrate to the
same cross-correlation, so the twisted saturation term is
$$\frac{1}{2\pi}\int_{-\infty}^{\infty}\widehat\Phi(iu)\,\widehat\Phi\bigl(-i(u+\tau+\tau')\bigr)\,du\;\cdot\;AQ\log\frac QX\;\cdot\;X^{-i(\tau+\tau')}+O(Q),$$
replacing CLLR's $\frac{1}{2\pi}\int|\widehat\Phi(it)|^2dt\cdot AQ\log\frac QX$. In the
conjugated convention (§5.3) the offset is $\tau-\tau'$ and the correlation reads
$\int\widehat\Phi(iu)\overline{\widehat\Phi(i(u+\tau-\tau'))}du$: the saturation main term is
*diagonal-localized in $\tau-\tau'$ by the $\widehat\Phi$-autocorrelation* — precisely
the Gabor-kernel shape the (P-mom) decomposition carries for it. Consistent;
nothing to repair downstream, but the $\tau$-dependence of the saturation term
should be QUOTED, not the untwisted $\int|\widehat\Phi|^2$, when §4e:3 is finalized.

### 5.3 Sign conventions

The physical quadratic form conjugates the $r$-side:
$\overline{a_rr^{-i\tau'}}=a_rr^{+i\tau'}$, i.e. $\tau'\mapsto-\tau'$ above. Both boxed main
terms become $\mp\widehat\Phi(\tfrac12-i\tau)\widehat\Phi(\tfrac12+i\tau')X^{1-i(\tau-\tau')}(\cdots)$ —
for real $\Phi$, $\widehat\Phi(\tfrac12+i\tau')=\overline{\widehat\Phi(\tfrac12-i\tau')}$ — and the
cancellation is unchanged (the computation was done for arbitrary independent
$(\tau,\tau')$, so any sign/conjugation convention is a special case).

### 5.4 Error-term ledger (τ-cost audit)

| CLLR error | twisted form | τ-cost |
| --- | --- | --- |
| Lemma 5: $O(X^{2\varepsilon}\log(2+\lvert z\rvert))$ | $O(X^{2\varepsilon}\log(2+\lvert z\rvert+\lvert\tau\rvert))$ | $+\,O(\log\log Q)$ factor |
| (3.4): $O(\lvert\sum a_p\rvert^2\frac CQ Q^\varepsilon)$ | unchanged | none (unimodular) |
| (3.5) diagonal $O(X^\varepsilon)$ | unchanged | none |
| $(c,pr)=1$ removals | unchanged | none |
| p. 13: $O(Q^{-2\varepsilon}C^{2\varepsilon}X^{1/2+4\varepsilon})$ | $\times\,\mathrm{polylog}(\tau,\tau')$ | polylog |
| Case-1 shift: $O(Q^{1+\varepsilon}X^{-\varepsilon})$ | unchanged (contour arithmetic twist-blind) | none |

All within the $Q^{1+\varepsilon-\varepsilon_C}$ budget with the same room as untwisted. Case
restriction: as recorded in (P3½), the $s=1$ residue exists in Case 1
($1<\alpha<2$) only — our $\lambda\in(1,2)$ ✓; the $s=0$ cancellation itself holds in
both Cases (Case 2 shifts only to $\mathrm{Re}\,s=\varepsilon$ and meets only $s=0$).

### 5.5 Contour legitimacy with Gevrey Φ

All contour shifts used ($w$: $c\to2\varepsilon$; $s$: $-2\varepsilon\to1+\varepsilon$; $z$: $\varepsilon\to-\varepsilon$)
require decay of $\widehat\Phi$-factors on vertical strips against at worst
polynomially growing kernels ($\log$-growth of $\zeta'/\zeta$, $|z|^{-1+\mathrm{Re}\,s}$
Γ-decay). Gevrey-2 $\Phi$ gives $e^{-c\sqrt{|t|}}$-decay; the twist translates the
decay centers by $|\tau|,|\tau'|\le(\log Q)^B$ — a finite translation, so every
shifted integral converges absolutely and uniformly on the window, with the
polylog losses of §5.4 as the only trace.

---

## 6. Disposition

Item 2 of `strip-theorem.md` §6 is COMPUTED (this document): the (P3)
bracketed caveat — "both members carry the identical $\widehat\Phi(\tfrac12+\text{shift})$
factor" — is now a derived identity, with the two boxed displays of §2.3/§3.6
as the exact statement. The two $\widehat\Phi$-factors arise by different routes
(direct Lemma 5′ at $(z,s)=(0,0)$ vs. $\zeta(1-s)$-pole then $\frac1z$-pole
degeneration of $(s-z,z)$) and land on the same values, for the structural
reason recorded in §4. One NEW obligation surfaced for the write-up:
the saturation term's $\widehat\Phi$-autocorrelation form (§5.2) must be the version
quoted in the (P-mom) main term. Remaining from round 3: item 3 (C_HLS) only.
