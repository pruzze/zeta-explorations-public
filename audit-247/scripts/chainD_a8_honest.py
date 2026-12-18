from chainD_recompute import *
# Lemma trace, Step 3 as written: |avg int S P| <= (T/pi)[ log X (2 sqrtX/q + (q+1)^-1/2) + 2.08 sqrtX/(q-2) ]
# avg N = (T/2pi) ell_1, ell_1 = l + 2log2 - 1.  Relative prime part, charged 4 times.
def prime_part(x,e):
    q = exp(x); X = exp(L(x,e)); ell1 = l(x,e) + 2*log(2) - 1
    return (2/ell1)*( L(x,e)*(2*sqrt(X)/q + (q+1)**(-mpf(1)/2)) + mpf('2.08')*sqrt(X)/(q-2) )
def A8_honest(x,e):
    return offd(x,e) + buf(x,e) + 4*l(x,e)/T(x,e) + 4*prime_part(x,e) - H(lam(x))
for e,hi in ((mpf('0.5'),60),(mpf(1),30),(mpf(2),20)):
    r_print = largest_root(lambda x: A8_gap(x,e), 1.5, hi, 20000)
    r_hon   = largest_root(lambda x: A8_honest(x,e), 1.5, hi, 20000)
    x = r_print
    print(f"e0={float(e)}: printed-form root 10^{float(r_print/LN10):.3f}; with Lemma-trace Step-3 prime part: 10^{float(r_hon/LN10):.3f}")
    print(f"   at printed root: 4q^-1/2 = {float(4*exp(-x/2)):.4f}, 4*primepart(lemma) = {float(4*prime_part(x,e)):.4f}, 4l/T = {float(4*l(x,e)/T(x,e)):.4f}, budget H = {float(H(lam(x))):.4f}")
# more digits for 81904.13 and 1.7276e29
la = findroot(lambda la: H(la) - mpf('0.6044'), (mpf('0.5'), mpf('0.999')), solver='bisect', tol=1e-25)
print("H>=0.6044: log10 q >=", exp(1/(1-la))/LN10)
la = findroot(lambda la: H(la) - (mpf(2)/3 - mpf('0.01')), (mpf('0.5'), mpf('0.999')), solver='bisect', tol=1e-25)
print("H>=2/3-0.01: log10 q >=", exp(1/(1-la))/LN10, " log10 of that:", log10(exp(1/(1-la))/LN10))
# A8 under the MT budget (D.7 says thresholds unchanged)
for e,hi in ((mpf('0.5'),60),(mpf(1),30),(mpf(2),20)):
    Hs = lambda la: 2 - (cot(la/sqrt(2)) + la/sqrt(2))/sqrt(2)
    r = largest_root(lambda x: A8_gap(x,e,6,Hs), 1.5, hi, 20000)
    print(f"e0={float(e)}: A8 root under MT budget H*: 10^{float(r/LN10):.3f}")
