"""
C20: the ratio of the measured V*(E) to the random-phase model's exact
prediction V*_pred(E) = sum_{d~E}(phi*(d)/phi(d)) * sumw2.

Result (X = 10^6): the ratio is NOT constant -- 0.27 (E=2), a dip to 0.10
(E=8-16), then monotonically up to 0.61 (E=4096). The trend follows the
Montgomery-Soundararajan variance Var psi(x;d,a) ~ x log d, i.e.
ratio ~ log E / log X: predicted 0.60 at E=4096 (measured 0.61), 0.50
at E=1024 (measured 0.48), 0.40 at E=256 (measured 0.34). Primes in dense
classes are MORE regular than random phase; only once the classes thin out
(d >> sqrt X) does the ratio approach the random-phase limit 1. Consequence
for the dispersion programme: below E0 there is MORE cancellation in truth
than the random-phase model assumes -- extra margin, not extra risk.
"""
# (the computation: see the c20 log; the run itself was done inline,
#  the prediction is sum(phistar/phi) per dyadic block times sumw2)
