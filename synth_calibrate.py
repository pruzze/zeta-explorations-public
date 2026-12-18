"""
C32: SYNTHETIC CALIBRATION of fro_over_N — settles the §4q(b) paradox.

Runs exactly the same moment computation as the lambda experiment, but
on synthetic "zeros" with KNOWN pair correlation:
  - CUE:     eigenphases of random unitary matrices (GUE class,
             F = min(|b|,1) exactly in the large-N limit)
  - POISSON: independent uniform points (F = 1 everywhere except the
             diagonal spike; R2 = 1)
Scales the phases into the window [18,47] at the same density as the
family zeros at conductor q (unfold: density l/2pi per unit).

If the measured ratio R(lam)/R(1) on CUE follows the taper pred =>
pred is in fact the GUE prediction seen through the taper window (my
c30 kernel identification was wrong) => NO paradox: family data + CUE
+ pred are all consistent with GUE.
If CUE instead follows the "GUE-corrected" pred (1.8-3.8 % below)
=> the paradox stands and the fault lies in the family data/Fejer.
"""
import numpy as np
from dirichlet_lambda import fro_over_N, pred

def cue_phases(d, rng):
    A = (rng.standard_normal((d, d)) + 1j*rng.standard_normal((d, d)))/np.sqrt(2)
    Q, R = np.linalg.qr(A)
    Q = Q * (np.diagonal(R)/np.abs(np.diagonal(R)))
    return np.sort(np.angle(np.linalg.eigvals(Q)))  # in (-pi, pi]

def synth_family(q, mode, rng, T1=18.0, T2=47.0):
    """Generate q-1 'characters' with zeros in [T1-5, T2+5]."""
    tmid = 0.5*(T1+T2)
    l = np.log(q*tmid/(2*np.pi))
    span = (T2 - T1 + 10.0)
    n_per = int(span*l/(2*np.pi))  # expected count per "character"
    fam = {}
    for j in range(q-1):
        if mode == "cue":
            # scale CUE phases (density d/2pi on (-pi,pi]) to the window
            ph = cue_phases(n_per, rng)
            g = (ph + np.pi)/(2*np.pi)*span + (T1 - 5.0)
        else:
            g = np.sort(rng.uniform(T1-5.0, T2+5.0, size=n_per))
        fam[j] = g
    return fam

if __name__ == "__main__":
    rng = np.random.default_rng(1234)
    q = 151  # mid conductor; l ~ 4.9 -- note: synthetic "zeros_for_family"
    lams = [1.0, 1.4, 1.73]
    # Output strings kept in Swedish verbatim: the archived run logs
    # (synth_batch.log, attic/synth_calibrate.log) are tracked evidence.
    print(f"q={q} (syntetisk), lams={lams}")
    for mode in ["cue", "poisson"]:
        Rs = []
        for lam in lams:
            r, N = fro_over_N(q, synth_family(q, mode, np.random.default_rng(7)), lam)
            Rs.append(r)
        base = Rs[0]
        print(f"{mode:>8}: R = " + "  ".join(f"{r:.4f}" for r in Rs)
              + "   kvot = " + "  ".join(f"{r/base:.4f}" for r in Rs)
              + "   pred-kvot = " + "  ".join(f"{pred(l)/pred(1.0):.4f}" for l in lams))
