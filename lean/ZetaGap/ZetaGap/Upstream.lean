/-
  ZetaGap/Upstream.lean

  Umbrella for the material vendored from
  https://github.com/anthropics/zeta-23-lean at tag v1.0
  (commit 3635e74826a4c1fcece7d1cd2b6fa75e43a00510), Apache License 2.0,
  Copyright (c) 2026 Anthropic, PBC.  See the NOTICE file at the root of
  this repository; every vendored file carries its own provenance header
  stating the upstream path and the local modifications.

  What is vendored (formalization-plan.md §4, milestone M0):

  * `LinAlg/*` + `ZeroSide/RankTraceMult` — the rank–trace/inertia layer
    (`RHLinalg.rank_trace_ineq`, `rank_trace_ineq_two`,
    `vonNeumann_trace_ineq`, `posIndex`, Sylvester, Weyl, and the
    multiplicity-aware `rank_trace_mult`).  Nodes Z4, Z5, Z6, Z10.
  * `Defs` + `Poisson/PaperFT` — the abstract data layer (`ZeroConfig`,
    `Params`, `paperFT`) that the Taper files elaborate against.
  * `Taper/{Basic,Norms,Strip,Params,Gevrey,GevreyPhi,GevreyRamps}` — the
    window: `rhoTwo` (the article's ϱ_B), `gevreyProfile_rhoTwo`, the
    Gevrey L¹ derivative bounds (`integral_abs_iteratedDeriv_phi_le`,
    `Params.gevreyPhiBound_of_profile`) and the strip factor
    (`Taper.norm_phiHat_le`).  Nodes D1, D2, Z11, Z13-input.

  What is vendored (formalization-plan.md §4, milestone M3 — the family
  input bundle's five inhabitants and their import closure, 65 files):

  * `ThmE/{GammaFactsChiProof,LocalCountChi,MainTermChi,ChebCoprime}` and
    `MV/{Spacing,Quadratic,EigenIdentity,Eigen,Duality,Final}` — the five
    theorems `FamilyInputs.lean` names (`gammaFactsChi_uniform`,
    `localCountChi_uniform_proof`, `mainChi_uniform_aux`,
    `chebyshevMertensCoprimeBounded`, `mv_hilbert`), discharging the W2
    hypotheses `GammaUniform`/`LocalCountUniform`/`RvMUniform`/
    `ChebUniform`/`MVUniform`.
  * Their transitive closure: `ThmE/*` (statement/backlund/contour-count
    layer), `RvM/*`, `GammaFacts/*`, `Analytic/*`, `Assembly` +
    `Assembly/Inputs`, `Chebyshev`, `Hypotheses`, `Statement{,/Seam,
    /SeamClosed}`, `MV`, `Defs/Counting`, `Prelude/InstancePriorities`,
    `PrimeSideTemp`, `TracesBoundsE`, `WeilEF/{GammaRBracket,XiLogDeriv}`,
    `ZetaReflect`, and `FromPNTPlus/*` (12 files; these are
    PrimeNumberTheoremAnd-derived — see NOTICE and their headers).
    NONE of this closure touches `Taper/Decay`, `Taper/Fourier` or the
    `Taper` umbrella, so the ψ-envelope exclusion below is preserved.

  What is deliberately NOT vendored — do not add it later without reading
  formalization-plan.md §4 "Vendor `Taper` with care":

  * `Taper/Decay.lean`, `Taper/Fourier.lean` and the `Zeta23/Taper.lean`
    umbrella — upstream's POLYNOMIAL decay envelope
    `|φ̂(r)| ≤ ψ(r) = min(L, 2/|r|, c_ϱ/(w r²))` (`abs_phiHatR_le_psi`).
    The article's window is in the paper precisely to beat this envelope
    with a stretched exponential (node Z12, to be proved here, not
    imported); silently inheriting ψ is the single most likely way to
    formalize a false theorem.  The inert *definitions* named `psi`
    remain inside the vendored `Defs.lean`/`Taper/Basic.lean`/
    `Taper/Params.lean` (removing them would be invasive surgery), but no
    theorem bounding `φ̂` by them is present in this tree.
-/
import ZetaGap.Upstream.Defs
import ZetaGap.Upstream.Poisson.PaperFT
import ZetaGap.Upstream.LinAlg
import ZetaGap.Upstream.ZeroSide.RankTraceMult
import ZetaGap.Upstream.Taper.Basic
import ZetaGap.Upstream.Taper.Norms
import ZetaGap.Upstream.Taper.Strip
import ZetaGap.Upstream.Taper.Params
import ZetaGap.Upstream.Taper.Gevrey
import ZetaGap.Upstream.Taper.GevreyPhi
import ZetaGap.Upstream.Taper.GevreyRamps
import ZetaGap.Upstream.ThmE.GammaFactsChiProof
import ZetaGap.Upstream.ThmE.LocalCountChi
import ZetaGap.Upstream.ThmE.MainTermChi
import ZetaGap.Upstream.ThmE.ChebCoprime
import ZetaGap.Upstream.MV.Final
