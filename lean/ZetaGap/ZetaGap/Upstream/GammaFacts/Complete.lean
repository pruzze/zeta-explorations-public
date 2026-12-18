/-
Vendored from https://github.com/anthropics/zeta-23-lean
at tag v1.0 (commit 3635e74826a4c1fcece7d1cd2b6fa75e43a00510), file Zeta23/GammaFacts/Complete.lean.
Copyright (c) 2026 Anthropic, PBC; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
See the NOTICE file at the root of this repository.
Local modifications: module imports renamed from `Zeta23.*` to `ZetaGap.Upstream.*`;
no other changes besides this header.
-/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/Complete.lean — assembly of H-Γ:
All nine fields of Zeta23.GammaFacts ([eq:mufacts] + the Γ-halves of [eq:muints])
are proved: even/smooth (Zeta23/GammaFacts.lean), monotoneOn/mu_zero_le/
neg_one_lt_mu_zero/deriv_bound (Zeta23/GammaFacts/Mu.lean, via the digamma
partial-fraction series), stirling (Zeta23/GammaFacts/StirlingVert.lean, C = 20/2π),
int_mu/int_mu_sq (Zeta23/GammaFacts/IntMu.lean, from stirling + FTC).
-/
import ZetaGap.Upstream.Hypotheses
import ZetaGap.Upstream.GammaFacts
import ZetaGap.Upstream.GammaFacts.Mu
import ZetaGap.Upstream.GammaFacts.IntMu
import ZetaGap.Upstream.GammaFacts.StirlingVert

noncomputable section

namespace Zeta23

/-- GammaFacts from any Stirling bound for μ (the only analytically deep field). -/
theorem gammaFacts_of_stirling (hst : MuInts.StirlingHyp) : GammaFacts :=
  ⟨mu_even, mu_smooth, MuFields.mu_monotoneOn, MuFields.mu_zero_le, MuFields.neg_one_lt_mu_zero,
    hst, MuFields.mu_deriv_bound, MuInts.int_mu_of_stirling hst, MuInts.int_mu_sq_of_stirling hst⟩

/-- **H-Γ, unconditionally.** -/
theorem gammaFacts : GammaFacts := gammaFacts_of_stirling StirlingVert.mu_stirling

end Zeta23
