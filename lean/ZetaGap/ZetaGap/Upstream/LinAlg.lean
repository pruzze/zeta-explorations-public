/-
Vendored from https://github.com/anthropics/zeta-23-lean
at tag v1.0 (commit 3635e74826a4c1fcece7d1cd2b6fa75e43a00510), file Zeta23/LinAlg.lean.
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
import ZetaGap.Upstream.LinAlg.HermitianPosPart
import ZetaGap.Upstream.LinAlg.Inertia
import ZetaGap.Upstream.LinAlg.PosIndex
import ZetaGap.Upstream.LinAlg.RankTrace
import ZetaGap.Upstream.LinAlg.Sylvester
import ZetaGap.Upstream.LinAlg.VonNeumann
import ZetaGap.Upstream.LinAlg.Weyl
