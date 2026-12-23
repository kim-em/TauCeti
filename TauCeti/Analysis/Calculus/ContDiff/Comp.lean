/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
import scripts.DocRoles

set_option doc.verso true

/-!
# Smoothness of iterates

The iterate of a map which is $`C^n` along an orbit is $`C^n` at its starting point
({forward}`TauCeti.contDiffAt_iterate`), as in the differentiable case
{name (scope := "TauCeti.Analysis.Calculus.FDeriv.Comp")}`TauCeti.differentiableAt_iterate`. The
starting point need not be fixed.

## Main results

* {forward}`TauCeti.contDiffAt_iterate`: iterates are $`C^n` along $`C^n` orbits.
-/

public section

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

namespace TauCeti

/-- *Iterates are $`C^n` along $`C^n` orbits.* If {lean}`f` is $`C^n` at the first {lean}`k` points
$`f^j x`, $`j < k`, of the orbit of {lean}`x`, then $`f^k` is $`C^n` at {lean}`x`. The point
{lean}`x` need not be fixed. -/
theorem contDiffAt_iterate {n : WithTop ℕ∞} {f : E → E} {x : E} :
    ∀ {k : ℕ}, (∀ j < k, ContDiffAt 𝕜 n f (f^[j] x)) → ContDiffAt 𝕜 n f^[k] x
  | 0, _ => contDiffAt_id
  | k + 1, h => by
    rw [Function.iterate_succ']
    exact (h k (by omega)).comp x (contDiffAt_iterate fun j hj ↦ h j (by omega))

end TauCeti
