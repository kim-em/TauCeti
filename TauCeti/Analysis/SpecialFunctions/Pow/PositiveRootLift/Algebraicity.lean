/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Pow.PositiveRootLift.Basic
public import TauCeti.Analysis.SpecialFunctions.Pow.Real.Algebraicity
import scripts.DocRoles

set_option doc.verso true

/-!
# Algebraicity of root lifts

Every coordinate of the positive root lift of a tuple of algebraic numbers is algebraic
({forward}`TauCeti.isIntegral_positiveRootLift`): it is the rational real power $`x i^{1 / d}`, so
this is the case $`q = 1 / d` of {name}`Real.isIntegral_rpow_ratCast`.

## Main results

* {forward}`TauCeti.isIntegral_positiveRootLift`: if $`x(i)` is algebraic over $`\mathbb{Q}`, so is
  every {forward_lean (ns := TauCeti)}`positiveRootLift d x i`.
-/

public section

namespace TauCeti

variable {ι : Type*} {x : ι → ℝ} {i : ι}

/-- *Root lifts of algebraic numbers are algebraic.* If {lean}`x i` is algebraic over $`\mathbb{Q}`,
then so is {lean}`positiveRootLift d x i`, for every {lean}`d`. -/
theorem isIntegral_positiveRootLift (hx : IsIntegral ℚ (x i)) (d : ℕ) :
    IsIntegral ℚ (positiveRootLift d x i) := by
  rw [positiveRootLift_apply]
  simpa using Real.isIntegral_rpow_ratCast hx (d : ℚ)⁻¹

end TauCeti
