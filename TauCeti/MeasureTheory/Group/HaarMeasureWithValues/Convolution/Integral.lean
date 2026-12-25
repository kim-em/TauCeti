/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Hecke.Action
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral of a convolution

For an $`A`-valued Haar measure $`\mu` on a Hausdorff topological group $`G` and locally constant
functions $`f_1`, $`f_2` with compact support,
$`\int (f_1 \star f_2) \, d\mu = \left(\int f_1 \, d\mu\right) \left(\int f_2 \, d\mu\right)`. This
is the integrated action of the trivial representation of $`G` on $`A`, which acts through the
integral ({name}`TauCeti.HaarMeasureWithValues.integratedAction_trivial`), turning convolution into
composition ({name}`TauCeti.HaarMeasureWithValues.integratedAction_convolution`). Only left
invariance of $`\mu` is used, so no unimodularity is needed.

## Main results

* {forward}`TauCeti.HaarMeasureWithValues.integral_convolution`:
  $`\int (f_1 \star f_2) = \left(\int f_1\right) \left(\int f_2\right)`.
* {forward}`TauCeti.HeckeAlgebra.integral_mul`: the same in the Hecke algebra.
-/

public section

open LocallyConstant

namespace TauCeti

namespace HaarMeasureWithValues

variable {A G : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] (μ : HaarMeasureWithValues A G)

/-- *The integral of a convolution* is the product of the integrals:
$`\int (f_1 \star f_2) \, d\mu = \left(\int f_1 \, d\mu\right) \left(\int f_2 \, d\mu\right)`. -/
@[simp]
theorem integral_convolution (f₁ f₂ : compactlySupported A G A) :
    μ.integral (μ.convolution f₁ f₂) = μ.integral f₁ * μ.integral f₂ := by
  simpa using integratedAction_convolution μ (Representation.trivial A G A) f₁ f₂ 1

end HaarMeasureWithValues

namespace HeckeAlgebra

variable {A G : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] {μ : HaarMeasureWithValues A G}

/-- The integral of a product in the Hecke algebra is the product of the integrals. -/
theorem integral_mul (f₁ f₂ : HeckeAlgebra μ) :
    μ.integral (f₁ * f₂).toCompactlySupported =
      μ.integral f₁.toCompactlySupported * μ.integral f₂.toCompactlySupported := by
  simp

end HeckeAlgebra

end TauCeti
