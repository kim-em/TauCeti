/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Real scalars for continuous linear endomorphisms over real algebras

For a topological module $`E` over a commutative real algebra $`\mathbb{k}` (for example an
{name (scope := "Mathlib.Analysis.RCLike.Basic")}`RCLike`
field), restricting the scalar action along $`\mathbb{R} \to \mathbb{k}` gives a real algebra
structure on the continuous linear endomorphisms from $`E` to $`E` (continuous $`\mathbb{k}`-linear
maps), compatible with the $`\mathbb{k}`-action.

## Main definitions and results

* {forward}`ContinuousLinearMap.realAlgebra`: the real {name}`Algebra` structure on the continuous
  $`\mathbb{k}`-linear endomorphisms of $`E` obtained by restricting scalars along
  $`\mathbb{R} \to \mathbb{k}`.
* {forward}`ContinuousLinearMap.realIsScalarTower`: with this structure, the actions of
  $`\mathbb{R}` and $`\mathbb{k}` on the continuous $`\mathbb{k}`-linear endomorphisms of $`E` form
  a scalar tower ({name}`IsScalarTower`).

Neither declaration is registered as a global typeclass instance when this module is imported. At
$`\mathbb{k} = \mathbb{R}` and $`\mathbb{k} = \mathbb{C}`, and whenever $`E` carries its own real
structure, Mathlib's {name}`ContinuousLinearMap.algebra` already provides a real algebra structure.
Enable the real algebra locally with
{syntax command}`attribute [local instance] ContinuousLinearMap.realAlgebra`.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [CommSemiring 𝕜] [Algebra ℝ 𝕜] [TopologicalSpace E] [AddCommGroup E]
  [Module 𝕜 E] [ContinuousConstSMul 𝕜 E] [IsTopologicalAddGroup E]

/-- The real algebra structure on continuous linear endomorphisms of a topological module over a
commutative real algebra {lean}`𝕜`, obtained by restricting scalars along
$`\mathbb{R} \to \mathbb{k}`, so that
$`r \cdot T = \operatorname{algebraMap}_{\mathbb{R},\mathbb{k}}(r) \cdot T`. -/
@[reducible]
def realAlgebra : Algebra ℝ (E →L[𝕜] E) :=
  Algebra.restrictScalars ℝ 𝕜 (E →L[𝕜] E)

attribute [local instance] realAlgebra

/-- With {name}`ContinuousLinearMap.realAlgebra`, the real and {lean}`𝕜`-scalar actions on
continuous linear endomorphisms form a scalar tower. -/
theorem realIsScalarTower : IsScalarTower ℝ 𝕜 (E →L[𝕜] E) :=
  IsScalarTower.restrictScalars ℝ 𝕜 (E →L[𝕜] E)

end ContinuousLinearMap

end
