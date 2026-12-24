/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Projection.KZero.Countable
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.StableComponent.Countable
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Basic
public import TauCeti.Analysis.Normed.Algebra.Unitization.Separable
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Unitization.Basic

set_option doc.verso true

/-!
# The $`K`-groups of a separable C⋆-algebra are countable

The unitization of a separable C⋆-algebra $`A` is separable
({name}`Unitization.instSeparableSpace`). Hence its projection $`K_0`-group and its stable component
group are countable ({name}`TauCeti.ProjectionKZero.instCountableOfSeparableSpace` and
{name}`TauCeti.StableComponentGroup.instCountableOfSeparableSpace`), and so are their subgroups
{name}`TauCeti.UnitizationKZero` and {name}`TauCeti.UnitizationKOne`, applied to $`\mathbb{C}` and
$`A`. Instance search finds both facts, with no further declaration; these examples check it.
-/

public section

namespace TauCeti

variable {A : Type*} [NonUnitalCStarAlgebra A] [TopologicalSpace.SeparableSpace A]

/-- `K₀` of a separable C⋆-algebra is countable, by instance search. -/
example : Countable (UnitizationKZero ℂ A) :=
  inferInstance

/-- `K₁` of a separable C⋆-algebra is countable, by instance search. -/
example : Countable (UnitizationKOne ℂ A) :=
  inferInstance

end TauCeti
