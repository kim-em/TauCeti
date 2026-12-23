/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjoint functionals

For a continuous linear map $`K` into a real inner product space,
$`\operatorname{adjointFunctional}(K, v)` is the continuous functional
$`\langle v, K \cdot \rangle`. Its definition needs neither an inner product on the source nor
completeness. On Hilbert spaces it is the inner product with the Hilbert adjoint applied to $`v`.

## Main declarations

* {forward}`TauCeti.adjointFunctional`: the functional induced by $`K` and $`v`.
* {forward}`TauCeti.adjointFunctional_apply`: its value at a vector.
* {forward}`TauCeti.adjointFunctional_eq_innerSL_adjoint`: its relation to the Hilbert adjoint.
* {forward}`ContinuousLinearMap.toDual_comp_eq_toDual_adjoint`: the same relation for the Riesz
  isomorphism,
  $`\operatorname{toDual}(\mathbb{R}, V, v) \circ L = \operatorname{toDual}(\mathbb{R}, H, L^\dagger(v))`.
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace TauCeti

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The functional $`K^* v = \langle v, K \cdot \rangle` on {lean}`U`, for a continuous linear map
{lean}`K` from {lean}`U` to an inner product space {lean}`V` and {lean}`v` in {lean}`V`. -/
def adjointFunctional (K : U →L[ℝ] V) (v : V) : StrongDual ℝ U :=
  (innerSL ℝ v).comp K

/-- The adjoint functional is {lean}`innerSL ℝ v` composed with {lean}`K`. -/
theorem adjointFunctional_def (K : U →L[ℝ] V) (v : V) :
    adjointFunctional K v = (innerSL ℝ v).comp K := (rfl)

/-- The adjoint functional at {lean}`u` is {lean}`⟪v, K u⟫_ℝ`. -/
@[simp]
theorem adjointFunctional_apply (K : U →L[ℝ] V) (v : V) (u : U) :
    adjointFunctional K v u = ⟪v, K u⟫_ℝ := by
  rw [adjointFunctional_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply]

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- On Hilbert spaces the adjoint functional $`K^* v` is the inner product with the Hilbert adjoint
of $`K` applied to {lean}`v`. -/
theorem adjointFunctional_eq_innerSL_adjoint (L : H →L[ℝ] V) (v : V) :
    adjointFunctional L v = innerSL ℝ (adjoint L v) := by
  ext x
  rw [adjointFunctional_apply, innerSL_apply_apply, adjoint_inner_left]

/-- On Hilbert spaces, precomposing the Riesz functional $`\langle v, \cdot \rangle` with {lean}`L`
gives the Riesz functional of $`L^\dagger v`. -/
theorem _root_.ContinuousLinearMap.toDual_comp_eq_toDual_adjoint (L : H →L[ℝ] V) (v : V) :
    (InnerProductSpace.toDual ℝ V v).comp L = InnerProductSpace.toDual ℝ H (adjoint L v) := by
  ext x
  rw [comp_apply, InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
    adjoint_inner_left]

end TauCeti
