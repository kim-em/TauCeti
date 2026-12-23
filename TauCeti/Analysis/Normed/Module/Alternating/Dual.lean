/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.Topology.Algebra.Module.FiniteDimension
import scripts.DocRoles

set_option doc.verso true

/-!
# The exterior power as the dual of alternating forms

Let $`E` be a finite-dimensional normed space over a complete nontrivially normed field
$`\mathbb{k}`. The $`k`-vectors $`\bigwedge^k_{\mathbb{k}} E` and the continuous alternating
$`k`-forms (continuous alternating maps from $`E^k` to $`\mathbb{k}`) are dual to each other: a
$`k`-vector $`\xi` acts on forms by $`\omega \mapsto L_{\omega} \xi`, where $`L_{\omega}`, a
$`\mathbb{k}`-linear map from $`\bigwedge^k_{\mathbb{k}} E` to $`\mathbb{k}`, is the linear map
induced by $`\omega`. On a wedge of vectors this is evaluation,
$`(v_1 \land \cdots \land v_k)(\omega) = \omega (v_1, \ldots, v_k)`. This file packages the pairing
as the linear equivalence {forward}`exteriorPower.formDualEquiv` of $`\bigwedge^k_{\mathbb{k}} E`
with the native normed dual {name}`StrongDual` of the space of continuous alternating maps
{name}`ContinuousAlternatingMap` from $`E^k` (indexed by {name}`Fin` $`k`) to $`\mathbb{k}`.

The equivalence uses no norm on $`\bigwedge^k_{\mathbb{k}} E`. Through it, the dual of the operator
norm of forms becomes a norm on $`k`-vectors; on a real inner product space the operator norm of
forms is the comass, and this dual norm is the mass norm of $`k`-vectors, which is compared with the
inner product norm in {module -checked}`TauCeti.Analysis.InnerProductSpace.Comass`.

## Main declarations

* {forward}`exteriorPower.continuousAlternatingMapLinearEquiv`: continuous alternating maps on $`E`
  are the linear maps on $`\bigwedge^k_{\mathbb{k}} E`.
* {forward}`exteriorPower.formDualEquiv`: the linear equivalence over $`\mathbb{k}` between
  $`\bigwedge^k_{\mathbb{k}} E` and the {name}`StrongDual` of the continuous alternating $`k`-forms
  on $`E`.
* {forward}`exteriorPower.formDualEquiv_ιMulti_apply`: a wedge of vectors evaluates forms.

## References

* H. Federer, _Geometric Measure Theory_, §1.4 and §1.8.
-/

public section

noncomputable section

open Module

namespace exteriorPower

variable (𝕜 E : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] (k : ℕ)

section ContinuousAlternatingMap

variable (N : Type*) [AddCommGroup N] [Module 𝕜 N] [TopologicalSpace N] [ContinuousAdd N]
  [ContinuousSMul 𝕜 N]

/-- The universal property of {lean}`⋀[𝕜]^k E` for continuous alternating maps: on a
finite-dimensional normed space, the continuous alternating {lean}`k`-linear maps to {lean}`N` are
the linear maps {lean}`⋀[𝕜]^k E →ₗ[𝕜] N`. -/
def continuousAlternatingMapLinearEquiv : (E [⋀^Fin k]→L[𝕜] N) ≃ₗ[𝕜] ⋀[𝕜]^k E →ₗ[𝕜] N :=
  AlternatingMap.toContinuousAlternatingMap.symm.trans alternatingMapLinearEquiv

variable {𝕜 E k N}

/-- The linear map on {lean}`⋀[𝕜]^k E` induced by a continuous alternating map {lean}`f` is the one
induced by {lean}`f` as an alternating map. -/
theorem continuousAlternatingMapLinearEquiv_apply (f : E [⋀^Fin k]→L[𝕜] N) :
    continuousAlternatingMapLinearEquiv 𝕜 E k N f =
      alternatingMapLinearEquiv f.toAlternatingMap := by
  simp [continuousAlternatingMapLinearEquiv]

/-- The linear map induced by {lean}`f` sends $`v_1 \land \cdots \land v_k` to
$`f (v_1, \ldots, v_k)`. -/
@[simp]
theorem continuousAlternatingMapLinearEquiv_apply_ιMulti (f : E [⋀^Fin k]→L[𝕜] N)
    (v : Fin k → E) : continuousAlternatingMapLinearEquiv 𝕜 E k N f (ιMulti 𝕜 k v) = f v := by
  simp [continuousAlternatingMapLinearEquiv_apply]

/-- The continuous alternating map induced by a linear map {lean}`F` on {lean}`⋀[𝕜]^k E` sends
{lean}`v` to $`F (v_1 \land \cdots \land v_k)`. -/
@[simp]
theorem continuousAlternatingMapLinearEquiv_symm_apply (F : ⋀[𝕜]^k E →ₗ[𝕜] N) (v : Fin k → E) :
    (continuousAlternatingMapLinearEquiv 𝕜 E k N).symm F v = F (ιMulti 𝕜 k v) := by
  rw [← continuousAlternatingMapLinearEquiv_apply_ιMulti, LinearEquiv.apply_symm_apply]

end ContinuousAlternatingMap

/-- The identification of the {lean}`k`-vectors {lean}`⋀[𝕜]^k E` of a finite-dimensional normed
space with the dual of the continuous alternating {lean}`k`-forms: $`\xi` acts on a form $`\omega`
through the linear map on {lean}`⋀[𝕜]^k E` induced by $`\omega`, so that
$`v_1 \land \cdots \land v_k` evaluates $`\omega` at $`(v_1, \ldots, v_k)`
({forward}`exteriorPower.formDualEquiv_ιMulti_apply`). -/
def formDualEquiv : ⋀[𝕜]^k E ≃ₗ[𝕜] StrongDual 𝕜 (E [⋀^Fin k]→L[𝕜] 𝕜) :=
  (evalEquiv 𝕜 (⋀[𝕜]^k E)).trans
    ((continuousAlternatingMapLinearEquiv 𝕜 E k 𝕜).dualMap.trans LinearMap.toContinuousLinearMap)

variable {𝕜 E k}

/-- A {lean}`k`-vector {lean}`ξ` acts on a form {lean}`ω` through the linear map on {lean}`⋀[𝕜]^k E`
induced by {lean}`ω`. -/
theorem formDualEquiv_apply (ξ : ⋀[𝕜]^k E) (ω : E [⋀^Fin k]→L[𝕜] 𝕜) :
    formDualEquiv 𝕜 E k ξ ω = continuousAlternatingMapLinearEquiv 𝕜 E k 𝕜 ω ξ := by
  simp [formDualEquiv]

/-- The wedge $`v_1 \land \cdots \land v_k` evaluates a form {lean}`ω` at $`(v_1, \ldots, v_k)`. -/
@[simp]
theorem formDualEquiv_ιMulti_apply (v : Fin k → E) (ω : E [⋀^Fin k]→L[𝕜] 𝕜) :
    formDualEquiv 𝕜 E k (ιMulti 𝕜 k v) ω = ω v := by
  simp [formDualEquiv_apply]

end exteriorPower
