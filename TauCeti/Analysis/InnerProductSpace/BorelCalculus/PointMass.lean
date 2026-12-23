/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Spectral projections of points

Let $`a` be a normal operator on a complex Hilbert space with spectral measure $`P`. On the range of
the spectral projection $`P(\{\mu\})` of a point $`\mu`, the operator $`a` acts as multiplication by
$`\mu`. Consequently, if $`\mu` is not an eigenvalue of $`a`, then $`P(\{\mu\}) = 0`, and every
diagonal measure of $`P` assigns mass zero to $`\{\mu\}`.

## Main results

* {forward}`ContinuousLinearMap.comp_spectralPVM_proj_preimage_singleton`,
  {forward}`ContinuousLinearMap.apply_spectralPVM_proj_preimage_singleton`:
  $`a P(\{\mu\}) = \mu P(\{\mu\})`, from
  {name}`ContinuousLinearMap.mul_spectralPVM_proj_preimage_singleton` (made {tactic}`simp` here).
* {forward}`ContinuousLinearMap.spectralPVM_proj_preimage_singleton_eq_zero`: the spectral
  projection of a non-eigenvalue vanishes.
* {forward}`ContinuousLinearMap.diagMeasure_preimage_singleton_eq_zero`: the diagonal measures do
  not charge a non-eigenvalue.

## References

* J. B. Conway, _A Course in Functional Analysis_, 2nd ed., Springer (1990), §IX.2.
-/

public section

noncomputable section

open MeasureTheory TauCeti

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (a : H →L[ℂ] H) [IsStarNormal a]

attribute [simp] mul_spectralPVM_proj_preimage_singleton

/-- $`a P(\{\mu\}) = \mu P(\{\mu\})`, stated with the composition of continuous linear maps. -/
@[simp]
theorem comp_spectralPVM_proj_preimage_singleton (μ : ℂ) :
    a ∘L a.spectralPVM.proj (Subtype.val ⁻¹' {μ}) (measurable_subtypeVal
      (measurableSet_singleton μ)) =
      μ • a.spectralPVM.proj (Subtype.val ⁻¹' {μ})
        (measurable_subtypeVal (measurableSet_singleton μ)) := by
  rw [← mul_def]
  exact a.mul_spectralPVM_proj_preimage_singleton μ

/-- A normal operator {lean}`a` maps each vector $`P(\{\mu\}) x` to $`\mu P(\{\mu\}) x`. -/
@[simp]
theorem apply_spectralPVM_proj_preimage_singleton (μ : ℂ) (x : H) :
    a (a.spectralPVM.proj (Subtype.val ⁻¹' {μ}) (measurable_subtypeVal
      (measurableSet_singleton μ)) x) =
      μ • a.spectralPVM.proj (Subtype.val ⁻¹' {μ})
        (measurable_subtypeVal (measurableSet_singleton μ)) x :=
  congrArg (fun T : H →L[ℂ] H => T x) (a.comp_spectralPVM_proj_preimage_singleton μ)

/-- *Spectral projections of non-eigenvalues vanish.* If {lean}`μ` is not an eigenvalue of a normal
operator {lean}`a`, its spectral projection $`P(\{\mu\})` is zero. -/
theorem spectralPVM_proj_preimage_singleton_eq_zero {μ : ℂ}
    (hμ : ¬ Module.End.HasEigenvalue (a : H →ₗ[ℂ] H) μ) :
    a.spectralPVM.proj (Subtype.val ⁻¹' {μ}) (measurable_subtypeVal
      (measurableSet_singleton μ)) = 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [zero_apply]
  by_contra hx
  exact hμ (Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.2
    ⟨Module.End.mem_eigenspace_iff.2 (a.apply_spectralPVM_proj_preimage_singleton μ x), hx⟩))

/-- If {lean}`μ` is not an eigenvalue of a normal operator {lean}`a`, every diagonal measure of its
spectral measure assigns mass zero to $`\{\mu\}`. -/
theorem diagMeasure_preimage_singleton_eq_zero {μ : ℂ}
    (hμ : ¬ Module.End.HasEigenvalue (a : H →ₗ[ℂ] H) μ) (ξ : H) :
    a.diagMeasure ξ (Subtype.val ⁻¹' {μ}) = 0 :=
  a.spectralPVM_diag ξ ▸ (a.spectralPVM.proj_eq_zero_iff_forall_diag_apply_eq_zero _ _).1
    (a.spectralPVM_proj_preimage_singleton_eq_zero hμ) ξ

end ContinuousLinearMap
