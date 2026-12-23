/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Integral
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Compressing a projection-valued measure to a commuting subspace

Let $`P` be a projection-valued measure on $`X` acting on a Hilbert space $`H`, and let $`U` be a
closed subspace of $`H` whose orthogonal projection $`Q` commutes with every projection $`P(B)`.
Then each $`P(B)` maps $`U` into itself, and the restrictions $`B \mapsto P(B)|_U` form a
projection-valued measure {forward}`TauCeti.ProjValMeasure.compress` (applied to $`P`, $`U` and the
commutation hypothesis $`hU`) on $`U`, the *compression* of $`P` to $`U`. Its diagonal measure at
$`u \in U` is the diagonal measure of $`P` at $`u`, it has zero projection on $`B` exactly when
$`P(B) Q = 0`, and its bounded Borel integrals are the restrictions to $`U` of those of $`P`.

For the spectral measure $`P_A` of a self-adjoint operator $`A`, the subspaces with this commutation
property are exactly those reducing $`A`, and the compression of $`P_A` is the spectral measure of
the reduced part of $`A`
({name (scope := "TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Reducing")}`IsSelfAdjoint.spectralPVM_restrict`).

## Main declarations

* {forward}`TauCeti.ProjValMeasure.compress`: the compression of $`P` to $`U`.
* {forward}`TauCeti.ProjValMeasure.coe_compress_proj_apply`,
  {forward}`TauCeti.ProjValMeasure.compress_diag`: its projections and diagonal measures.
* {forward}`TauCeti.ProjValMeasure.compress_proj_eq_zero_iff`: $`P(B)|_U = 0` exactly when
  $`P(B) Q = 0`.
* {forward}`TauCeti.ProjValMeasure.coe_compress_integral_apply`: bounded Borel integrals against the
  compression are the restrictions of those against $`P`.

## References

* G. Teschl, _Mathematical Methods in Quantum Mechanics_, Graduate Studies in Mathematics 99,
  AMS 2009, Lemma 2.24 and Corollary 4.6 (reduction by a projection commuting with the spectral
  projections).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace TauCeti.ProjValMeasure

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (P : ProjValMeasure X H) (U : Submodule ℂ H) [CompleteSpace U]
  (hU : ∀ B hB, Commute (P.proj B hB) U.starProjection)

/-- The *compression* of a projection-valued measure {lean}`P` to a closed subspace {lean}`U` whose
orthogonal projection commutes with every projection of {lean}`P`: the projection-valued measure on
{lean}`U` whose projection on $`B` is the restriction of $`P(B)` to {lean}`U`. -/
noncomputable def compress : ProjValMeasure X U where
  proj B hB := (P.proj B hB).restrict fun _ hx ↦
    Submodule.apply_mem_of_commute_starProjection (hU B hB).symm hx
  diag u := P.diag u
  diag_finite u := P.diag_finite u
  inner_proj B hB u := by
    rw [Submodule.coe_inner, ContinuousLinearMap.coe_restrict_apply]
    exact P.inner_proj B hB u
  proj_univ := by
    ext u
    simp
  proj_inter B₁ B₂ hB₁ hB₂ := by
    ext u
    simp [← P.proj_inter B₁ B₂ hB₁ hB₂]

/-- The projections of the compression are the restrictions of the projections of {lean}`P`. -/
@[simp]
theorem coe_compress_proj_apply (B : Set X) (hB : MeasurableSet B) (u : U) :
    ((P.compress U hU).proj B hB u : H) = P.proj B hB u := by
  rfl

/-- The diagonal measure of the compression at $`u \in U` is the diagonal measure of {lean}`P` at
{lean}`u`. -/
@[simp]
theorem compress_diag (u : U) : (P.compress U hU).diag u = P.diag u := by
  rfl

/-- The compression of {lean}`P` to {lean}`U` vanishes on {lean}`B` exactly when $`P(B)` vanishes on
{lean}`U`, that is, when $`P(B) Q = 0` for the orthogonal projection $`Q` onto {lean}`U`. -/
theorem compress_proj_eq_zero_iff (B : Set X) (hB : MeasurableSet B) :
    (P.compress U hU).proj B hB = 0 ↔ P.proj B hB * U.starProjection = 0 := by
  rw [Submodule.mul_starProjection_eq_zero_iff]
  exact ⟨fun h u hu ↦ congr(($h ⟨u, hu⟩ : H)), fun h ↦ ContinuousLinearMap.ext fun u ↦
    Subtype.ext (h u u.property)⟩

/-- The bounded Borel integrals against the compression are the restrictions to {lean}`U` of the
integrals against {lean}`P`. -/
@[simp]
theorem coe_compress_integral_apply (f : BoundedBorelFunction X) (u : U) :
    ((P.compress U hU).integral f u : H) = P.integral f u := by
  induction f using BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on with
  | hp =>
    exact isClosed_eq
      (continuous_subtypeVal.comp ((P.compress U hU).continuous_integral.clm_apply
        continuous_const))
      (P.continuous_integral.clm_apply continuous_const)
  | ih s =>
    simp [integral_ofSimpleFunc, sum_apply]

end TauCeti.ProjValMeasure
