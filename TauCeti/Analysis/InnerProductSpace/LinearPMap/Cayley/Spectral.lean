/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.PointMass
public import TauCeti.Analysis.Normed.Operator.LinearPMap.Cayley
import scripts.DocRoles

set_option doc.verso true

/-!
# The spectral measure of the Cayley transform at its singular point

Let $`A` be a partial linear map on a complex Hilbert space with $`-i` as a resolvent point, for
instance a self-adjoint one, and let $`U` be its Cayley transform {name}`LinearPMap.cayley` of $`A`.
Since $`1` is not an eigenvalue of $`U` ({name}`LinearPMap.not_hasEigenvalue_cayley_one`), the
spectral projection of the point $`1` for the spectral measure of a normal $`U` vanishes, and every
diagonal measure of that spectral measure assigns mass zero to $`\{1\}`.

This is the null set on which the inverse Cayley map $`w \mapsto i (1 + w) / (1 - w)` is singular,
so the value chosen for that map at $`1` does not affect the real spectral measure of $`A` obtained
by reindexing the spectral measure of $`U` along it.

## Main results

* {forward}`LinearPMap.spectralPVM_cayley_proj_preimage_singleton_one_eq_zero`: the spectral
  projection of $`U` at $`1` is zero.
* {forward}`LinearPMap.diagMeasure_cayley_preimage_singleton_one_eq_zero`: every diagonal measure of
  the spectral measure of $`U` assigns mass zero to $`\{1\}`.

## References

* K. Schmüdgen, _Unbounded Self-adjoint Operators on Hilbert Space_, Section 13.1.
-/

public section

open Complex

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H} [IsStarNormal A.cayley]

/-- *The Cayley spectral projection at $`1` vanishes.* If $`-i` is a resolvent point of {lean}`A`
and its Cayley transform is normal, as for self-adjoint {lean}`A`
({name (scope := "TauCeti.Analysis.InnerProductSpace.LinearPMap.Cayley.Basic")}`IsSelfAdjoint.isStarNormal_cayley`),
the spectral projection of the Cayley transform at the point $`1` is zero. -/
@[simp]
theorem spectralPVM_cayley_proj_preimage_singleton_one_eq_zero (h : -I ∈ A.continuousResolventSet) :
    A.cayley.spectralPVM.proj (Subtype.val ⁻¹' {1})
      (measurable_subtypeVal (measurableSet_singleton 1)) = 0 :=
  A.cayley.spectralPVM_proj_preimage_singleton_eq_zero (not_hasEigenvalue_cayley_one h)

/-- *Zero mass at the Cayley singular point.* If $`-i` is a resolvent point of {lean}`A` and its
Cayley transform is normal, as for self-adjoint {lean}`A`
({name (scope := "TauCeti.Analysis.InnerProductSpace.LinearPMap.Cayley.Basic")}`IsSelfAdjoint.isStarNormal_cayley`),
every diagonal measure of the spectral measure of the Cayley transform assigns mass zero to
$`\{1\}`.
-/
@[simp]
theorem diagMeasure_cayley_preimage_singleton_one_eq_zero (h : -I ∈ A.continuousResolventSet)
    (ξ : H) :
    A.cayley.diagMeasure ξ (Subtype.val ⁻¹' {1}) = 0 :=
  A.cayley.diagMeasure_preimage_singleton_eq_zero (not_hasEigenvalue_cayley_one h) ξ

end LinearPMap
