/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.SkewAdjoint.Star
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Basic
public import TauCeti.Geometry.Manifold.Instances.Unitary
public import TauCeti.Geometry.Lie.Tangent.Commutator
import TauCeti.Algebra.Star.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lie algebra of the unitary group of a star algebra

Let $`R` be a finite-dimensional real normed star algebra. Its unitary elements form a Lie group
$`\operatorname{unitary}(R)` ({module}`TauCeti.Geometry.Manifold.Instances.Unitary`). This file
identifies its Lie algebra with the skew-adjoint elements {forward_lean}`star X = -X` of $`R`, with
the commutator bracket ({name}`TauCeti.skewAdjoint.lieSubalgebra` over $`\mathbb{R}`): the
differential at the identity of the inclusion $`\operatorname{unitary}(R) \to R` is an isomorphism
of Lie algebras onto them ({forward}`Unitary.lieAlgebraEquiv`).

* It takes values in the skew-adjoint elements: differentiating {forward_lean}`star u * u = 1` at
  $`u = 1` gives {forward_lean}`star X + X = 0`
  ({name}`Unitary.tangentSpaceCastModel_mfderiv_val_mem_skewAdjoint`).
* It is injective, because the inclusion is an immersion ({name}`Unitary.isImmersion_val`).
* Both spaces have the same dimension: the model space of $`\operatorname{unitary}(R)` is the Lie
  algebra of the closed unitary subgroup of the units $`R^x`, which the algebra coordinates
  {name}`TauCeti.Lie.unitsLieAlgebraLieEquiv` carry onto the skew-adjoint elements
  ({name}`TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_skewAdjoint`).
* It preserves brackets, because the inclusion is a smooth multiplicative map into the algebra
  $`R`, and the differential at the identity of such a map carries the Lie bracket to the
  commutator ({name}`MonoidHom.mvfderiv_lie`).

Under this isomorphism the adjoint action of $`g \in \operatorname{unitary}(R)` becomes conjugation,
$`\operatorname{Ad}_g X = g X g^\star`
({name (scope := "TauCeti.Geometry.Lie.Subgroup.Unitary.Adjoint")}`Unitary.coe_lieAlgebraEquiv_adjointRepresentation`,
in {module -checked}`TauCeti.Geometry.Lie.Subgroup.Unitary.Adjoint`).

For the orthogonal group $`O(V) = \operatorname{unitary}(V \to_{L[\mathbb{R}]} V)` of a real
inner product space this is the identification of its Lie algebra with $`\operatorname{so}(V)`
({name (scope := "TauCeti.Geometry.Lie.Subgroup.Unitary.Orthogonal")}`TauCeti.orthogonalLieAlgebraEquiv`),
and for the unitary group $`U(n)`, which is {name}`Matrix.unitaryGroup` for $`\iota` and
$`\mathbb{C}`, the identification with $`\mathfrak{u}(n)`
({name (scope := "TauCeti.Geometry.Lie.Subgroup.Unitary.UnitaryGroup")}`TauCeti.unitaryLieAlgebraEquiv`).

## Main declarations

* {forward}`Unitary.lieAlgebraEquiv` of $`R`: the Lie algebra of $`\operatorname{unitary}(R)` is
  isomorphic to the skew-adjoint elements of $`R`, by the differential of the inclusion at the
  identity.
* {forward}`Unitary.skewAdjointPartLieAlgebra` of $`R`: the projection of $`R` onto the Lie algebra
  of $`\operatorname{unitary}(R)` by the skew-adjoint part, a left inverse of
  {forward}`Unitary.lieAlgebraEquiv` of $`R` on the skew-adjoint elements.

## References

* B. C. Hall, _Lie Groups, Lie Algebras, and Representations_, 2nd ed., Springer GTM 222 (2015),
  Sections 3.3 and 3.4 (the Lie algebras of the matrix Lie groups $`O(n)` and $`U(n)`).
-/

public section

noncomputable section

open Manifold

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace Unitary

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  [StarRing R] [ContinuousStar R] [StarModule ℝ R]

variable (R) in
/-- The differential at the identity of the inclusion {lean}`unitary R → R`, with values in the
skew-adjoint elements. -/
private def lieAlgebraMap :
    GroupLieAlgebra (model R) (unitary R) →ₗ[ℝ] TauCeti.skewAdjoint.lieSubalgebra ℝ R :=
  LinearMap.codRestrict (TauCeti.skewAdjoint.lieSubalgebra ℝ R).toSubmodule
    ((tangentSpaceCastModel 𝓘(ℝ, R) (1 : R)).toLinearEquiv.toLinearMap.comp
      (mfderiv (model R) 𝓘(ℝ, R) Subtype.val 1).toLinearMap)
    fun ξ ↦ (LieSubalgebra.mem_toSubmodule _).2 <|
      TauCeti.skewAdjoint.mem_lieSubalgebra.2 (tangentSpaceCastModel_mfderiv_val_mem_skewAdjoint ξ)

private theorem coe_lieAlgebraMap_apply (ξ : GroupLieAlgebra (model R) (unitary R)) :
    (lieAlgebraMap R ξ : R) =
      tangentSpaceCastModel 𝓘(ℝ, R) (1 : R) (mfderiv (model R) 𝓘(ℝ, R) Subtype.val 1 ξ) := by
  rw [lieAlgebraMap, LinearMap.codRestrict_apply]
  simp

private theorem injective_lieAlgebraMap : Function.Injective (lieAlgebraMap R) := by
  intro ξ η h
  have h' := congrArg (fun A : TauCeti.skewAdjoint.lieSubalgebra ℝ R ↦ (A : R)) h
  simp only [coe_lieAlgebraMap_apply] at h'
  exact (isImmersion_val.isImmersionAt 1).mfderiv_injective (by simp)
    ((tangentSpaceCastModel 𝓘(ℝ, R) (1 : R)).injective h')

private theorem finrank_lieAlgebra :
    Module.finrank ℝ (GroupLieAlgebra (model R) (unitary R)) =
      Module.finrank ℝ (TauCeti.skewAdjoint.lieSubalgebra ℝ R) := by
  -- The model space of `unitary R` is carried onto the skew-adjoint elements by the algebra
  -- coordinates `unitsLieAlgebraLieEquiv` of the Lie algebra of the units.
  have hmap : ((TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R))
      (unitarySubgroup Rˣ)).toSubmodule.map
        ((TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).toLinearEquiv : _ →ₗ[ℝ] R)) =
      (TauCeti.skewAdjoint.lieSubalgebra ℝ R).toSubmodule := by
    ext A
    rw [Submodule.mem_map_equiv, TauCeti.skewAdjoint.toSubmodule_lieSubalgebra]
    exact TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_skewAdjoint A
  have h := LinearEquiv.finrank_map_eq (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).toLinearEquiv
    (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R)) (unitarySubgroup Rˣ)).toSubmodule
  rw [hmap] at h
  exact h.symm

private theorem bijective_lieAlgebraMap : Function.Bijective (lieAlgebraMap R) :=
  ⟨injective_lieAlgebraMap,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank finrank_lieAlgebra).1
      injective_lieAlgebraMap⟩

/-- The differential at the identity of the inclusion {lean}`unitary R → R` carries the Lie bracket
of the Lie algebra of {lean}`unitary R` to the commutator. -/
private theorem lieAlgebraMap_lie (ξ η : GroupLieAlgebra (model R) (unitary R)) :
    lieAlgebraMap R ⁅ξ, η⁆ = ⁅lieAlgebraMap R ξ, lieAlgebraMap R η⁆ := by
  have h := (unitary R).subtype.mvfderiv_lie (contMDiff_val.of_le (by simp)) ξ η
  rw [Submonoid.coe_subtype] at h
  refine Subtype.ext ?_
  -- `mvfderiv` post-composes `mfderiv` with `NormedSpace.fromTangentSpace`, which is
  -- `tangentSpaceCastModel 𝓘(ℝ, R)`, so `h` is the claim read in `R`.
  rw [LieSubalgebra.coe_bracket, coe_lieAlgebraMap_apply, coe_lieAlgebraMap_apply,
    coe_lieAlgebraMap_apply]
  exact h

variable (R) in
/-- *The Lie algebra of the unitary group is the skew-adjoint elements.* For a finite-dimensional
real normed star algebra {lean}`R`, the differential at the identity of the inclusion
{lean}`unitary R → R` is an isomorphism of Lie algebras from the Lie algebra of the Lie group
{lean}`unitary R` onto the skew-adjoint elements of {lean}`R`, with the commutator bracket. -/
def lieAlgebraEquiv :
    GroupLieAlgebra (model R) (unitary R) ≃ₗ⁅ℝ⁆ TauCeti.skewAdjoint.lieSubalgebra ℝ R :=
  LieEquiv.ofBijective { lieAlgebraMap R with map_lie' := lieAlgebraMap_lie _ _ }
    bijective_lieAlgebraMap

/-- The skew-adjoint element attached to {lean}`ξ` is the differential of the inclusion
{lean}`unitary R → R` at the identity, applied to {lean}`ξ`. -/
@[simp]
theorem coe_lieAlgebraEquiv_apply (ξ : GroupLieAlgebra (model R) (unitary R)) :
    (lieAlgebraEquiv R ξ : R) =
      tangentSpaceCastModel 𝓘(ℝ, R) (1 : R) (mfderiv (model R) 𝓘(ℝ, R) Subtype.val 1 ξ) := by
  simp [lieAlgebraEquiv, ← LieEquiv.coe_toLinearEquiv, coe_lieAlgebraMap_apply]

variable (R) in
/-- The projection of {lean}`R` onto the Lie algebra of {lean}`unitary R`: the element of the Lie
algebra that {name}`Unitary.lieAlgebraEquiv` carries to the skew-adjoint part
{forward_lean}`(A - star A) / 2` of $`A`. -/
def skewAdjointPartLieAlgebra : R →L[ℝ] GroupLieAlgebra (model R) (unitary R) :=
  LinearMap.toContinuousLinearMap
    ((lieAlgebraEquiv R).symm.toLinearEquiv.toLinearMap ∘ₗ
      LinearMap.codRestrict (TauCeti.skewAdjoint.lieSubalgebra ℝ R).toSubmodule
        ((skewAdjoint.submodule ℝ R).subtype ∘ₗ skewAdjointPart ℝ)
        fun A ↦ (LieSubalgebra.mem_toSubmodule _).2 <|
          TauCeti.skewAdjoint.mem_lieSubalgebra.2 (skewAdjointPart ℝ A).property)

/-- {name}`Unitary.skewAdjointPartLieAlgebra` corresponds to the skew-adjoint part under
{name}`Unitary.lieAlgebraEquiv`. -/
theorem coe_lieAlgebraEquiv_skewAdjointPartLieAlgebra (A : R) :
    (lieAlgebraEquiv R (skewAdjointPartLieAlgebra R A) : R) = skewAdjointPart ℝ A := by
  -- By definition `skewAdjointPartLieAlgebra R A` is the preimage under `lieAlgebraEquiv R` of
  -- the skew-adjoint part of `A`; the application lemmas of the composite do not fire through
  -- `LinearMap.toContinuousLinearMap` and the Lie subalgebra coercions, so state it directly.
  change (lieAlgebraEquiv R ((lieAlgebraEquiv R).symm ⟨(skewAdjointPart ℝ A : R),
    TauCeti.skewAdjoint.mem_lieSubalgebra.2 (skewAdjointPart ℝ A).property⟩) : R) = _
  rw [LieEquiv.apply_symm_apply]

/-- On a skew-adjoint element, {name}`Unitary.skewAdjointPartLieAlgebra` is the inverse of
{name}`Unitary.lieAlgebraEquiv`. -/
theorem coe_lieAlgebraEquiv_skewAdjointPartLieAlgebra_of_mem {A : R} (hA : A ∈ skewAdjoint R) :
    (lieAlgebraEquiv R (skewAdjointPartLieAlgebra R A) : R) = A := by
  rw [coe_lieAlgebraEquiv_skewAdjointPartLieAlgebra, skewAdjoint.coe_skewAdjointPart_apply ℝ hA]

end Unitary
