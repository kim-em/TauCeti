/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Unitary
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Adjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lie algebra of the unitary group $`U(n)`

The unitary group $`U(n)` = {forward_lean}`Matrix.unitaryGroup ι ℂ` =
{forward_lean}`unitary (Matrix ι ι ℂ)` is a Lie group, with the native structure of the unitary
group of a star algebra ({module}`TauCeti.Geometry.Manifold.Instances.Unitary`), the matrices
carrying the $`\mathcal{l}^2` operator norm. This file identifies its Lie algebra with the matrix
model $`\mathfrak{u}(n)` of skew-Hermitian matrices ({name}`TauCeti.unitaryLieAlgebra`): the
differential at the identity of the inclusion $`U(n)` → {forward_lean}`Matrix ι ι ℂ` is an
isomorphism of Lie algebras onto $`\mathfrak{u}(n)` ({forward}`TauCeti.unitaryLieAlgebraEquiv`).
This is the case {forward_lean}`R = Matrix ι ι ℂ` of {name}`Unitary.lieAlgebraEquiv`, since
$`\mathfrak{u}(n)` consists of the skew-adjoint elements of {forward_lean}`Matrix ι ι ℂ`.

Under this isomorphism the Lie-group data of $`U(n)` become the matrix-model data of
{module}`TauCeti.Algebra.Lie.Unitary`:

* the adjoint action of the Lie group $`U(n)` is conjugation,
  $`\operatorname{Ad}_U X = U X U^{\mathsf{H}}`, the representation
  {name}`TauCeti.unitaryAdjointRepresentation`
  ({forward}`TauCeti.unitaryLieAlgebraEquiv_adjointRepresentation`);
* its coadjoint action is the dual of conjugation, the representation
  {name}`TauCeti.unitaryCoadjointRepresentation`
  ({forward}`TauCeti.coadjointRepresentation_comp_unitaryLieAlgebraEquiv`);
* its Lie algebra has real dimension $`n^2`
  ({forward}`TauCeti.finrank_groupLieAlgebra_unitaryGroup`).

So the coadjoint orbits $`U(n) / U(n)_{\nu}` of the Lie group, the homogeneous manifolds of
{module -checked}`TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Orbit`, can be computed in
the matrix model, as in {module -checked}`TauCeti.Geometry.Symplectic.Coadjoint.Unitary.Orbit`.

As for the special orthogonal group
({module -checked}`TauCeti.Geometry.Lie.Subgroup.Unitary.SpecialOrthogonal`), the statements are
made with {syntax command}`open scoped Matrix.Norms.L2Operator` and the local instance
{name}`Matrix.l2OpNormedAlgebraReal`.

## Main declarations

* {forward}`TauCeti.unitaryLieAlgebraEquiv` applied to ι: the Lie algebra of $`U(n)` is isomorphic
  to $`\mathfrak{u}(n)` as a Lie algebra, by the differential of the inclusion at the identity.
* {forward}`TauCeti.unitaryLieAlgebraEquiv_adjointRepresentation`,
  {forward}`TauCeti.coadjointRepresentation_comp_unitaryLieAlgebraEquiv`: the adjoint action of
  $`U(n)` is conjugation, and its coadjoint action is the dual of conjugation.
* {forward}`TauCeti.finrank_groupLieAlgebra_unitaryGroup`: the Lie algebra of $`U(n)` has dimension
  $`n^2`.

## References

* B. C. Hall, _Lie Groups, Lie Algebras, and Representations_, 2nd ed., Springer GTM 222 (2015),
  Sections 3.3 and 3.4 (the Lie algebra of the matrix Lie group $`U(n)`).
-/

public section

noncomputable section

open Manifold Module
open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- *The Lie algebra of the unitary group is $`\mathfrak{u}(n)`.* The differential at the identity
of the inclusion of $`U(n)` = {lean}`Matrix.unitaryGroup ι ℂ` into the matrices is an isomorphism of
Lie algebras from its Lie algebra onto the skew-Hermitian matrices $`\mathfrak{u}(n)` =
{lean}`TauCeti.unitaryLieAlgebra ι`, with the commutator bracket. -/
def unitaryLieAlgebraEquiv :
    GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ)) ≃ₗ⁅ℝ⁆
      unitaryLieAlgebra ι :=
  (Unitary.lieAlgebraEquiv (Matrix ι ι ℂ)).trans
    (LieEquiv.ofEq _ _ (congrArg _ (unitaryLieAlgebra_eq_skewAdjoint_lieSubalgebra ι).symm))

variable {ι}

/-- The element of $`\mathfrak{u}(n)` attached to {lean}`ξ` is the differential of the inclusion
$`U(n)` → {forward_lean}`Matrix ι ι ℂ` at the identity, applied to {lean}`ξ`. -/
@[simp]
theorem coe_unitaryLieAlgebraEquiv_apply
    (ξ : GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ))) :
    (unitaryLieAlgebraEquiv ι ξ : Matrix ι ι ℂ) =
      tangentSpaceCastModel 𝓘(ℝ, Matrix ι ι ℂ) (1 : Matrix ι ι ℂ)
        (mfderiv (Unitary.model (Matrix ι ι ℂ)) 𝓘(ℝ, Matrix ι ι ℂ) Subtype.val 1 ξ) := by
  rw [unitaryLieAlgebraEquiv, LieEquiv.trans_apply, LieEquiv.ofEq_apply,
    Unitary.coe_lieAlgebraEquiv_apply]

/-- The matrix attached to {lean}`ξ` by {name}`TauCeti.unitaryLieAlgebraEquiv` is the one attached
to it by {name}`Unitary.lieAlgebraEquiv`. -/
private theorem coe_unitaryLieAlgebraEquiv_eq_coe_lieAlgebraEquiv
    (ξ : GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ))) :
    (unitaryLieAlgebraEquiv ι ξ : Matrix ι ι ℂ) = Unitary.lieAlgebraEquiv (Matrix ι ι ℂ) ξ := by
  rw [coe_unitaryLieAlgebraEquiv_apply, Unitary.coe_lieAlgebraEquiv_apply]

/-- *The Lie algebra of $`U(n)` has real dimension $`n^2`.* -/
theorem finrank_groupLieAlgebra_unitaryGroup :
    finrank ℝ (GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ))) =
      Fintype.card ι * Fintype.card ι :=
  (unitaryLieAlgebraEquiv ι).toLinearEquiv.finrank_eq.trans (finrank_unitaryLieAlgebra ι)

/-! ### The adjoint and coadjoint actions of $`U(n)` -/

/-- *The adjoint action of the unitary group is conjugation.* Under the isomorphism
{name}`TauCeti.unitaryLieAlgebraEquiv` of the Lie algebra of $`U(n)` with $`\mathfrak{u}(n)`, the
adjoint action $`\operatorname{Ad}_U` of the Lie group $`U(n)` becomes
$`X \mapsto U X U^{\mathsf{H}}`, the representation {name}`TauCeti.unitaryAdjointRepresentation`. -/
theorem unitaryLieAlgebraEquiv_adjointRepresentation (U : unitary (Matrix ι ι ℂ))
    (ξ : GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ))) :
    unitaryLieAlgebraEquiv ι
        (Lie.adjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ)) U ξ) =
      unitaryAdjointRepresentation ι U (unitaryLieAlgebraEquiv ι ξ) := by
  refine Subtype.ext ?_
  rw [coe_unitaryAdjointRepresentation_apply, coe_unitaryLieAlgebraEquiv_eq_coe_lieAlgebraEquiv,
    coe_unitaryLieAlgebraEquiv_eq_coe_lieAlgebraEquiv]
  exact Unitary.coe_lieAlgebraEquiv_adjointRepresentation U ξ

/-- *The coadjoint action of the unitary group is the dual of conjugation.* Reading a functional
{lean}`ν` on $`\mathfrak{u}(n)` on the Lie algebra of $`U(n)` through
{name}`TauCeti.unitaryLieAlgebraEquiv`, the coadjoint action of the Lie group $`U(n)` becomes the
coadjoint representation {name}`TauCeti.unitaryCoadjointRepresentation` of $`U(n)` on
$`\mathfrak{u}(n)^*`. -/
theorem coadjointRepresentation_comp_unitaryLieAlgebraEquiv (U : unitary (Matrix ι ι ℂ))
    (ν : Dual ℝ (unitaryLieAlgebra ι)) :
    Lie.coadjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ)) U
        (ν ∘ₗ (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap) =
      unitaryCoadjointRepresentation ι U ν ∘ₗ
        (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap := by
  ext ξ
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv,
    Lie.coadjointRepresentation_apply, unitaryCoadjointRepresentation_apply_apply]
  rw [← Lie.adjointRepresentation_apply, unitaryLieAlgebraEquiv_adjointRepresentation]

end TauCeti
