/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Lie.Subgroup.Unitary.TangentSpace
public import TauCeti.Geometry.Lie.Tangent.Bracket
public import TauCeti.Geometry.Lie.Tangent.Commutator
import scripts.DocRoles

set_option doc.verso true

/-!
# The tangent Lie algebra of a closed subgroup of $`U(n)`

For a closed subgroup $`G` of the unitary matrix group $`U(n)` ({name}`Matrix.unitaryGroup`
$`n` $`\mathbb{k}`, over $`\mathbb{R}` or $`\mathbb{C}`),
{name}`ClosedSubgroup.instLieGroup` equips $`G` with a canonical smooth real Lie-group structure
pulled back from its embedding into
$`\operatorname{GL}(n, \mathbb{k})`. The matrix inclusion
$`\iota : G \to \operatorname{Matrix}(n, n, \mathbb{k})` factors through
{name}`ClosedSubgroup.pullbackDiffeomorphToGL` via
{name}`ClosedSubgroup.subtypeVal_subtypeVal_eq_comp_pullbackDiffeomorphToGL` and is a smooth
embedding ({name}`ClosedSubgroup.isSmoothEmbedding_subtypeVal_subtypeVal`), whose differential at
$`1` has range {name}`ClosedSubgroup.matrixTangentSpace` of $`G` at $`1`, which equals
{name}`ClosedSubgroup.matrixLieAlgebra` of $`G`
({name}`ClosedSubgroup.range_mvfderiv_subtypeVal_subtypeVal` and
{name}`ClosedSubgroup.matrixTangentSpace_one`). This file identifies the resulting manifold-level
Lie algebra and adjoint action with their concrete matrix formulas:

* *Lie algebra*: by {name}`MonoidHom.mvfderiv_lie`, the differential $`d\iota_1` at the identity is
  a Lie algebra isomorphism from {name}`GroupLieAlgebra` $`IG` $`G` onto
  {name}`ClosedSubgroup.matrixLieAlgebra` of $`G`
  ({forward}`ClosedSubgroup.groupLieAlgebraEquivMatrixLieAlgebra`), built via
  {name}`LieEquiv.ofInjective` and {name}`LieEquiv.ofEq`. The finite-dimensional model space
  supports the continuous bilinear bracket {name}`GroupLieAlgebra.bracketCLM`.
* *Adjoint action*: by {name}`MonoidHom.mvfderiv_adjointContinuousLinearMap`, under this isomorphism
  {name (full := TauCeti.Lie.adjointContinuousLinearMap)}`Lie.adjointContinuousLinearMap` $`g` is
  matrix conjugation $`X \mapsto g X g^\star`
  ({forward}`ClosedSubgroup.groupLieAlgebraEquivMatrixLieAlgebra_adjointContinuousLinearMap`).

The matrix formulas for the left Maurer–Cartan form and its pullbacks live in
{module -checked}`TauCeti.Geometry.Lie.MaurerCartan.Unitary.ClosedSubgroup`. All manifold statements
are stated with {name}`Matrix.linftyOpTopologicalSpace` (the operator-norm topology on matrices,
matching {name}`ClosedSubgroup.instLieGroup`).

## Main definitions

* {forward}`ClosedSubgroup.groupLieAlgebraEquivMatrixLieAlgebra`: the Lie algebra isomorphism from
  {name}`GroupLieAlgebra` $`IG` $`G` onto {name}`ClosedSubgroup.matrixLieAlgebra` of $`G` (over
  $`\mathbb{R}`) given by the differential of the matrix inclusion at $`1`.

## Main results

* {forward}`ClosedSubgroup.groupLieAlgebraEquivMatrixLieAlgebra_adjointContinuousLinearMap`: the
  adjoint action of $`G` on {name}`GroupLieAlgebra` $`IG` $`G` corresponds to
  {name}`ClosedSubgroup.matrixAdjointRepresentation` of $`G`.

## References

* B. C. Hall, _Lie Groups, Lie Algebras, and Representations_, 2nd ed., Springer GTM 222 (2015),
  Sections 3.3–3.4 and 3.7.
-/

public section

noncomputable section

open Manifold TauCeti TauCeti.Lie
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Topology

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace ClosedSubgroup

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-! ### Identification of {name}`GroupLieAlgebra` with {name}`matrixLieAlgebra` -/

variable (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))

/-- The real model space of the canonical Lie-group structure on a closed unitary subgroup. -/
abbrev modelSpace : Type _ :=
  ↥(lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) G.toGL).toSubmodule

/-- The differential at $`1` of the inclusion of a closed unitary subgroup into matrices. -/
def matrixInclusionDeriv : G.modelSpace →L[ℝ] Matrix n n 𝕜 :=
  mvfderiv 𝓘(ℝ, G.modelSpace) (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) 1

/-- Evaluating {name}`matrixInclusionDeriv` gives the manifold derivative of the inclusion at $`1`.
-/
theorem matrixInclusionDeriv_apply (ξ : G.modelSpace) :
    G.matrixInclusionDeriv ξ =
      mvfderiv 𝓘(ℝ, G.modelSpace)
        (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) 1 ξ :=
  (rfl)

/-- The differential of the matrix inclusion at $`1` as a Lie algebra homomorphism into
{lean}`Matrix n n 𝕜`. -/
private def groupLieAlgebraToMatrix :
    GroupLieAlgebra 𝓘(ℝ, G.modelSpace) G →ₗ⁅ℝ⁆ Matrix n n 𝕜 :=
  { G.matrixInclusionDeriv.toLinearMap with
    map_lie' := fun {ξ η} ↦
      ((SubmonoidClass.subtype (Matrix.unitaryGroup n 𝕜)).comp
        (SubmonoidClass.subtype G)).mvfderiv_lie
        ((contMDiff_subtypeVal_subtypeVal G).of_le (by simp)) ξ η }

-- The Lie homomorphism keeps the underlying function of the inclusion derivative.
private theorem coe_groupLieAlgebraToMatrix :
    ⇑(groupLieAlgebraToMatrix G) = ⇑G.matrixInclusionDeriv :=
  rfl

/-- *The Lie algebra isomorphism from {name}`GroupLieAlgebra` $`IG` $`G` onto
{name}`ClosedSubgroup.matrixLieAlgebra` of $`G` (over $`\mathbb{R}`).* The differential at $`1` of
the matrix inclusion {lean}`G → Matrix n n 𝕜` identifies the tangent Lie algebra of {lean}`G` with
{lean}`G.matrixLieAlgebra` and its commutator bracket. -/
def groupLieAlgebraEquivMatrixLieAlgebra :
    GroupLieAlgebra 𝓘(ℝ, G.modelSpace) G ≃ₗ⁅ℝ⁆ G.matrixLieAlgebra :=
  (LieEquiv.ofInjective (groupLieAlgebraToMatrix G) fun ξ η h ↦ by
    simp only [coe_groupLieAlgebraToMatrix, matrixInclusionDeriv] at h
    exact injective_mfderiv_subtypeVal_subtypeVal G 1 h).trans <|
    LieEquiv.ofEq _ _ <| by
      have h1 : G.matrixTangentSpace 1 = G.matrixLieAlgebra.toSubmodule := matrixTangentSpace_one
      rw [LieHom.coe_range, coe_groupLieAlgebraToMatrix, matrixInclusionDeriv]
      have hrange := congrArg (fun S : Submodule ℝ (Matrix n n 𝕜) ↦ (S : Set (Matrix n n 𝕜)))
        (G.range_mvfderiv_subtypeVal_subtypeVal 1)
      -- `using!` identifies the Lie homomorphism domain `GroupLieAlgebra` with the
      -- model space used by the derivative in `hrange`.
      simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe, h1,
        LieSubalgebra.coe_toSubmodule] using! hrange

/-- Under {name}`groupLieAlgebraEquivMatrixLieAlgebra`, the matrix of {lean}`ξ` is the differential
at $`1` of the matrix inclusion applied to {lean}`ξ`. -/
@[simp]
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_apply (ξ : G.modelSpace) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra ξ : Matrix n n 𝕜) = G.matrixInclusionDeriv ξ :=
  (rfl)

/-- The canonical model space of a closed subgroup of the unitary group is finite-dimensional
over $`\mathbb{R}`. In particular, its tangent Lie bracket is {name}`GroupLieAlgebra.bracketCLM`. -/
instance finiteDimensional_modelSpace : FiniteDimensional ℝ G.modelSpace :=
  (embeddedLieSubgroupData G).finiteDimensional

/-- The Lie algebra identification sends the continuous tangent bracket to the matrix
commutator. -/
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_bracketCLM (ξ η : G.modelSpace) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        (GroupLieAlgebra.bracketCLM (E := G.modelSpace) 𝓘(ℝ, G.modelSpace) G ξ η) :
        Matrix n n 𝕜) =
      continuousCommutator ℝ (R := Matrix n n 𝕜)
        (G.groupLieAlgebraEquivMatrixLieAlgebra ξ) (G.groupLieAlgebraEquivMatrixLieAlgebra η) := by
  let ξ' : GroupLieAlgebra 𝓘(ℝ, G.modelSpace) G := ξ
  let η' : GroupLieAlgebra 𝓘(ℝ, G.modelSpace) G := η
  refine (congrArg (fun z : GroupLieAlgebra 𝓘(ℝ, G.modelSpace) G ↦
    (G.groupLieAlgebraEquivMatrixLieAlgebra z : Matrix n n 𝕜))
    (GroupLieAlgebra.bracketCLM_apply 𝓘(ℝ, G.modelSpace) G ξ' η')).trans ?_
  rw [LieEquiv.map_lie, LieSubalgebra.coe_bracket, continuousCommutator_apply, Ring.lie_def]

/-! ### Adjoint representation in matrix coordinates -/

/-- *The adjoint action on {name}`GroupLieAlgebra` $`IG` $`G` is matrix conjugation*: under
{name}`groupLieAlgebraEquivMatrixLieAlgebra`, $`\operatorname{Ad}(g)(\xi)` becomes $`g X g^\star`.
-/
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_adjointContinuousLinearMap (g : G)
    (ξ : GroupLieAlgebra 𝓘(ℝ, G.modelSpace) G) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        (Lie.adjointContinuousLinearMap
          (I := 𝓘(ℝ, G.modelSpace))
          g ξ) : Matrix n n 𝕜) =
      (g : Matrix n n 𝕜) * (G.groupLieAlgebraEquivMatrixLieAlgebra ξ : Matrix n n 𝕜) *
        star (g : Matrix n n 𝕜) := by
  -- The rewrite must identify GroupLieAlgebra with its model space and unfold the
  -- operator-norm topology on matrices to match the topology on G.matrixLieAlgebra.
  erw [G.coe_groupLieAlgebraEquivMatrixLieAlgebra_apply,
    G.coe_groupLieAlgebraEquivMatrixLieAlgebra_apply]
  have h :=
    ((SubmonoidClass.subtype (Matrix.unitaryGroup n 𝕜)).comp
      (SubmonoidClass.subtype G)).mvfderiv_adjointContinuousLinearMap
      (I := 𝓘(ℝ, G.modelSpace)) g ξ
  simpa only [MonoidHom.coe_comp, SubmonoidClass.coe_subtype, Function.comp_def,
    InvMemClass.coe_inv, Matrix.UnitaryGroup.inv_val, matrixInclusionDeriv] using! h

/-- {name}`groupLieAlgebraEquivMatrixLieAlgebra` intertwines {name}`Lie.adjointContinuousLinearMap`
$`g` with {lean}`G.matrixAdjointRepresentation g`. -/
theorem groupLieAlgebraEquivMatrixLieAlgebra_adjointContinuousLinearMap (g : G)
    (ξ : GroupLieAlgebra 𝓘(ℝ, G.modelSpace) G) :
    G.groupLieAlgebraEquivMatrixLieAlgebra
        (Lie.adjointContinuousLinearMap
          (I := 𝓘(ℝ, G.modelSpace))
          g ξ) =
      G.matrixAdjointRepresentation g (G.groupLieAlgebraEquivMatrixLieAlgebra ξ) :=
  Subtype.ext <| (G.coe_groupLieAlgebraEquivMatrixLieAlgebra_adjointContinuousLinearMap g ξ).trans
    (G.coe_matrixAdjointRepresentation_apply g _).symm

end ClosedSubgroup
