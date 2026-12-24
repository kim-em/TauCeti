/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.LieAlgebra
public import TauCeti.Geometry.Lie.Tangent.LieEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lie algebra of a subgroup, read in the tangent Lie algebra

Let $`K` be a subgroup of a Lie group $`G`, with Lie algebra $`\mathfrak{k} =`
{name}`TauCeti.Lie.lieSubalgebraOfSubgroup` $`K` inside the left-invariant derivations, and let
$`e`, an equivalence from {name}`LeftInvariantDerivation` $`I` $`G` to {name}`GroupLieAlgebra` $`I`
$`G`, be evaluation at the identity
({name (scope := "TauCeti.Geometry.Lie.Tangent.LieEquiv")}`TauCeti.Lie.leftInvariantDerivationLieEquivGroupLieAlgebra`).
A tangent vector $`X` lies in $`e \mathfrak{k}` exactly when $`e^{-1} X \in \mathfrak{k}`
({forward}`TauCeti.Lie.mem_map_lieSubalgebraOfSubgroup_iff`). If $`t` is the image
$`e \mathfrak{k}`, it is identified with $`\mathfrak{k}` by the restriction of $`e^{-1}`
({forward}`TauCeti.Lie.equivLieSubalgebraOfSubgroup`), with coercion lemmas
{forward}`TauCeti.Lie.coe_equivLieSubalgebraOfSubgroup` and
{forward}`TauCeti.Lie.coe_equivLieSubalgebraOfSubgroup_symm`.
-/

public section

noncomputable section

open Manifold
open scoped ContDiff

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {K : Subgroup G} {t : Submodule ℝ (GroupLieAlgebra I G)}

/-- A tangent vector is in the image of the Lie algebra of {lean}`K` under evaluation at the
identity exactly when the corresponding left-invariant derivation belongs to the Lie algebra of
{lean}`K`. -/
theorem mem_map_lieSubalgebraOfSubgroup_iff {X : GroupLieAlgebra I G} :
    X ∈ (lieSubalgebraOfSubgroup (I := I) K).toSubmodule.map
        (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap ↔
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).symm X ∈ lieSubalgebraOfSubgroup (I := I) K := by
  -- Use the Lie inverse explicitly. Submodule.mem_map_equiv gives the linear inverse.
  simp only [Submodule.mem_map, LieSubalgebra.mem_toSubmodule, LinearEquiv.coe_toLinearMap,
    LieEquiv.coe_toLinearEquiv, ← LieEquiv.eq_symm_apply, exists_eq_right]

/-- *The image {lean}`t` of $`\mathfrak{k}`, identified with $`\mathfrak{k}`.* When {lean}`t` is the
image of the Lie algebra $`\mathfrak{k}` of {lean}`K` under $`e`, the inverse $`e^{-1}` restricts to
a linear equivalence $`t \simeq \mathfrak{k}`. -/
def equivLieSubalgebraOfSubgroup
    (ht : t = (lieSubalgebraOfSubgroup (I := I) K).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap) :
    t ≃ₗ[ℝ] (lieSubalgebraOfSubgroup (I := I) K).toSubmodule :=
  (((leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint).toLinearEquiv.submoduleMap _).trans
      (LinearEquiv.ofEq _ _ ht.symm)).symm

/-- The inverse of the identification $`t \simeq \mathfrak{k}` is $`e`. -/
@[simp]
theorem coe_equivLieSubalgebraOfSubgroup_symm
    (ht : t = (lieSubalgebraOfSubgroup (I := I) K).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (D : (lieSubalgebraOfSubgroup (I := I) K).toSubmodule) :
    ((equivLieSubalgebraOfSubgroup ht).symm D : GroupLieAlgebra I G) =
      leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint D :=
  -- The submodule map and the cast along ht preserve the underlying value.
  (rfl)

/-- The identification $`t \simeq \mathfrak{k}` is $`e^{-1}`. -/
@[simp]
theorem coe_equivLieSubalgebraOfSubgroup
    (ht : t = (lieSubalgebraOfSubgroup (I := I) K).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap) (H : t) :
    (equivLieSubalgebraOfSubgroup ht H : LeftInvariantDerivation I G) =
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).symm H := by
  conv_rhs => rw [← (equivLieSubalgebraOfSubgroup ht).symm_apply_apply H,
    coe_equivLieSubalgebraOfSubgroup_symm, LieEquiv.symm_apply_apply]

end TauCeti.Lie
