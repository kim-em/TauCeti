/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.LieAlgebra
public import TauCeti.Analysis.InnerProductSpace.Adjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lie algebra of the orthogonal group

Let $`V` be a finite-dimensional real inner product space. Its orthogonal group $`O(V)`, the
{name}`unitary` group of the continuous $`\mathbb{R}`-linear maps from $`V` to $`V`, is a Lie group
({module}`TauCeti.Geometry.Manifold.Instances.Unitary`), and its Lie algebra is isomorphic to
$`\operatorname{so}(V)`, the Lie subalgebra {name}`skewAdjointLieSubalgebra` of the bilinear form
{name}`innerₗ` on $`V`: the endomorphisms $`A` with
$`\langle A(x), y\rangle = -\langle x, A(y)\rangle`, with the commutator bracket: the differential
at the identity of the inclusion $`O(V)` into the continuous $`\mathbb{R}`-linear maps from $`V` to
$`V` is a Lie algebra isomorphism onto $`\operatorname{so}(V)`. This is the case where $`R` is the
algebra of continuous $`\mathbb{R}`-linear maps from $`V` to $`V` of the identification of the Lie
algebra of a unitary group with the skew-adjoint elements of $`R` ({name}`Unitary.lieAlgebraEquiv`),
followed by the coercion of the skew-adjoint elements of that algebra to
$`\operatorname{End}_{\mathbb{R}}(V)` ({name}`Module.End`, the $`\mathbb{R}`-linear endomorphisms
of $`V`), a Lie algebra isomorphism onto $`\operatorname{so}(V)`
({name}`ContinuousLinearMap.skewAdjointLieSubalgebraInnerₗEquiv`).

## Main declarations

* {forward}`TauCeti.orthogonalLieAlgebraEquiv`: the Lie algebra of $`O(V)` is isomorphic to
  $`\operatorname{so}(V)` as a Lie algebra.
-/

public section

noncomputable section

open Manifold

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

section Orthogonal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable (V) in
/-- *The Lie algebra of the orthogonal group is $`\operatorname{so}(V)`.* For a finite-dimensional
real inner product space {lean}`V`, the differential at the identity of the inclusion of the
orthogonal group $`O(V)`, that is {lean}`unitary (V →L[ℝ] V)`, into {lean}`V →L[ℝ] V` is an
isomorphism of Lie algebras from its Lie algebra onto the skew-adjoint endomorphisms
$`\operatorname{so}(V)`, the Lie subalgebra {name}`skewAdjointLieSubalgebra` of the bilinear form
{name}`innerₗ` on $`V`, with the commutator bracket. -/
def orthogonalLieAlgebraEquiv :
    GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)) ≃ₗ⁅ℝ⁆
      skewAdjointLieSubalgebra (innerₗ V) :=
  (Unitary.lieAlgebraEquiv (V →L[ℝ] V)).trans
    (ContinuousLinearMap.skewAdjointLieSubalgebraInnerₗEquiv V)

/-- The element of $`\operatorname{so}(V)` attached to {lean}`ξ` is the differential of the
inclusion $`O(V)` into the continuous $`\mathbb{R}`-linear maps from $`V` to $`V` at the identity,
applied to {lean}`ξ`. -/
@[simp]
theorem coe_orthogonalLieAlgebraEquiv_apply
    (ξ : GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V))) :
    (orthogonalLieAlgebraEquiv V ξ : Module.End ℝ V) =
      tangentSpaceCastModel 𝓘(ℝ, V →L[ℝ] V) (1 : V →L[ℝ] V)
        (mfderiv (Unitary.model (V →L[ℝ] V)) 𝓘(ℝ, V →L[ℝ] V) Subtype.val 1 ξ) := by
  simp [orthogonalLieAlgebraEquiv]

end Orthogonal

end TauCeti
