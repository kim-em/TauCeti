/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Stiefel
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Frame
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The unit tangent bundle of the round two-sphere is $`\operatorname{SO}(3)`

The Stiefel manifold {lean}`TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2` of orthonormal pairs
$`(x, v)` of $`\mathbb{R}^3` is the unit tangent bundle $`\operatorname{UT}(S^2)` of the round unit
sphere: $`x` is a point of $`S^2`, and $`v` is a unit vector in its tangent plane $`x^\perp` for the
round metric, the restriction of the Euclidean inner product
({name}`TauCeti.mem_stiefel_two_iff_mem_range_mvfderiv`).

Sending $`(x, v)` to the oriented orthonormal frame $`(x, v, x \times_3 v)`, read as the rotation
with these columns ({name}`TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame`), is a homeomorphism
{forward}`TauCeti.stiefelTwoHomeomorphSpecialOrthogonalGroup`, of type
$`\operatorname{UT}(S^2) \simeq_{t} \operatorname{SO}(3)`. Its inverse reads off the first two
columns of a rotation, so the base point projection $`(x, v) \mapsto x` becomes
$`A \mapsto A e_0`, and the standard frame $`(e_0, e_1)` corresponds to the identity. Rotating
frames by $`g \in \operatorname{SO}(3)` becomes left multiplication by $`g`
({forward}`TauCeti.stiefelTwoHomeomorphSpecialOrthogonalGroup_symm_mul_apply`), so the homeomorphism
is equivariant and $`\operatorname{SO}(3)` acts simply transitively on unit tangent vectors of the
round sphere.

## Main declarations

* {forward}`TauCeti.stiefelTwoHomeomorphSpecialOrthogonalGroup`: the homeomorphism
  $`\operatorname{UT}(S^2) \simeq_{t} \operatorname{SO}(3)`.
* {forward}`TauCeti.stiefelTwoHomeomorphSpecialOrthogonalGroup_symm_one`: the identity is the
  standard frame.
* {forward}`TauCeti.stiefelTwoHomeomorphSpecialOrthogonalGroup_symm_mul_apply`: equivariance.

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, Chapter 5 (Stiefel manifolds).
-/

public section

open Matrix WithLp TauCeti.Matrix.SpecialOrthogonalGroup

namespace TauCeti

noncomputable section

/-- *The unit tangent bundle of the round two-sphere is $`\operatorname{SO}(3)`.* An orthonormal
pair $`(x, v)` of $`\mathbb{R}^3`, a unit tangent vector $`v` of the round sphere at $`x`, goes to
the rotation whose columns are the oriented orthonormal frame $`(x, v, x \times_3 v)`. The inverse
sends a rotation to its first two columns. -/
def stiefelTwoHomeomorphSpecialOrthogonalGroup :
    stiefel (EuclideanSpace ℝ (Fin 3)) 2 ≃ₜ specialOrthogonalGroup (Fin 3) ℝ where
  toFun v := ⟨ofFrame (ofLp (v.val 0)) (ofLp (v.val 1)),
    ofFrame_mem_iff.2 (mem_stiefel_two_euclideanSpace_iff.1 v.property)⟩
  invFun A := ⟨![toLp 2 ((A : Matrix (Fin 3) (Fin 3) ℝ).col 0),
      toLp 2 ((A : Matrix (Fin 3) (Fin 3) ℝ).col 1)],
    by
      have h := col_dotProduct_col_of_mem_orthogonalGroup A.property.1
      exact mem_stiefel_two_euclideanSpace_iff.2
        ⟨by simpa using h 0 0, by simpa using h 1 1, by simpa using h 0 1⟩⟩
  left_inv v := by
    ext1
    funext i
    fin_cases i <;> simp
  right_inv A := Subtype.ext (ofFrame_col_zero_col_one A.property)
  continuous_toFun := by
    have hv (i : Fin 2) : Continuous fun v : stiefel (EuclideanSpace ℝ (Fin 3)) 2 ↦ ofLp (v.val i)
        :=
      (PiLp.continuous_ofLp 2 _).comp ((continuous_apply i).comp continuous_subtypeVal)
    exact (continuous_ofFrame.comp ((hv 0).prodMk (hv 1))).subtype_mk _
  continuous_invFun := by
    have hA (j : Fin 3) : Continuous fun A : specialOrthogonalGroup (Fin 3) ℝ ↦
        toLp 2 ((A : Matrix (Fin 3) (Fin 3) ℝ).col j) :=
      (PiLp.continuous_toLp 2 _).comp ((continuous_apply j).comp
        (continuous_id.matrix_transpose.comp continuous_subtypeVal))
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    fin_cases i
    · exact hA 0
    · exact hA 1

/-- A unit tangent vector {lean}`v` at $`x` goes to the rotation with columns $`x`, {lean}`v` and
$`x \times_3 v`. -/
@[simp]
theorem coe_stiefelTwoHomeomorphSpecialOrthogonalGroup_apply
    (v : stiefel (EuclideanSpace ℝ (Fin 3)) 2) :
    (stiefelTwoHomeomorphSpecialOrthogonalGroup v : Matrix (Fin 3) (Fin 3) ℝ) =
      ofFrame (ofLp (v.val 0)) (ofLp (v.val 1)) :=
  (rfl)

/-- A rotation goes to the unit tangent vector given by its second column, at the point given by
its first column. -/
@[simp]
theorem coe_stiefelTwoHomeomorphSpecialOrthogonalGroup_symm_apply
    (A : specialOrthogonalGroup (Fin 3) ℝ) :
    (stiefelTwoHomeomorphSpecialOrthogonalGroup.symm A : Fin 2 → EuclideanSpace ℝ (Fin 3)) =
      ![toLp 2 ((A : Matrix (Fin 3) (Fin 3) ℝ).col 0),
        toLp 2 ((A : Matrix (Fin 3) (Fin 3) ℝ).col 1)] :=
  (rfl)

/-- The identity rotation corresponds to the standard frame $`(e_0, e_1)`, the unit tangent vector
$`e_1` at the point $`e_0` of the sphere. -/
theorem stiefelTwoHomeomorphSpecialOrthogonalGroup_symm_one :
    (stiefelTwoHomeomorphSpecialOrthogonalGroup.symm 1 : Fin 2 → EuclideanSpace ℝ (Fin 3)) =
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] := by
  simp only [coe_stiefelTwoHomeomorphSpecialOrthogonalGroup_symm_apply, OneMemClass.coe_one,
    ← mulVec_single_one, one_mulVec, PiLp.toLp_single]

/-- *The homeomorphism is equivariant*: the frame of $`g \cdot A` is the frame of {lean}`A` rotated
by {lean}`g`. -/
theorem stiefelTwoHomeomorphSpecialOrthogonalGroup_symm_mul_apply
    (g A : specialOrthogonalGroup (Fin 3) ℝ) (i : Fin 2) :
    (stiefelTwoHomeomorphSpecialOrthogonalGroup.symm (g * A) : Fin 2 → EuclideanSpace ℝ (Fin 3))
        i =
      toLp 2 ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        ofLp ((stiefelTwoHomeomorphSpecialOrthogonalGroup.symm A :
          Fin 2 → EuclideanSpace ℝ (Fin 3)) i)) := by
  fin_cases i <;> simp [col_mul_eq_mulVec_col]

end

end TauCeti
