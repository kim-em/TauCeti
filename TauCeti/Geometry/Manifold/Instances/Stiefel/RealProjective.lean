/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Stiefel.UnitTangent
public import TauCeti.Topology.Algebra.Quaternion.SpecialOrthogonal
import scripts.DocRoles

set_option doc.verso true

/-!
# The unit tangent bundle of the round two-sphere is $`\mathbb{R}P^3`

A unit tangent vector $`w` at a point $`x` of the round sphere $`S^2` of $`\mathbb{R}^3` determines
the rotation with columns $`x`, $`d\iota(w)` and $`x \times_3 d\iota(w)`, where $`\iota` is the
inclusion of the sphere ({name}`TauCeti.sphereUnitTangentHomeomorphSpecialOrthogonalGroup`), and
every rotation is conjugation $`v \mapsto q \cdot v \cdot \operatorname{star}(q)` by a unit
quaternion $`q`, determined up to sign
({name}`TauCeti.RealProjectiveSpace.homeomorphSpecialOrthogonalGroup`). Composing the two gives the
homeomorphism $`\operatorname{UT}(S^2) \simeq_{t} \mathbb{R}P^3`
({forward}`TauCeti.sphereUnitTangentHomeomorphRealProjectiveSpace`).

On representatives: the class of a unit vector $`(a, b, c, d)` of $`\mathbb{R}^4`, the quaternion
$`q = a + b i + c j + d k` up to sign, corresponds to the unit tangent vector at the point
$`q \cdot i \cdot \operatorname{star}(q)` of $`S^2` whose image under $`d\iota` is
$`q \cdot j \cdot \operatorname{star}(q)`, reading pure quaternions as vectors of $`\mathbb{R}^3`.
These are the first two columns of the rotation matrix {name}`Quaternion.rotationMatrix` of $`q`,
and they do not change when $`q` is replaced by $`-q`. The class of $`(1, 0, 0, 0)` corresponds to
the unit tangent vector at $`(1, 0, 0)` pointing along $`(0, 1, 0)`.

## Main definitions

* {forward}`TauCeti.sphereUnitTangentHomeomorphRealProjectiveSpace`: the homeomorphism
  $`\operatorname{UT}(S^2) \simeq_{t} \mathbb{R}P^3`.

## Main results

* {forward}`TauCeti.homeomorphSpecialOrthogonalGroup_sphereUnitTangentHomeomorphRealProjectiveSpace`:
  the rotation attached to the image of a unit tangent vector.
* {forward}`TauCeti.proj_sphereUnitTangentHomeomorphRealProjectiveSpace_symm_mk` and
  {forward}`TauCeti.mfderiv_sphereUnitTangentHomeomorphRealProjectiveSpace_symm_mk`: the unit
  tangent vector attached to the class of a unit vector of $`\mathbb{R}^4`.

## References

* J. Stillwell, _Naive Lie Theory_, Undergraduate Texts in Mathematics, Springer, 2008, §2.3.
-/

public section

open Bundle Matrix Metric WithLp Quaternion
open scoped Manifold

noncomputable section

namespace TauCeti

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- *The unit tangent bundle of the round two-sphere is $`\mathbb{R}P^3`.* A unit tangent vector
$`w` at a point $`x` of the round sphere $`S^2` of $`\mathbb{R}^3` goes to the class of the unit
quaternions $`\pm q` whose conjugation is the rotation with columns $`x`, $`d\iota(w)` and
$`x \times_3 d\iota(w)`, where $`\iota` is the inclusion of the sphere into $`\mathbb{R}^3`. -/
def sphereUnitTangentHomeomorphRealProjectiveSpace :
    {p : TangentBundle (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) | ‖p.snd‖ = 1} ≃ₜ
      RealProjectiveSpace 3 :=
  sphereUnitTangentHomeomorphSpecialOrthogonalGroup.trans
    RealProjectiveSpace.homeomorphSpecialOrthogonalGroup.symm

/-- The point of $`\mathbb{R}P^3` attached to a unit tangent vector $`w` at $`x` corresponds to the
rotation with columns $`x`, $`d\iota(w)` and $`x \times_3 d\iota(w)`. -/
@[simp]
theorem homeomorphSpecialOrthogonalGroup_sphereUnitTangentHomeomorphRealProjectiveSpace
    (p : {p : TangentBundle (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) | ‖p.snd‖ = 1}) :
    RealProjectiveSpace.homeomorphSpecialOrthogonalGroup
        (sphereUnitTangentHomeomorphRealProjectiveSpace p) =
      sphereUnitTangentHomeomorphSpecialOrthogonalGroup p := by
  rw [sphereUnitTangentHomeomorphRealProjectiveSpace, Homeomorph.trans_apply,
    Homeomorph.apply_symm_apply]

/-- The unit tangent vector attached to the class of a unit vector {lean}`x` of $`\mathbb{R}^4` lies
over the point $`q \cdot i \cdot \operatorname{star}(q)` of $`S^2`, the first column of the rotation
by the quaternion $`q` with coordinates {lean}`x`. -/
@[simp]
theorem proj_sphereUnitTangentHomeomorphRealProjectiveSpace_symm_mk
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ((sphereUnitTangentHomeomorphRealProjectiveSpace.symm (RealProjectiveSpace.mk 3 x)).val.proj :
        EuclideanSpace ℝ (Fin 3)) =
      toLp 2 ((rotationMatrix (linearIsometryEquivTuple.symm x)).col 0) := by
  simp [sphereUnitTangentHomeomorphRealProjectiveSpace]

/-- The unit tangent vector attached to the class of a unit vector {lean}`x` of $`\mathbb{R}^4` is
sent by the differential of the inclusion to $`q \cdot j \cdot \operatorname{star}(q)`, the second
column of the rotation by the quaternion $`q` with coordinates {lean}`x`. -/
@[simp]
theorem mfderiv_sphereUnitTangentHomeomorphRealProjectiveSpace_symm_mk
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
        (sphereUnitTangentHomeomorphRealProjectiveSpace.symm (RealProjectiveSpace.mk 3 x)).val.proj
        (sphereUnitTangentHomeomorphRealProjectiveSpace.symm (RealProjectiveSpace.mk 3 x)).val.snd =
      toLp 2 ((rotationMatrix (linearIsometryEquivTuple.symm x)).col 1) := by
  rw [sphereUnitTangentHomeomorphRealProjectiveSpace, Homeomorph.symm_trans_apply,
    Homeomorph.symm_symm, RealProjectiveSpace.homeomorphSpecialOrthogonalGroup_mk,
    mfderiv_sphereUnitTangentHomeomorphSpecialOrthogonalGroup_symm_apply,
    coe_unitaryToSpecialOrthogonalGroup_apply, coe_unitaryHomeomorphEuclideanSphere_symm_apply]

end TauCeti
