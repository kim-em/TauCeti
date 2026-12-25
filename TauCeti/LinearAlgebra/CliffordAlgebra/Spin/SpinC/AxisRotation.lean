/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.AxisRotation
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.CircleLift
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinC.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\operatorname{Spin}^c` lift of the rotations of $`\mathbb{R}^3` about an axis

An oriented plane field $`\xi` on an oriented Riemannian three-manifold, given as the orthogonal
complement of a unit vector field $`R`, reduces the structure group of the oriented frame bundle
from $`\operatorname{SO}(3)` to $`\operatorname{SO}(2)`: the oriented orthonormal frames
$`(R, f_1, f_2)` adapted to $`R`. Its canonical $`\operatorname{Spin}^c` structure is associated to
this reduction through a homomorphism $`\operatorname{SO}(2) \to \operatorname{Spin}^c(3)` lifting
the inclusion $`\operatorname{SO}(2) \subseteq \operatorname{SO}(3)`. This file constructs that
homomorphism.

Write $`e_0, e_1, e_2` for the standard basis of $`\mathbb{R}^3`. Here $`\operatorname{SO}(2)` is
the group {name}`TauCeti.axisRotationGroup` of rotations of $`\mathbb{R}^3` fixing $`e_0`, and a
rotation $`g` turns the plane $`\langle e_1, e_2\rangle` by its angle
{forward_lean}`TauCeti.axisRotationAngle g`, a unit complex number; both are in
{module}`TauCeti.Analysis.InnerProductSpace.Euclidean.AxisRotation`.

The *lift* $`\operatorname{axisSpinCLift} : \operatorname{SO}(2) \to \operatorname{Spin}^c(3)` is
the lift {name}`CliffordAlgebra.spinCCircle` of the rotations of the plane
$`\langle e_1, e_2\rangle`, applied to the angle. In the coordinate group
$`\operatorname{Spin}^c(3)` of the positive-definite form,
{name (full := CliffordAlgebra.spinCCircle)}`spinCCircle` is taken on the pair $`(e_2, e_1)`, for
which the plane turns from $`e_1` towards $`e_2`. So on $`\theta \mapsto \exp(i\theta)` the lift is
$`[\exp(\theta e_2e_1 / 2), \exp(i\theta / 2)]`, with
$`\exp(\theta e_2e_1 / 2) = \cos(\theta / 2) + \sin(\theta / 2) e_2e_1`
({name}`CliffordAlgebra.spinCCircle_exp`); this is the formula
$`[\exp(\theta e_1e_2 / 2), \exp(i\theta / 2)]` of the convention $`v^2 = -\|v\|^2`. It closes up at
$`\theta = 2\pi` only because both entries change sign. Its rotation is $`g`
({forward}`TauCeti.toSpecialOrthogonal_axisSpinCLift_apply`), so it lifts the inclusion along the
rotation homomorphism $`\operatorname{Spin}^c(3) \to \operatorname{SO}(3)`
({forward}`TauCeti.toSpecialOrthogonal_comp_axisSpinCLift`), and its determinant character is the
angle ({forward}`TauCeti.det_axisSpinCLift`). So the determinant line of the associated
$`\operatorname{Spin}^c` structure is the plane field, as a complex line; that identification of
line bundles is
{name (scope := "TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Determinant")}`TauCeti.OrthonormalFrameBundle.planeFieldDeterminantLineEquivPlane`,
in {module -checked}`TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Determinant`. Continuity
is in {module -checked}`TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SpinC.AxisRotation`.

## Main definitions

* {forward}`TauCeti.axisSpinCLift`: the lift $`\operatorname{SO}(2) \to \operatorname{Spin}^c(3)`.

## Main results

* {forward}`TauCeti.toSpecialOrthogonal_axisSpinCLift_apply`,
  {forward}`TauCeti.toSpecialOrthogonal_comp_axisSpinCLift`: the rotation of
  {forward_lean (ns := TauCeti)}`axisSpinCLift g` is $`g`.
* {forward}`TauCeti.det_axisSpinCLift`: the determinant character of
  {forward_lean (ns := TauCeti)}`axisSpinCLift g` is the angle of $`g`.

## References

* P. B. Kronheimer and T. S. Mrowka, _Monopoles and contact structures_, Inventiones Mathematicae
  130 (1997), 209–255 (the canonical $`\operatorname{Spin}^c` structure of an oriented plane field).
* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Appendix D.
-/

public section

noncomputable section

open CliffordAlgebra

namespace TauCeti

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- *The $`\operatorname{Spin}^c` lift of the rotations of $`\mathbb{R}^3` about the first axis*:
the homomorphism $`\operatorname{SO}(2) \to \operatorname{Spin}^c(3)` sending a rotation of angle
$`z` to the lift {name}`CliffordAlgebra.spinCCircle` applied to $`z` of the rotations of the plane
$`\langle e_1, e_2\rangle`. Its rotation is $`g`
({forward}`TauCeti.toSpecialOrthogonal_axisSpinCLift_apply`) and its determinant character is the
angle ({forward}`TauCeti.det_axisSpinCLift`). -/
def axisSpinCLift : axisRotationGroup →* realCliffordSpinCGroupZero 3 :=
  (spinCCircle (realCliffordForm 3 0) (nondegenerate_realCliffordForm 3 0).ne_zero
    (Pi.single 2 1) (Pi.single 1 1) (isOrtho_realCliffordForm_single (by decide) 1 1)
    (by rw [realCliffordForm_zero_single_one, realCliffordForm_zero_single_one, one_mul])).comp
    axisRotationAngle

/-- {name}`axisSpinCLift` is the plane lift {name}`CliffordAlgebra.spinCCircle` of $`(e_2, e_1)`
composed with the angle. -/
theorem axisSpinCLift_eq_comp :
    axisSpinCLift =
      (spinCCircle (realCliffordForm 3 0) (nondegenerate_realCliffordForm 3 0).ne_zero
        (Pi.single 2 1) (Pi.single 1 1) (isOrtho_realCliffordForm_single (by decide) 1 1)
        (by rw [realCliffordForm_zero_single_one, realCliffordForm_zero_single_one,
          one_mul])).comp axisRotationAngle :=
  (rfl)

/-- *The determinant character of {lean}`axisSpinCLift g` is the angle of {lean}`g`.* -/
@[simp]
theorem det_axisSpinCLift (g : axisRotationGroup) :
    spinCGroup.det _ _ (axisSpinCLift g) = axisRotationAngle g := by
  simp [axisSpinCLift_eq_comp]

/-- {name}`axisSpinCLift` lifts the inclusion of the rotations about the first axis into the linear
automorphisms of $`\mathbb{R}^3` along the rotation homomorphism of $`\operatorname{Spin}^c(3)`. -/
theorem toSpecialOrthogonal_comp_axisSpinCLift :
    ((QuadraticMap.specialOrthogonalGroup (realCliffordForm 3 0)).subtype.comp
        (spinCGroup.toSpecialOrthogonal (realCliffordForm 3 0) _)).comp axisSpinCLift =
      (euclideanLinearEquivHom ℝ (Fin 3)).comp axisRotationGroup.subtype := by
  refine MonoidHom.ext fun g ↦ LinearEquiv.toLinearMap_injective <|
    (Pi.basisFun ℝ (Fin (3 + 0))).ext fun i ↦ funext fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [axisSpinCLift_eq_comp, axisRotation_apply_one, axisRotation_apply_two,
      toSpecialOrthogonal_spinCCircle_apply_of_isOrtho (hu :=
        isOrtho_realCliffordForm_single (show (2 : Fin (3 + 0)) ≠ 0 by decide) 1 1)
        (hw := isOrtho_realCliffordForm_single (show (1 : Fin (3 + 0)) ≠ 0 by decide) 1 1)]

/-- *The rotation of {lean}`axisSpinCLift g` is {lean}`g`*, read on coordinate vectors. -/
theorem toSpecialOrthogonal_axisSpinCLift_apply (g : axisRotationGroup) (v : Fin (3 + 0) → ℝ) :
    (spinCGroup.toSpecialOrthogonal _ _ (axisSpinCLift g) :
        (Fin (3 + 0) → ℝ) ≃ₗ[ℝ] (Fin (3 + 0) → ℝ)) v =
      WithLp.ofLp ((g : ℝ³ →L[ℝ] ℝ³) (WithLp.toLp 2 v)) := by
  simpa using LinearEquiv.congr_fun (DFunLike.congr_fun toSpecialOrthogonal_comp_axisSpinCLift g) v

end TauCeti
