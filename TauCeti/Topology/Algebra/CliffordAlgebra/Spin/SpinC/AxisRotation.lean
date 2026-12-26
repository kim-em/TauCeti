/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinC.AxisRotation
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.CircleLift
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of the $`\operatorname{Spin}^c` lift of the rotations about an axis

The rotations of $`\mathbb{R}^3` about the first coordinate axis, {name}`TauCeti.axisRotationGroup`,
carry the topology of a subgroup of the orthogonal group of $`\mathbb{R}^3`, with the operator norm
topology. The lift {name}`TauCeti.axisSpinCLift`, from $`\operatorname{SO}(2)` to
$`\operatorname{Spin}^c(3)`, is continuous ({forward}`TauCeti.continuous_axisSpinCLift`): it is the
continuous plane lift
{name}`CliffordAlgebra.spinCCircle` composed with the angle {name}`TauCeti.axisRotationAngle`, which
is continuous ({name}`TauCeti.continuous_axisRotationAngle`). Continuity is what lets the lift
change the structure group of the principal $`\operatorname{SO}(2)`-bundle of frames adapted to a
unit vector field on an oriented three-dimensional bundle.

## Main definitions

* {forward}`TauCeti.axisSpinCLiftContinuousMonoidHom`: the lift as a continuous homomorphism.

## Main results

* {forward}`TauCeti.continuous_axisSpinCLift`: the $`\operatorname{Spin}^c` lift of the rotations
  about the first axis is continuous.
-/

public section

noncomputable section

open CliffordAlgebra

namespace TauCeti

/-- *The $`\operatorname{Spin}^c` lift of the rotations about the first axis is continuous.* -/
@[fun_prop]
theorem continuous_axisSpinCLift : Continuous axisSpinCLift := by
  rw [axisSpinCLift_eq_comp]
  exact (continuous_spinCCircle _ _ _).comp continuous_axisRotationAngle

/-- The lift {name}`TauCeti.axisSpinCLift` of the rotations about the first axis to
$`\operatorname{Spin}^c(3)`, as a continuous homomorphism. It is exposed so that its underlying
homomorphism is {name}`TauCeti.axisSpinCLift` by definition, which is what the extension of
structure group along it is stated with. -/
@[expose] noncomputable def axisSpinCLiftContinuousMonoidHom :
    axisRotationGroup →ₜ*
      spinCGroup (realCliffordForm 3 0) (nondegenerate_realCliffordForm 3 0).ne_zero :=
  ⟨axisSpinCLift, continuous_axisSpinCLift⟩

@[simp]
theorem axisSpinCLiftContinuousMonoidHom_apply (g : axisRotationGroup) :
    axisSpinCLiftContinuousMonoidHom g = axisSpinCLift g :=
  (rfl)

end TauCeti
