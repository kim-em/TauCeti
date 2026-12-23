/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Fernique
import scripts.DocRoles

set_option doc.verso true

/-!
# The group law of rotations of $`E \times E`

Mathlib's rotation {name}`ContinuousLinearMap.rotation` by an angle $`\theta` is the map
$`(x, y) \mapsto (\cos \theta \cdot x + \sin \theta \cdot y, -\sin \theta \cdot x + \cos \theta \cdot y)`
of $`E \times E`. Rotations compose by adding angles, the rotation by $`0` is the identity, and the
rotation by $`-\theta` undoes the rotation by $`\theta`. The cancellation recovers the scaled
coordinates from an image of the stabilization map
({module -checked}`TauCeti.Analysis.Normed.Operator.Rotation.Stabilization`).

## Main results

* {forward}`ContinuousLinearMap.rotation_comp_rotation`:
  $`\operatorname{rotation}(\alpha) \circ \operatorname{rotation}(\beta) = \operatorname{rotation}(\alpha + \beta)`.
* {forward}`ContinuousLinearMap.rotation_zero`: the rotation by $`0` is the identity.
* {forward}`ContinuousLinearMap.rotation_neg_rotation_cancel_apply`: the rotation by $`-\theta`
  undoes the rotation by $`\theta`.
-/

public section

open Real

namespace ContinuousLinearMap

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Rotations compose by adding angles. -/
@[simp]
theorem rotation_comp_rotation (α β : ℝ) :
    (rotation α).comp (rotation β) = (rotation (α + β) : E × E →L[ℝ] E × E) := by
  ext p <;> simp only [comp_apply, rotation_apply, cos_add, sin_add] <;> module

/-- The rotation by $`0` is the identity. -/
@[simp]
theorem rotation_zero : rotation (0 : ℝ) = ContinuousLinearMap.id ℝ (E × E) := by
  ext p <;> simp [rotation_apply]

/-- The rotation by $`-\theta` undoes the rotation by {lean}`θ`. -/
@[simp]
theorem rotation_neg_rotation_cancel_apply (θ : ℝ) (p : E × E) :
    rotation (-θ) (rotation θ p) = p := by
  rw [← comp_apply, rotation_comp_rotation, neg_add_cancel, rotation_zero, id_apply]

end ContinuousLinearMap
