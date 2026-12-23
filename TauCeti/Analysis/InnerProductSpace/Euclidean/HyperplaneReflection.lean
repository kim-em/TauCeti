/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HyperplaneReflection
public import TauCeti.Analysis.InnerProductSpace.PiL2
import scripts.DocRoles

set_option doc.verso true

/-!
# Hyperplane reflections of $`\mathbb{R}^{m+1} = \mathbb{R} \times \mathbb{R}^m`

Splitting off the first coordinate identifies $`\mathbb{R}^{m+1}` with
$`\mathbb{R} \times \mathbb{R}^m` ({name}`EuclideanSpace.consEquivL`). A hyperplane of
$`\mathbb{R}^{m+1}` with normal $`(0, \nu)` is the product of $`\mathbb{R}` with a hyperplane of
$`\mathbb{R}^m` with normal $`\nu`, and the reflection in it ({name}`TauCeti.hyperplaneReflection`)
leaves the first coordinate alone.

## Main declarations

* {forward}`TauCeti.hyperplaneReflection_consEquivL`: on
  $`\mathbb{R}^{m+1} = \mathbb{R} \times \mathbb{R}^m`, the reflection in a hyperplane with normal
  $`(0, \nu)` is the reflection with normal $`\nu` in the last $`m` coordinates.
-/

public section

namespace TauCeti

/-- On $`\mathbb{R}^{m+1} = \mathbb{R} \times \mathbb{R}^m`, the reflection in the hyperplane
$`\{y \mid \langle y, (0, \nu) \rangle = c\}` is the reflection in
$`\{x \mid \langle x, \nu \rangle = c\}` of $`\mathbb{R}^m`, acting on the last {lean}`m`
coordinates only. -/
theorem hyperplaneReflection_consEquivL {m : ℕ} (ν : EuclideanSpace ℝ (Fin m)) (c : ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin m)) :
    hyperplaneReflection (EuclideanSpace.consEquivL ℝ m (0, ν)) c
        (EuclideanSpace.consEquivL ℝ m z) =
      EuclideanSpace.consEquivL ℝ m (z.1, hyperplaneReflection ν c z.2) := by
  have hn : ‖EuclideanSpace.consEquivL ℝ m (0, ν)‖ ^ 2 = ‖ν‖ ^ 2 := by
    simp [EuclideanSpace.norm_consEquivL_sq]
  apply (EuclideanSpace.consEquivL ℝ m).symm.injective
  ext <;> simp [hyperplaneReflection_apply, EuclideanSpace.inner_consEquivL_zero, hn]

end TauCeti
