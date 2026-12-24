/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
public import TauCeti.Geometry.Manifold.Measure.Submersion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import scripts.DocRoles

set_option doc.verso true

/-!
# The covering of the circle by the real line and null sets

The covering $`t \mapsto e^{2\pi i t}` of the unit circle $`S^1` by $`\mathbb{R}` is a smooth local
diffeomorphism ({name}`TauCeti.isLocalDiffeomorph_circleExp_two_pi_mul`), so it pulls null sets of
$`S^1` back to null sets of $`\mathbb{R}`
({forward}`TauCeti.isNullSet_preimage_circleExp_two_pi_mul`). In particular every fibre is null,
since a point of the one-dimensional manifold $`S^1` is null
({forward}`TauCeti.isNullSet_preimage_circleExp_two_pi_mul_singleton`); the fibre over $`1` is
$`\mathbb{Z}`.

## Main results

* {forward}`TauCeti.isNullSet_preimage_circleExp_two_pi_mul`: the preimages of null sets under
  $`t \mapsto e^{2\pi i t}` are null.
* {forward}`TauCeti.isNullSet_preimage_circleExp_two_pi_mul_singleton`: its fibres are null.
-/

public section

open Real Set
open scoped Manifold

namespace TauCeti

/-- The covering $`t \mapsto e^{2\pi i t}` pulls null sets of the circle back to null sets of
$`\mathbb{R}`. -/
theorem isNullSet_preimage_circleExp_two_pi_mul {s : Set Circle} (hs : IsNullSet (𝓡 1) s) :
    IsNullSet 𝓘(ℝ, ℝ) ((fun t : ℝ ↦ Circle.exp (2 * π * t)) ⁻¹' s) :=
  (isLocalDiffeomorph_circleExp_two_pi_mul (n := 1)).isNullSet_preimage le_rfl hs

/-- Every fibre of the covering $`t \mapsto e^{2\pi i t}` is null: points of the circle are null,
and the covering pulls null sets back to null sets. -/
theorem isNullSet_preimage_circleExp_two_pi_mul_singleton (z : Circle) :
    IsNullSet 𝓘(ℝ, ℝ) ((fun t : ℝ ↦ Circle.exp (2 * π * t)) ⁻¹' {z}) :=
  isNullSet_preimage_circleExp_two_pi_mul (countable_singleton z).isNullSet

end TauCeti
