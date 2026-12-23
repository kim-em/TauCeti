/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm
import scripts.DocRoles

set_option doc.verso true

/-!
# The seminorm of an automorphism of $`\mathbb{C}`

For a ring automorphism $`\sigma` of $`\mathbb{C}`, {forward_lean}`Complex.autSeminorm σ` is the
ring seminorm $`x \mapsto \|\sigma x\|`: the absolute value composed with $`\sigma`. Bounding
$`\|\sigma x\|` for every $`\sigma` is how sizes of algebraic coefficients are measured, and this
family of seminorms lets such bounds be phrased with
{name (scope := "TauCeti.LinearAlgebra.Finsupp.BoundedCombination")}`TauCeti.IsBoundedCombination`.

## Main definitions

* {forward_lean}`Complex.autSeminorm σ`: the ring seminorm $`x \mapsto \|\sigma x\|` on
  $`\mathbb{C}`, with {forward}`Complex.autSeminorm_apply`.
-/

public section

namespace Complex

/-- The ring seminorm $`x \mapsto \|\sigma x\|` on $`\mathbb{C}` attached to an automorphism
{lean}`σ` of $`\mathbb{C}`: the absolute value composed with {lean}`σ`. -/
noncomputable def autSeminorm (σ : ℂ ≃+* ℂ) : RingSeminorm ℂ :=
  ((NormedField.toMulRingNorm ℂ).toMulRingSeminorm.comp σ.toRingHom).toRingSeminorm

/-- The seminorm attached to {lean}`σ` evaluated at {lean}`x` is {lean}`‖σ x‖`. -/
@[simp]
theorem autSeminorm_apply (σ : ℂ ≃+* ℂ) (x : ℂ) : autSeminorm σ x = ‖σ x‖ := by
  simp [autSeminorm]

end Complex
