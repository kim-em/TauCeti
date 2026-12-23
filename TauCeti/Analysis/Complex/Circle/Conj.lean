/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex conjugation and the action of the circle

A point $`z` of the unit circle acts on $`\mathbb{C}` by multiplication, and
$`\operatorname{conj}(z) = z^{-1}`. So complex conjugation intertwines the action of $`z` with the
action of $`z^{-1}`: $`\operatorname{conj}(z \cdot w) = z^{-1} \cdot \operatorname{conj}(w)`
({forward}`Circle.starRingEnd_smul`). This is what makes conjugation an equivariant map from the
circle representation on $`\mathbb{C}` to its inverse, as used for the Hermitian line of the inverse
of a principal $`U(1)`-bundle.
-/

public section

open ComplexConjugate

namespace Circle

/-- Complex conjugation intertwines multiplication by a point {lean}`z` of the circle with
multiplication by $`z^{-1}`: {lean}`conj (z • w) = z⁻¹ • conj w`. -/
theorem starRingEnd_smul (z : Circle) (w : ℂ) : conj (z • w) = z⁻¹ • conj w := by
  simp [smul_def, ← coe_inv_eq_conj]

end Circle
