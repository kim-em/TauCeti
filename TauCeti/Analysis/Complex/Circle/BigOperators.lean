/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Circle
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite products on the unit circle

The coercion {lean}`Circle → ℂ` is the monoid homomorphism {name}`Circle.coeHom`, so it commutes
with finite products ({forward}`Circle.coe_prod`), next to Mathlib's {name}`Circle.coe_mul`.
Consequently, complex conjugation inverts finite products of coercions of points on the unit circle
({forward}`Circle.starRingEnd_prod_coe`). The exponential {name}`Circle.exp` turns finite sums into
finite products ({forward}`Circle.exp_sum`).
-/

public section

open ComplexConjugate

namespace Circle

/-- The coercion to $`\mathbb{C}` of a finite product of points of the circle is the product of
their coercions. -/
@[simp, norm_cast]
theorem coe_prod {ι : Type*} (s : Finset ι) (f : ι → Circle) :
    ((∏ i ∈ s, f i : Circle) : ℂ) = ∏ i ∈ s, (f i : ℂ) :=
  map_prod coeHom f s

/-- Complex conjugation inverts a finite product of coercions of points on the unit circle. -/
theorem starRingEnd_prod_coe {ι : Type*} (s : Finset ι) (f : ι → Circle) :
    conj (∏ i ∈ s, (f i : ℂ)) = (∏ i ∈ s, (f i : ℂ))⁻¹ := by
  rw [← coe_prod, ← coe_inv_eq_conj, coe_inv]

/-- {name}`Circle.exp` turns a finite sum into the product of the exponentials. -/
theorem exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    exp (∑ i ∈ s, f i) = ∏ i ∈ s, exp (f i) :=
  map_sum Real.probChar.toAddMonoidHom f s

end Circle
