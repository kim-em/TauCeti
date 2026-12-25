/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
import TauCeti.FieldTheory.Minpoly
import TauCeti.NumberTheory.NumberField.Quadratic.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The field $`\mathbb{Q}(\sqrt{2})`

In any ring, an element $`\theta` with minimal polynomial $`X^2 - 2` over $`\mathbb{Z}` squares to
$`2`. If such an algebraic integer generates $`K` over $`\mathbb{Q}`, then
$`K = \mathbb{Q}(\sqrt{2})` has degree two.

## Main results

* {forward}`TauCeti.NumberField.Sqrt2.minpoly_eq_X_sq_sub_C` gives the radicand form $`X^2 - C 2`.
* {forward}`TauCeti.NumberField.Sqrt2.sq_eq_two`: $`\theta^2 = 2`.
* {forward}`TauCeti.NumberField.Sqrt2.finrank_eq_two`: $`[K : \mathbb{Q}] = 2`.
-/

public section

open Polynomial NumberField

namespace TauCeti.NumberField.Sqrt2

section Ring

variable {R : Type*} [Ring R] {θ : R} (hmin : minpoly ℤ θ = X ^ 2 - 2)

include hmin

/-- The minimal polynomial $`X^2 - 2` in the quadratic presentation with radicand $`2`. -/
theorem minpoly_eq_X_sq_sub_C : minpoly ℤ θ = X ^ 2 - C 2 := by
  rw [hmin, map_ofNat]

/-- An element with minimal polynomial $`X^2 - 2` over $`\mathbb{Z}` squares to $`2`. -/
theorem sq_eq_two : θ ^ 2 = 2 := by
  rw [Algebra.pow_eq_algebraMap_of_minpoly_eq_X_pow_sub_C (minpoly_eq_X_sq_sub_C hmin), map_ofNat]

end Ring

variable {K : Type*} [Field K] [CharZero K] {θ : 𝓞 K}

/-- $`\mathbb{Q}(\sqrt{2})` has degree $`2`. -/
theorem finrank_eq_two (hmin : minpoly ℤ θ = X ^ 2 - 2)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : Module.finrank ℚ K = 2 :=
  finrank_rat_eq_two (minpoly_eq_X_sq_sub_C hmin) hgen

end TauCeti.NumberField.Sqrt2
