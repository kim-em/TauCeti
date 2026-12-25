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
# The field $`\mathbb{Q}(i)`, presented by a square root of $`-1`

In any ring, an element $`\theta` with minimal polynomial $`X^2 + 1` over $`\mathbb{Z}` squares to
$`-1` and is a unit. When $`\theta` is an algebraic integer generating a field $`K` over
$`\mathbb{Q}`, this gives a presentation of the Gaussian rationals $`K = \mathbb{Q}(i)` with
$`[K : \mathbb{Q}] = 2`.

## Main results

* {forward}`TauCeti.NumberField.GaussianRationals.minpoly_eq_X_sq_sub_C` expresses the polynomial
  in the form $`X^2 - C d` used by the quadratic-field theory.
* {forward}`TauCeti.NumberField.GaussianRationals.sq_eq_neg_one` gives the identity
  $`\theta^2 = -1`.
* {forward}`TauCeti.NumberField.GaussianRationals.isUnit` shows that $`\theta` is a unit.
* {forward}`TauCeti.NumberField.GaussianRationals.finrank_eq_two` computes the degree of
  $`\mathbb{Q}(i)`.
-/

public section

open Polynomial NumberField

namespace TauCeti.NumberField.GaussianRationals

section Ring

variable {R : Type*} [Ring R] {θ : R} (hmin : minpoly ℤ θ = X ^ 2 + 1)

include hmin

/-- The minimal polynomial $`X^2 + 1` in the quadratic presentation with radicand $`-1`. -/
theorem minpoly_eq_X_sq_sub_C : minpoly ℤ θ = X ^ 2 - C (-1) := by
  rw [hmin, map_neg, map_one, sub_neg_eq_add]

/-- An element with minimal polynomial $`X^2 + 1` over $`\mathbb{Z}` squares to $`-1`. -/
theorem sq_eq_neg_one : θ ^ 2 = -1 := by
  rw [Algebra.pow_eq_algebraMap_of_minpoly_eq_X_pow_sub_C (minpoly_eq_X_sq_sub_C hmin),
    map_neg, map_one]

/-- An element with minimal polynomial $`X^2 + 1` over $`\mathbb{Z}` is a unit. -/
theorem isUnit : IsUnit θ := by
  rw [← isUnit_pow_iff two_ne_zero, sq_eq_neg_one hmin]
  exact isUnit_one.neg

end Ring

variable {K : Type*} [Field K] [CharZero K] {θ : 𝓞 K}

/-- A field generated over $`\mathbb{Q}` by an algebraic integer with minimal polynomial $`X^2 + 1`
has degree two. -/
theorem finrank_eq_two (hmin : minpoly ℤ θ = X ^ 2 + 1)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : Module.finrank ℚ K = 2 :=
  finrank_rat_eq_two (minpoly_eq_X_sq_sub_C hmin) hgen

end TauCeti.NumberField.GaussianRationals
