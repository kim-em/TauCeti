/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Hilbert 90 for quadratic fields

Let {forward_lean}`L = QuadraticAlgebra K a b` be a quadratic field over a field $`K`, with
conjugation $`\sigma` = {name (full := Star.star)}`star`. Every element $`\gamma` of norm one has
the form $`\sigma(\delta) / \delta` for a unit $`\delta` of $`L`
({forward}`QuadraticAlgebra.exists_star_eq_mul_of_norm_eq_one`): this is Hilbert's theorem 90 for
the cyclic extension $`L/K`.

The proof is direct. The unit $`\delta = 1 + \sigma(\gamma)` works, because
$`\gamma \sigma(\gamma) = N(\gamma) = 1`, unless $`\gamma = -1`. For $`\gamma = -1` the element
$`\delta = \omega - \sigma(\omega)` works, because $`\sigma` exchanges $`\omega` and
$`\sigma(\omega)`, unless it vanishes; and it vanishes only when $`2 = 0`, where $`\gamma = -1 = 1`
and $`\delta = 1` works. Mathlib's general form for cyclic Galois extensions is
{name (scope := "Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90")}`groupCohomology.exists_div_of_norm_eq_one`,
stated for a generator of the Galois group and for
{name (scope := "Mathlib.RingTheory.Norm.Defs")}`Algebra.norm`. The statement here is in terms of
the conjugation and norm of the quadratic algebra itself and needs no Galois structure, so it also
covers the purely inseparable quadratic fields of characteristic two, where the conjugation is the
identity.

## Main results

* {forward}`QuadraticAlgebra.exists_star_eq_mul_of_norm_eq_one`: an element $`\gamma` of norm one
  satisfies $`\sigma(\delta) = \gamma \delta` for some unit $`\delta`.

## References

* S. Lang, _Algebra_, Graduate Texts in Mathematics 211, Springer (2002), Chapter VI, Theorem 6.1.
-/

public section

open scoped QuadraticAlgebra

namespace QuadraticAlgebra

variable {K : Type*} [Field K] {a b : K} [Fact (∀ r : K, r ^ 2 ≠ a + b * r)]

/-- *Hilbert 90 for a quadratic field.* If $`\gamma \in K(\omega)` has norm one, then
$`\sigma(\delta) = \gamma \delta` for some unit $`\delta`, where $`\sigma` is the conjugation:
$`\gamma = \sigma(\delta) / \delta`. -/
theorem exists_star_eq_mul_of_norm_eq_one {γ : QuadraticAlgebra K a b} (hγ : norm γ = 1) :
    ∃ δ : (QuadraticAlgebra K a b)ˣ, star (δ : QuadraticAlgebra K a b) = γ * δ := by
  by_cases h : 1 + star γ = 0
  · -- Here `γ = -1`.
    have hγ' : γ = -1 := by
      rw [← star_star γ, eq_neg_of_add_eq_zero_right h, star_neg, star_one]
    subst hγ'
    by_cases hω : (ω : QuadraticAlgebra K a b) - star ω = 0
    · -- Then `2 = 0`, so `-1 = 1` and `δ = 1` works.
      have h2 : (-1 : K) = 1 := by
        have := congrArg im hω
        simp only [im_sub, im_omega, im_star, im_zero] at this
        linear_combination -this
      refine ⟨1, ?_⟩
      ext <;> simp [h2]
    · refine ⟨Units.mk0 _ hω, ?_⟩
      simp only [Units.val_mk0, star_sub, star_star]
      ring
  · refine ⟨Units.mk0 _ h, ?_⟩
    simp only [Units.val_mk0, star_add, star_one, star_star, mul_add, mul_one]
    rw [← algebraMap_norm_eq_mul_star, hγ, map_one, add_comm]

end QuadraticAlgebra
