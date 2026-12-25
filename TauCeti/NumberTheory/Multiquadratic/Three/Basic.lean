/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.Basic
public import Mathlib.NumberTheory.NumberField.Basic
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Data.Rat.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\operatorname{AdjoinRoot}(X^2 - 3)` model of $`\mathbb{Q}(\sqrt{3})`

The concrete number field $`\operatorname{AdjoinRoot}(X^2 - 3)` serving as the canonical model of
the real quadratic field $`\mathbb{Q}(\sqrt{3})`, together with its integral generator. This
presentation datum is shared by the class-number and $`2`-rank computations for this field, so it
lives here rather than in either of them.

Unlike the imaginary quadratic models, where $`X^2 - d` with $`d < 0` has no rational root for sign
reasons, irreducibility here is the irrationality of $`\sqrt{3}`: a rational square root of $`3`
would make $`3` a square in $`\mathbb{Z}` ({name}`Rat.isSquare_intCast_iff`), contradicting its
primality.

## Main results

* {forward}`TauCeti.NumberField.not_isSquare_three_rat`: $`3` is not a square in $`\mathbb{Q}`.
* {forward}`TauCeti.NumberField.exists_minpoly_eq_X_sq_sub_three_and_adjoin_eq_top`: the model has
  an integral generator with minimal polynomial $`X^2 - 3` generating the field over $`\mathbb{Q}`.
-/

public section

open NumberField Polynomial
open scoped NumberField

namespace TauCeti.NumberField

/-- *$`3` is not a square in $`\mathbb{Q}`*, the arithmetic input that makes $`\mathbb{Q}(\sqrt{3})`
a quadratic field: a rational square root of $`3` would make $`3` a square in $`\mathbb{Z}`
({name}`Rat.isSquare_intCast_iff`), contradicting its primality. -/
theorem not_isSquare_three_rat : ¬ IsSquare ((3 : ℤ) : ℚ) := by
  rw [Rat.isSquare_intCast_iff]
  exact Int.prime_three.not_isSquare

/-- $`X^2 - 3` is irreducible over $`\mathbb{Q}`, so $`\operatorname{AdjoinRoot}(X^2 - 3)` is a
field. -/
instance irreducible_X_sq_sub_three : Fact (Irreducible (X ^ 2 - C (3 : ℚ))) := ⟨by
  refine (irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mpr fun q hq => ?_
  exact not_isSquare_three_rat ⟨q, by push_cast; rw [← hq]; ring⟩⟩

/-- The concrete model $`\operatorname{AdjoinRoot}(X^2 - 3)` of $`\mathbb{Q}(\sqrt{3})` carries an
integral generator with minimal polynomial $`X^2 - 3` generating the field over $`\mathbb{Q}`: the
presentation data shared by the class-number and $`2`-rank computations for this field. -/
theorem exists_minpoly_eq_X_sq_sub_three_and_adjoin_eq_top :
    ∃ θ : 𝓞 (AdjoinRoot (X ^ 2 - C (3 : ℚ))),
      minpoly ℤ θ = X ^ 2 - C (3 : ℤ) ∧
        Algebra.adjoin ℚ {(θ : AdjoinRoot (X ^ 2 - C (3 : ℚ)))} = ⊤ :=
  exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top_adjoinRoot (3 : ℤ) (3 : ℚ) (by norm_num)

end TauCeti.NumberField
