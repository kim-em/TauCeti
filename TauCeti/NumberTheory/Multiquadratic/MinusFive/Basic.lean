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
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\operatorname{AdjoinRoot}(X^2 + 5)` model of $`\mathbb{Q}(\sqrt{-}5)`

The concrete number field $`\operatorname{AdjoinRoot}(X^2 + 5)` serving as the canonical model of
$`\mathbb{Q}(\sqrt{-}5)`, together with its integral generator. This presentation datum is
foundational: it is shared by both the class-number and the $`2`-rank worked examples for this
field, so it lives here rather than in either of them.

## Main results

* {forward}`TauCeti.NumberField.exists_minpoly_eq_X_sq_add_five_and_adjoin_eq_top`: the model has an
  integral generator with minimal polynomial $`X^2 + 5` generating the field over $`\mathbb{Q}`.
-/

public section

open NumberField Polynomial
open scoped NumberField

namespace TauCeti.NumberField

/-- $`X^2 + 5` is irreducible over $`\mathbb{Q}`, so $`\operatorname{AdjoinRoot}(X^2 + 5)` is a
field. The instance carries an explicit, field-specific name because an anonymous {name}`Fact`
({name}`Irreducible` …) instance receives an auto-generated name that ignores the radicand, so the
analogous instances for different radicands would collide under one name when the whole library is
loaded for the axioms audit. -/
instance irreducible_X_sq_add_five : Fact (Irreducible (X ^ 2 - C (-5 : ℚ))) := ⟨by
  exact (irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mpr
    (fun q _ => by nlinarith [sq_nonneg q])⟩

/-- The concrete model $`\operatorname{AdjoinRoot}(X^2 + 5)` of $`\mathbb{Q}(\sqrt{-}5)` carries an
integral generator with minimal polynomial $`X^2 + 5` generating the field over $`\mathbb{Q}`: the
presentation data shared by the class-number and $`2`-rank worked examples for this field. -/
theorem exists_minpoly_eq_X_sq_add_five_and_adjoin_eq_top :
    ∃ θ : 𝓞 (AdjoinRoot (X ^ 2 - C (-5 : ℚ))),
      minpoly ℤ θ = X ^ 2 - C (-5 : ℤ) ∧
        Algebra.adjoin ℚ {(θ : AdjoinRoot (X ^ 2 - C (-5 : ℚ)))} = ⊤ :=
  exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top_adjoinRoot (-5 : ℤ) (-5 : ℚ) (by norm_num)

end TauCeti.NumberField
