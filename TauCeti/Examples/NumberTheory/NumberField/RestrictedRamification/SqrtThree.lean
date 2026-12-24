/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Quadratic

set_option doc.verso true

/-!
# Check: a square root of $`3` does not lie in $`\mathbb{Q}_S` for $`S` the places above $`2`

Let $`S` be the set of finite places of $`\mathbb{Q}` above $`2` and $`\Omega` any field extension
of $`\mathbb{Q}`. A root $`x` of $`X^2 - 3` in $`\Omega` does not lie in the maximal extension
$`\mathbb{Q}_S` unramified outside $`S`: $`3` divides the squarefree radicand $`3` and lies below no
place above $`2`, so this is a case of
{name}`TauCeti.RestrictedRamification.notMem_maxUnramifiedOutside_of_sq_eq_of_dvd`
($`\mathbb{Q}(x) \cong \mathbb{Q}(\sqrt{3})` has discriminant $`12`, and $`3 \notin S`). This is the
counterpart of the roots $`i`, $`\sqrt{2}`, $`\sqrt{-}2` that do lie in $`\mathbb{Q}_S`
({module -checked}`TauCeti.Examples.NumberTheory.NumberField.RestrictedRamification.Roots`).
-/

public section

open scoped NumberField

namespace TauCeti.Examples.RestrictedRamification

open TauCeti.RestrictedRamification

variable {Ω : Type*} [Field Ω] [Algebra ℚ Ω] {x : Ω}

/-- *A root of $`X^2 - 3` does not lie in $`\mathbb{Q}_S`, $`S` the places above $`2`*: $`3`
ramifies in $`\mathbb{Q}(\sqrt{3})`, since it divides the discriminant $`12`, and the place $`3` is
not in $`S`. -/
theorem notMem_maxUnramifiedOutside_two_of_sq_eq_three (hx : x ^ 2 = 3) :
    x ∉ maxUnramifiedOutside ℚ Ω {v | (2 : 𝓞 ℚ) ∈ v.asIdeal} :=
  notMem_maxUnramifiedOutside_of_sq_eq_of_dvd (a := 3) Int.prime_three.squarefree
    (by exact_mod_cast hx) Nat.prime_three dvd_rfl
    -- `2 ∈ v` and `3 ∈ v` give `1 = 3 - 2 ∈ v`.
    fun v h2 h3 ↦ v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by
      convert sub_mem h3 h2 using 1
      norm_num))

end TauCeti.Examples.RestrictedRamification
