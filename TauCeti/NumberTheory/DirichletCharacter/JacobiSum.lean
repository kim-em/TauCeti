/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.JacobiSum.Basic
public import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.JacobiSum.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Jacobi sums of Dirichlet characters

For Dirichlet characters $`\chi` and $`\psi` modulo $`N`, Mathlib's
$`\operatorname{jacobiSum}(\chi, \psi)` is $`J(\chi, \psi) = \sum_r \chi(r) \psi(1 - r)`. Over a
finite field, Mathlib relates it to Gauss sums by $`g(\chi \psi) J(\chi, \psi) = g(\chi) g(\psi)`
when $`\chi \psi \ne 1` ({name}`jacobiSum_mul_nontrivial`), and by
$`J(\chi, \psi) = g(\chi) g(\psi) / g(\chi \psi)` when also the additive character is primitive and
$`\# F` is nonzero in the values ({name}`jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum`). This
file proves the same two relations modulo every positive $`N` when $`\chi \psi` is primitive.

The product of the Gauss sums is $`\sum_t e(t) \sum_x \chi(x) \psi(t - x)`. At a unit $`t`, the
inner sum is $`(\chi \psi)(t) J(\chi, \psi)` ({name}`MulChar.sum_mul_apply_sub_eq_mul_jacobiSum`).
At a nonunit $`t`, the inner sum vanishes because $`\chi \psi` is primitive
({name}`DirichletCharacter.sum_mul_apply_sub_eq_zero_of_isPrimitive`). The relation needs the
primitivity: for $`N = 9`, complex-valued characters, a primitive $`\chi` of order $`6`,
$`\psi = \chi^{-1}` and the additive character $`e(t) = \exp(2 \pi i t / 9)`, the sum
$`J(\chi, \chi^{-1})` is $`0`, but $`g(\chi) g(\chi^{-1}) = -9`.

## Main results

* {forward}`DirichletCharacter.gaussSum_mul_jacobiSum_of_isPrimitive`: if $`\chi \psi` is primitive,
  then $`g(\chi \psi) J(\chi, \psi) = g(\chi) g(\psi)` for every additive character, with values in
  a commutative ring without zero divisors.
* {forward}`DirichletCharacter.jacobiSum_eq_gaussSum_div_of_isPrimitive`: if $`\chi \psi` is
  primitive, then $`J(\chi, \psi) = g(\chi) g(\psi) / g(\chi \psi)` for a primitive additive
  character, with values in a field.
-/

public section

open Finset

namespace DirichletCharacter

variable {N : ℕ} [NeZero N]

/-- *The Gauss–Jacobi relation modulo {lean}`N`*: if $`\chi \psi` is primitive, then
$`g(\chi \psi) J(\chi, \psi) = g(\chi) g(\psi)` for every additive character {lean}`e` of
{lean}`ZMod N`. The values lie in a commutative ring without zero divisors. -/
theorem gaussSum_mul_jacobiSum_of_isPrimitive {R : Type*} [CommRing R] [NoZeroDivisors R]
    {χ ψ : DirichletCharacter R N} (h : (χ * ψ).IsPrimitive) (e : AddChar (ZMod N) R) :
    gaussSum (χ * ψ) e * jacobiSum χ ψ = gaussSum χ e * gaussSum ψ e := by
  rw [gaussSum_mul, gaussSum, sum_mul]
  refine sum_congr rfl fun t _ ↦ ?_
  by_cases ht : IsUnit t
  · -- At a unit `t`, the inner sum is `(χ ψ)(t) J(χ, ψ)`.
    obtain ⟨v, rfl⟩ := ht
    rw [← sum_mul, MulChar.sum_mul_apply_sub_eq_mul_jacobiSum]
    ring
  · rw [MulChar.map_nonunit _ ht, zero_mul, zero_mul, ← sum_mul,
      sum_mul_apply_sub_eq_zero_of_isPrimitive h ht, zero_mul]

/-- *The Gauss–Jacobi relation modulo {lean}`N`*: if $`\chi \psi` is primitive, then
$`J(\chi, \psi) = g(\chi) g(\psi) / g(\chi \psi)` for every primitive additive character {lean}`e`
of {lean}`ZMod N`. The values lie in a field. -/
theorem jacobiSum_eq_gaussSum_div_of_isPrimitive {F : Type*} [Field F]
    {χ ψ : DirichletCharacter F N} (h : (χ * ψ).IsPrimitive) {e : AddChar (ZMod N) F}
    (he : e.IsPrimitive) :
    jacobiSum χ ψ = gaussSum χ e * gaussSum ψ e / gaussSum (χ * ψ) e := by
  rw [eq_div_iff (gaussSum_ne_zero_of_isPrimitive h he), mul_comm]
  exact gaussSum_mul_jacobiSum_of_isPrimitive h e

end DirichletCharacter
