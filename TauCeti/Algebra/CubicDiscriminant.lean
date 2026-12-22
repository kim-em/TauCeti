/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Divisors of a monic cubic and of its discriminant

Two divisibility transfers for the monic cubic $`f(x) = x^3 + a_2x^2 + a_4x + a_6` over a
commutative ring. A divisor of $`f(x)` divides $`f'(x)^2` exactly when it divides the quartic
$`3x^4 + 4a_2x^3 + 6a_4x^2 + 12a_6x + (4a_2a_6 - a_4^2)`; and a common divisor of $`f(x)` and
$`f'(x)^2` divides
{forward_lean (ns := TauCeti.Cubic)}`_root_.Cubic.discr (⟨1, a₂, a₄, a₆⟩ : _root_.Cubic ℤ)`.

Both are certified by explicit polynomial identities in $`x`, so no hypothesis beyond the
divisibilities is needed — no domain, no ellipticity, nothing about the ring beyond commutativity.

Composing them is the algebraic half of the sharp discriminant bound in Nagell–Lutz: a divisor of
the cubic which also divides that quartic divides the cubic's discriminant.

The second transfer also shows that a repeated root modulo $`d` forces $`d` to divide the
discriminant: if $`x`, $`y`, $`z` have the elementary symmetric functions $`-a_2`, $`a_4`, $`-a_6`
modulo $`d`, so that the cubic is $`(X - x)(X - y)(X - z)` modulo $`d`, and $`x \equiv y`, then $`x`
is a common root of the cubic and its derivative modulo $`d`.

## Main results

* {forward}`TauCeti.Cubic.dvd_derivative_sq_iff`
* {forward}`TauCeti.Cubic.dvd_discr`
* {forward}`TauCeti.Cubic.dvd_discr_of_dvd_sub`

## Provenance

The first two lemmas are ported from the AINTLIB NagellLutz project
([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0), at [dev/modular-curves @
9fec8eba7652][AINTLIB-9fec8eb],
[LutzNagell/LutzNagellTheorem/GeneralDiscriminant.lean][GeneralDiscriminant], where the two
identities appear inline inside the discriminant argument rather than as separate lemmas.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-9fec8eb]: https://github.com/CBirkbeck/AINTLIB/tree/9fec8eba76523ac2fdd532b11bb34eec367a43e1
[GeneralDiscriminant]: https://github.com/CBirkbeck/AINTLIB/blob/9fec8eba76523ac2fdd532b11bb34eec367a43e1/projects/NagellLutz/LutzNagell/LutzNagellTheorem/GeneralDiscriminant.lean
-/

public section

namespace TauCeti.Cubic

variable {R : Type*} [CommRing R] {d a₂ a₄ a₆ x : R}

/-- If {lean}`d` divides the monic cubic $`f(x) = x^3 + a_2x^2 + a_4x + a_6`, then {lean}`d` divides
$`f'(x)^2` if and only if it divides the quartic
$`3x^4 + 4a_2x^3 + 6a_4x^2 + 12a_6x + (4a_2a_6 - a_4^2)`.

The two are related by $`f'(x)^2 + (\text{that quartic}) = (12x + 4a_2) \cdot f(x)`, an identity in
{lean}`x`. -/
theorem dvd_derivative_sq_iff (hf : d ∣ x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆) :
    d ∣ (3 * x ^ 2 + 2 * a₂ * x + a₄) ^ 2 ↔
      d ∣ 3 * x ^ 4 + 4 * a₂ * x ^ 3 + 6 * a₄ * x ^ 2 + 12 * a₆ * x + (4 * a₂ * a₆ - a₄ ^ 2) := by
  have hid : (3 * x ^ 2 + 2 * a₂ * x + a₄) ^ 2 =
      (12 * x + 4 * a₂) * (x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆) -
        (3 * x ^ 4 + 4 * a₂ * x ^ 3 + 6 * a₄ * x ^ 2 + 12 * a₆ * x + (4 * a₂ * a₆ - a₄ ^ 2)) := by
    ring
  rw [hid, dvd_sub_right (hf.mul_left _)]

/-- If {lean}`d` divides both the monic cubic $`f(x) = x^3 + a_2x^2 + a_4x + a_6` and $`f'(x)^2`,
then it divides the cubic's discriminant.

{lean}`Cubic.discr ⟨1, a₂, a₄, a₆⟩` is an explicit combination of $`f(x)` and $`f'(x)^2`, an
identity in {lean}`x`. -/
theorem dvd_discr (hf : d ∣ x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆)
    (hderiv : d ∣ (3 * x ^ 2 + 2 * a₂ * x + a₄) ^ 2) :
    d ∣ (_root_.Cubic.mk 1 a₂ a₄ a₆).discr := by
  have hid : (_root_.Cubic.mk 1 a₂ a₄ a₆).discr =
      (27 * x ^ 3 + 27 * a₂ * x ^ 2 + 27 * a₄ * x - 4 * a₂ ^ 3 + 18 * a₂ * a₄ - 27 * a₆) *
          (x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆)
        - (3 * x ^ 2 + 2 * a₂ * x - a₂ ^ 2 + 4 * a₄) * (3 * x ^ 2 + 2 * a₂ * x + a₄) ^ 2 := by
    simp only [_root_.Cubic.discr]; ring
  exact hid ▸ dvd_sub (hf.mul_left _) (hderiv.mul_left _)

/-- *A repeated root modulo {lean}`d` makes {lean}`d` divide the discriminant.* If {lean}`x`,
{lean}`y`, {lean}`z` are the roots of the monic cubic $`X^3 + a_2X^2 + a_4X + a_6` modulo {lean}`d`,
that is {lean}`d` divides $`x + y + z + a_2`, $`xy + xz + yz - a_4` and $`xyz + a_6`, and
$`x \equiv y` modulo {lean}`d`, then {lean}`d` divides the cubic's discriminant. -/
theorem dvd_discr_of_dvd_sub {y z : R} (h₁ : d ∣ x + y + z + a₂)
    (h₂ : d ∣ x * y + x * z + y * z - a₄) (h₃ : d ∣ x * y * z + a₆) (h : d ∣ x - y) :
    d ∣ (_root_.Cubic.mk 1 a₂ a₄ a₆).discr := by
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨w, hw⟩ := h₂
  obtain ⟨r, hr⟩ := h₃
  obtain ⟨e, he⟩ := h
  -- the cubic is `(X - x)(X - y)(X - z) + d (u X² - w X + r)`, and `x - y = d e`
  refine dvd_discr (x := x) ⟨u * x ^ 2 - w * x + r, ?_⟩
    (dvd_pow ⟨e * (x - z) + 2 * u * x - w, ?_⟩ two_ne_zero)
  · linear_combination x ^ 2 * hu - x * hw + hr
  · linear_combination 2 * x * hu - hw + (x - z) * he

end TauCeti.Cubic
