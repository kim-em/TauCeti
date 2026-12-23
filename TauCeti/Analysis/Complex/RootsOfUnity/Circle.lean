/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import scripts.DocRoles

set_option doc.verso true

/-!
# Roots of unity in the circle

Mathlib's {name}`ZMod.toCircle`, an {name}`AddChar` from {name}`ZMod` $`n` to {name}`Circle`, sends
$`j` to $`e^{2\pi i j / n}`. This file records that its values are exactly the $`n`-th roots of
unity of the circle, in the form used to compare points of the circle with the same $`n`-th power.
These are the facts needed to identify the orbits of the cyclic rotation groups $`\mathbb{Z}/n`
acting on the circle, as in the quotient constructions of lens spaces.

## Main results

* {forward}`ZMod.toCircle_intCast_eq_circleExp`: the value at the class of an integer $`j` is the
  point $`\operatorname{Circle.exp}(2\pi j / n)`.
* {forward}`ZMod.toCircle_pow_eq_one`: every value of {name}`ZMod.toCircle` is an $`n`-th root of
  unity.
* {forward}`ZMod.exists_toCircle_eq_of_pow_eq_one`: every $`n`-th root of unity in the circle is a
  value of {name}`ZMod.toCircle`.
* {forward}`ZMod.toCircle_pow_mul_eq_self_iff`: for $`n` coprime to $`b`, multiplication by
  $`\operatorname{toCircle}(k)^b` fixes a nonzero complex number only for $`k = 0`, so
  $`\mathbb{Z}/n` acts freely on $`\mathbb{C} \setminus \{0\}` this way.
* {forward}`ZMod.exists_toCircle_pow_eq_toCircle`: for $`n` coprime to $`b`, every $`n`-th root of
  unity $`\operatorname{toCircle}(j)` is the $`b`-th power of an $`n`-th root of unity.
* {forward}`ZMod.natCard_toCircle_pow_eq_one`: for arbitrary $`b`, exactly $`\gcd(n, b)` elements
  $`k` have $`\operatorname{toCircle}(k)^b = 1`, so the kernel of this action of $`\mathbb{Z}/n` has
  order $`\gcd(n, b)`.
-/

public section

namespace ZMod

variable {n : ℕ} [NeZero n]

open Real in
/-- The value of {name}`ZMod.toCircle` at the class of an integer {lean}`j` is the point
$`\exp(2\pi j / n)` of the circle, the form of {name}`ZMod.toCircle_intCast` in terms of
{name}`Circle.exp`. -/
theorem toCircle_intCast_eq_circleExp (j : ℤ) :
    toCircle (j : ZMod n) = Circle.exp (2 * π * j / n) := by
  ext
  rw [toCircle_intCast, Circle.coe_exp]
  push_cast
  ring_nf

/-- The values of {name}`ZMod.toCircle` are {lean}`n`-th roots of unity. -/
theorem toCircle_pow_eq_one (j : ZMod n) : toCircle j ^ n = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, natCast_self, zero_mul, AddChar.map_zero_eq_one]

/-- *The {lean}`n`-th roots of unity in the circle are the values of {name}`ZMod.toCircle`.* -/
theorem exists_toCircle_eq_of_pow_eq_one {ζ : Circle} (hζ : ζ ^ n = 1) :
    ∃ j : ZMod n, toCircle j = ζ := by
  obtain ⟨j, hj⟩ := (bijective_rootsOfUnityAddChar (n := n)).2 ⟨toUnits ζ, by
    rw [mem_rootsOfUnity, ← map_pow, hζ, map_one]⟩
  exact ⟨j, by simpa using congrArg (fun u : rootsOfUnity n Circle ↦ ((u : Circleˣ) : Circle)) hj⟩

/-- Since {name}`toCircle` is injective, {lean}`toCircle k ^ b = 1` exactly when $`b \cdot k = 0`.
-/
theorem toCircle_pow_eq_one_iff {b : ℕ} {k : ZMod n} : toCircle k ^ b = 1 ↔ b • k = 0 := by
  rw [← AddChar.map_nsmul_eq_pow, ← (toCircle (N := n)).map_zero_eq_one, injective_toCircle.eq_iff]

/-- *The rotations by {lean}`b`-th powers of {lean}`n`-th roots of unity act freely.* For {lean}`n`
coprime to {lean}`b`, multiplication by {lean}`toCircle k ^ b` fixes a nonzero complex number
{lean}`w` only for $`k = 0`. -/
theorem toCircle_pow_mul_eq_self_iff {b : ℕ} (hnb : n.Coprime b) {w : ℂ} (hw : w ≠ 0)
    {k : ZMod n} : ((toCircle k ^ b : Circle) : ℂ) * w = w ↔ k = 0 := by
  rw [mul_eq_right₀ hw, Circle.coe_eq_one, toCircle_pow_eq_one_iff, nsmul_eq_mul,
    ((isUnit_iff_coprime b n).2 hnb.symm).mul_right_eq_zero]

/-- *Every {lean}`n`-th root of unity is a {lean}`b`-th power of one* when {lean}`n` is coprime to
{lean}`b`: each value {lean}`toCircle j` is $`\operatorname{toCircle}(k)^b` for some $`k` in
{lean}`ZMod n`.
-/
theorem exists_toCircle_pow_eq_toCircle {b : ℕ} (hnb : n.Coprime b) (j : ZMod n) :
    ∃ k : ZMod n, toCircle k ^ b = toCircle j := by
  -- `b` is a unit `u` of `ℤ/n`, so `k = u⁻¹ j` works.
  obtain ⟨u, hu⟩ := (isUnit_iff_coprime b n).2 hnb.symm
  refine ⟨(u⁻¹ : (ZMod n)ˣ) * j, ?_⟩
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← hu, ← mul_assoc, Units.mul_inv, one_mul]

/-- *The kernel of the rotations by {lean}`b`-th powers of {lean}`n`-th roots of unity has order
$`\gcd(n, b)`.* Exactly $`\gcd(n, b)` elements $`k \in \mathbb{Z}/n` have
$`\operatorname{toCircle}(k)^b = 1`, that is, act trivially on $`\mathbb{C}` by multiplication by
$`\operatorname{toCircle}(k)^b`. So this action of $`\mathbb{Z}/n` is effective exactly when
{lean}`n` and {lean}`b` are coprime. -/
theorem natCard_toCircle_pow_eq_one (b : ℕ) :
    Nat.card {k : ZMod n // toCircle k ^ b = 1} = n.gcd b := by
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun k ↦ ?_)).trans
    ((IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod n) b).trans (by rw [Nat.card_zmod]))
  rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, toCircle_pow_eq_one_iff]

end ZMod
