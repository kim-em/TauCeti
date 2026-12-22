/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.Exponent
import scripts.DocRoles

set_option doc.verso true

/-!
# The exponent of a commutative monoid whose additive copy is a $`\mathbb{Z}/n\mathbb{Z}`-module

Scalars from {forward_lean}`ZMod n` act on a {forward_lean}`ZMod n`-module, so $`n` kills it.
Written multiplicatively, a commutative monoid whose additive copy carries a
{forward_lean}`ZMod n`-module structure therefore has exponent dividing $`n`; for a prime $`n` it is
elementary abelian. This is the converse of {name}`AddCommMonoid.zmodModule` and
{name}`AddCommGroup.zmodModule`, which build the module structure out of that divisibility, and it
is what recovers the group-theoretic hypothesis from a module structure that some other construction
supplied. The additive form is the same statement, through {name}`AddMonoid.exponent_additive`.

In the other direction, the multiplicative copy of a {forward_lean}`ZMod n`-module has exponent
dividing $`n`: the $`n`-th power of each of its elements is trivial. Conversely,
{forward}`Additive.zmodModule` is {name}`AddCommGroup.zmodModule` for the additive copy of a
commutative group written multiplicatively: it builds the module structure from the hypothesis
$`x^n = 1`.

## Main definitions

* {forward}`Additive.zmodModule`: the {forward_lean}`ZMod n`-module structure on the additive copy
  of a commutative group in which $`x^n = 1` for all $`x`.

## Main results

* {forward}`TauCeti.exponent_dvd_of_module_zmod`: a commutative monoid whose additive copy is a
  {forward_lean}`ZMod n`-module has exponent dividing $`n`.
* {forward}`Multiplicative.pow_eq_one_of_module_zmod`: the $`n`-th power of an element of the
  multiplicative copy of a {forward_lean}`ZMod n`-module is trivial.
-/

public section

/-- The {lean}`ZMod n`-module structure on the additive copy {lean}`Additive G` of a commutative
group {lean}`G` in which $`x^n = 1` for all $`x`. It is {name}`AddCommGroup.zmodModule` for
{lean}`Additive G`; for $`n = 0` there is no condition, and it is the structure of
$`\mathbb{Z}`-module. See note \[reducible non-instances\]. -/
abbrev Additive.zmodModule {n : ℕ} {G : Type*} [CommGroup G] (h : ∀ x : G, x ^ n = 1) :
    Module (ZMod n) (Additive G) :=
  AddCommGroup.zmodModule fun x ↦ by rw [← ofMul_toMul x, ← ofMul_pow, h, ofMul_one]

namespace TauCeti

/-- A commutative monoid whose additive copy is a {lean}`ZMod n`-module has exponent dividing
{lean}`n`, since {lean}`n` kills every {lean}`ZMod n`-module. -/
theorem exponent_dvd_of_module_zmod {n : ℕ} {W : Type*} [CommMonoid W]
    [Module (ZMod n) (Additive W)] : Monoid.exponent W ∣ n :=
  Monoid.exponent_dvd_of_forall_pow_eq_one fun w ↦ Additive.ofMul.injective <| by
    rw [ofMul_pow, ofMul_one, ← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]

end TauCeti

/-- The {lean}`n`-th power of an element of the multiplicative copy of a {lean}`ZMod n`-module is
trivial, since {lean}`n` kills every {lean}`ZMod n`-module. -/
theorem Multiplicative.pow_eq_one_of_module_zmod {n : ℕ} {G : Type*} [AddCommMonoid G]
    [Module (ZMod n) G] (x : Multiplicative G) : x ^ n = 1 :=
  Multiplicative.toAdd.injective <| by
    rw [toAdd_pow, toAdd_one, ← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]
