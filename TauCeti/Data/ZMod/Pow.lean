/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Powers indexed by residues

If $`x^n = 1` in a monoid, then the power $`x^{\operatorname{val}(a)}` of $`x` at the canonical
representative of a residue $`a : \operatorname{ZMod}(n)` is multiplicative in $`a`. At $`n = 2` and
$`x = -1` this is the sign $`(-1)^{\operatorname{val}(a)}` of a residue modulo two. A product of
residues gives the iterated power. The residue of a natural number $`c` gives the power $`x^c`, and
negating a residue inverts the power.

## Main results

* {forward}`TauCeti.pow_val_add`:
  $`x^{\operatorname{val}(a + b)} = x^{\operatorname{val}(a)} \cdot x^{\operatorname{val}(b)}` when
  $`x^n = 1`.
* {forward}`TauCeti.pow_val_mul`:
  $`x^{\operatorname{val}(a b)} = \left(x^{\operatorname{val}(a)}\right)^{\operatorname{val}(b)}`
  when $`x^n = 1`.
* {forward}`TauCeti.pow_val_natCast`: $`x^{\operatorname{val}((c : \operatorname{ZMod}(n)))} = x^c`
  when $`x^n = 1`.
* {forward}`TauCeti.pow_val_neg`:
  $`x^{\operatorname{val}(-a)} = \left(x^{\operatorname{val}(a)}\right)^{-1}` when $`x^n = 1` and
  $`n \ne 0`.
* {forward}`TauCeti.pow_val_neg_eq_pow_val_pow`:
  $`x^{\operatorname{val}(-a)} = \left(x^{\operatorname{val}(a)}\right)^k` when $`x^n = 1` and
  $`k \equiv -1 (\operatorname{mod}(n))`, in any monoid.
* {forward}`TauCeti.pow_mul_val_inv`:
  $`x^{k \cdot \operatorname{val}((k^{-1} : \operatorname{ZMod}(n)))} = x` when $`x^n = 1` and $`k`
  is prime to $`n`.
-/

public section

namespace TauCeti

/-- *A power indexed by a residue is multiplicative in the residue:* if $`x^n = 1`, then
{lean}`x ^ (a + b).val = x ^ a.val * x ^ b.val` for {lean}`a` and {lean}`b` in {lean}`ZMod n`. -/
theorem pow_val_add {M : Type*} [Monoid M] {n : ℕ} [NeZero n] {x : M} (hx : x ^ n = 1)
    (a b : ZMod n) : x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hx, pow_add]

/-- *A power at a product of residues is an iterated power:* if $`x^n = 1`, then
{lean}`x ^ (a * b).val = (x ^ a.val) ^ b.val` for {lean}`a` and {lean}`b` in {lean}`ZMod n`. -/
theorem pow_val_mul {M : Type*} [Monoid M] {n : ℕ} {x : M} (hx : x ^ n = 1)
    (a b : ZMod n) : x ^ (a * b).val = (x ^ a.val) ^ b.val := by
  rw [ZMod.val_mul, ← pow_eq_pow_mod _ hx, pow_mul]

/-- If $`x^n = 1`, then the power of {lean}`x` at the residue of a natural number {lean}`c` is
$`x^c`. -/
theorem pow_val_natCast {M : Type*} [Monoid M] {n : ℕ} {x : M} (hx : x ^ n = 1) (c : ℕ) :
    x ^ (c : ZMod n).val = x ^ c := by
  rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hx]

/-- If $`x^n = 1`, then the power of {lean}`x` at the residue $`1` is {lean}`x`. -/
theorem pow_val_one {M : Type*} [Monoid M] {n : ℕ} {x : M} (hx : x ^ n = 1) :
    x ^ (1 : ZMod n).val = x := by
  simpa using pow_val_natCast hx 1

/-- If $`x^n = 1` with $`n \ne 0`, then the power of {lean}`x` at the negative of a residue
{lean}`a` is the inverse of the power at {lean}`a`. -/
theorem pow_val_neg {G : Type*} [DivisionMonoid G] {n : ℕ} [NeZero n] {x : G}
    (hx : x ^ n = 1) (a : ZMod n) : x ^ (-a).val = (x ^ a.val)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_val_add hx, neg_add_cancel, ZMod.val_zero, pow_zero]

/-- If $`x^n = 1` and $`k \equiv -1 (\operatorname{mod}(n))`, then the power of {lean}`x` at the
negative of a residue {lean}`a` is the {lean}`k`-th power of the power at {lean}`a`. Unlike
{name}`TauCeti.pow_val_neg`, this needs no inverses. -/
theorem pow_val_neg_eq_pow_val_pow {M : Type*} [Monoid M] {n k : ℕ} {x : M} (hx : x ^ n = 1)
    (hk : (k : ZMod n) = -1) (a : ZMod n) : x ^ (-a).val = (x ^ a.val) ^ k := by
  have hxa : (x ^ a.val) ^ n = 1 := by rw [pow_right_comm, hx, one_pow]
  rw [← mul_neg_one, ← hk, pow_val_mul hx, pow_val_natCast hxa]

/-- If $`x^n = 1` and {lean}`k` is prime to {lean}`n`, then raising {lean}`x` to the power {lean}`k`
and then to the representative of the inverse of {lean}`k` modulo {lean}`n` gives back {lean}`x`. -/
theorem pow_mul_val_inv {M : Type*} [Monoid M] {n k : ℕ} {x : M} (hx : x ^ n = 1)
    (hk : k.Coprime n) : x ^ (k * (k⁻¹ : ZMod n).val) = x := by
  rw [← pow_val_natCast hx, Nat.cast_mul, ZMod.mul_val_inv hk, pow_val_one hx]

end TauCeti
