/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Basic.Real.Star
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import scripts.DocRoles

set_option doc.verso true

/-!
# The sign of a bit

The values of a Boolean function are often replaced by signs: the bit {name}`true` becomes $`-1` and
the bit {name}`false` becomes $`1`. This turns counting into summation: the sum of the signs of a
family of bits is the number of {name}`false` bits minus the number of {name}`true` bits, and the
sign of an exclusive or is the product of the signs. In communication complexity, discrepancy and
the sign matrix of the inner product function are stated in these terms; the $`\{\pm 1\}` spin
variables {name (scope := "TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic")}`TauCeti.spin`
of Ising models are the signs of the coordinates of a configuration.

## Main definitions

* {forward_lean}`TauCeti.boolSign b`: the real number $`-1` for {name}`true` and $`1` for
  {name}`false`.

## Main results

* {forward}`TauCeti.boolSign_xor`: the sign of {forward_lean}`xor a b` is the product of the signs.
* {forward}`TauCeti.prod_boolSign`: a product of signs is $`(-1)^k`, with $`k` the number of factors
  whose bit is {name}`true`.
-/

public section

open Finset

namespace TauCeti

/-- The sign $`\pm1` of a bit: $`-1` for {name}`true` and $`1` for {name}`false`. -/
def boolSign (b : Bool) : ℝ :=
  if b then -1 else 1

theorem boolSign_def (b : Bool) : boolSign b = if b then -1 else 1 :=
  (rfl)

@[simp]
theorem boolSign_true : boolSign true = -1 :=
  (rfl)

@[simp]
theorem boolSign_false : boolSign false = 1 :=
  (rfl)

theorem boolSign_eq_neg_one_pow (b : Bool) : boolSign b = (-1) ^ b.toNat := by
  cases b <;> simp

@[simp]
theorem boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> simp

@[simp]
theorem boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> simp

/-- The sign of an exclusive or is the product of the signs. -/
@[simp]
theorem boolSign_xor (a b : Bool) : boolSign (xor a b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> simp

theorem boolSign_injective : Function.Injective boolSign := by
  intro a b h
  cases a <;> cases b <;> first | rfl | norm_num at h

@[simp]
theorem boolSign_inj {a b : Bool} : boolSign a = boolSign b ↔ a = b :=
  boolSign_injective.eq_iff

@[simp]
theorem abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> simp

/-- A sign is a unitary element of $`\mathbb{R}`, so a matrix of signs has unitary entries. -/
theorem boolSign_mem_unitary (b : Bool) : boolSign b ∈ unitary ℝ := by
  rw [Unitary.mem_iff_self_mul_star, star_trivial, boolSign_mul_self]

/-- The sign of the parity of {lean}`k` is $`(-1)^k`. -/
@[simp]
theorem boolSign_decide_odd (k : ℕ) : boolSign (decide (Odd k)) = (-1) ^ k := by
  rcases Nat.even_or_odd k with hk | hk
  · simp [hk.neg_one_pow, Nat.not_odd_iff_even.2 hk]
  · simp [hk.neg_one_pow, hk]

/-- A product of signs is $`(-1)^k`, where $`k` counts the factors whose bit is {name}`true`. -/
theorem prod_boolSign {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    ∏ i ∈ s, boolSign (f i) = (-1) ^ #{i ∈ s | f i = true} := by
  rw [← prod_const, prod_filter]
  exact prod_congr rfl fun i _ => by cases f i <;> simp

end TauCeti
