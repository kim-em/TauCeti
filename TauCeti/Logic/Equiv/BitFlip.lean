/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fintype.Card
import scripts.DocRoles

set_option doc.verso true

/-!
# Flipping one bit of a Boolean configuration

For a type $`\iota` with decidable equality, {forward}`TauCeti.bitFlip` $`i` is the involution of
the configurations {forward_lean}`ι → Bool` negating the bit at $`i` and keeping the others. Flips
of any two bits commute.

## Main definitions

* {forward}`TauCeti.bitFlip` $`i`: the involution of {forward_lean}`ι → Bool` negating bit $`i`.

## Main results

* {forward}`TauCeti.bitFlip_symm`, {forward}`TauCeti.bitFlip_mul_self`: {forward}`TauCeti.bitFlip`
  $`i` is an involution.
* {forward}`TauCeti.commute_bitFlip`: flips of any two bits commute.
* {forward}`TauCeti.card_false_bitFlip_of_true`,
  {forward}`TauCeti.card_false_bitFlip_add_one_of_false`: flipping a bit changes the number of
  {name}`false` bits by one.
* {forward}`TauCeti.reflTransGen_of_forall_bitFlip`: for finitely many bits, the one-bit flips
  connect any two configurations.
-/

public section

namespace TauCeti

variable {ι : Type*} [DecidableEq ι]

/-- The involution of the configurations {lean}`ι → Bool` negating bit {lean}`i` and keeping the
others. -/
def bitFlip (i : ι) : Equiv.Perm (ι → Bool) :=
  Function.Involutive.toPerm (fun x ↦ Function.update x i (!x i)) fun x ↦ by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]

/-- Applying {lean}`bitFlip i` updates the configuration at {lean}`i` by negation. -/
theorem bitFlip_apply (i : ι) (x : ι → Bool) : bitFlip i x = Function.update x i (!x i) :=
  (rfl)

/-- At {lean}`i`, {lean}`bitFlip i` negates the bit. -/
@[simp]
theorem bitFlip_apply_self (i : ι) (x : ι → Bool) : bitFlip i x i = !x i := by
  simp [bitFlip_apply]

/-- Away from {lean}`i`, {lean}`bitFlip i` leaves the bit unchanged. -/
@[simp]
theorem bitFlip_apply_of_ne {i j : ι} (h : j ≠ i) (x : ι → Bool) : bitFlip i x j = x j := by
  simp [bitFlip_apply, h]

/-- Flipping bit {lean}`i` twice returns the original configuration. -/
@[simp]
theorem bitFlip_bitFlip (i : ι) (x : ι → Bool) : bitFlip i (bitFlip i x) = x :=
  Function.Involutive.toPerm_involutive _ x

/-- {lean}`bitFlip i` is its own inverse. -/
@[simp]
theorem bitFlip_symm (i : ι) : (bitFlip i).symm = bitFlip i :=
  Function.Involutive.toPerm_symm _

/-- {lean}`bitFlip i` squares to the identity permutation. -/
@[simp]
theorem bitFlip_mul_self (i : ι) : bitFlip i * bitFlip i = 1 :=
  Equiv.ext (bitFlip_bitFlip i)

/-- Flips of any two bits commute. -/
theorem commute_bitFlip (i j : ι) : Commute (bitFlip i) (bitFlip j) := by
  refine Equiv.ext fun x ↦ funext fun k ↦ ?_
  simp only [Equiv.Perm.mul_apply]
  by_cases hki : k = i <;> by_cases hkj : k = j
  · subst hki hkj
    simp
  · subst hki
    simp [hkj]
  · subst hkj
    simp [hki]
  · simp [hki, hkj]

open Finset in
/-- Flipping bit {lean}`i` increases the number of {name}`false` bits by one when
{lean}`x i = true`. -/
theorem card_false_bitFlip_of_true [Fintype ι] (i : ι) {x : ι → Bool} (hx : x i = true) :
    #{j | bitFlip i x j = false} = #{j | x j = false} + 1 := by
  have hmem : i ∉ filter (fun j ↦ x j = false) univ := by simp [hx]
  have hset : filter (fun j ↦ bitFlip i x j = false) univ =
      insert i (filter (fun j ↦ x j = false) univ) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [hx]
    · simp [hj]
  rw [hset, card_insert_of_notMem hmem]

open Finset in
/-- Flipping bit {lean}`i` decreases the number of {name}`false` bits by one when
{lean}`x i = false`. -/
theorem card_false_bitFlip_add_one_of_false [Fintype ι] (i : ι) {x : ι → Bool}
    (hx : x i = false) :
    #{j | bitFlip i x j = false} + 1 = #{j | x j = false} := by
  simpa using (card_false_bitFlip_of_true i (x := bitFlip i x) (by simp [hx])).symm

/-- *The one-bit flips connect the configurations.* For finitely many bits, if a relation {lean}`r`
relates every configuration to each of its one-bit flips, then any two configurations are related
by the reflexive transitive closure of {lean}`r`: the hypercube on {lean}`ι → Bool` is connected. -/
theorem reflTransGen_of_forall_bitFlip [Finite ι] {r : (ι → Bool) → (ι → Bool) → Prop}
    (h : ∀ x i, r x (bitFlip i x)) (x y : ι → Bool) : Relation.ReflTransGen r x y := by
  cases nonempty_fintype ι
  -- Copy the bits of `y` into `x` on a growing set `S` of coordinates.
  suffices ∀ S : Finset ι, Relation.ReflTransGen r x fun i ↦ if i ∈ S then y i else x i by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using Relation.ReflTransGen.refl
  | insert a S ha ih =>
    by_cases hxy : x a = y a
    · convert ih using 2 with i
      by_cases hi : i = a
      · subst hi
        simp [ha, hxy]
      · simp [hi]
    · have hya : y a = !x a := by
        revert hxy
        cases x a <;> cases y a <;> simp
      refine ih.tail ?_
      convert h _ a using 1
      ext i
      by_cases hi : i = a
      · subst hi
        simp [ha, hya]
      · simp [hi]

end TauCeti
