/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Order.Directed
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic facts about submonoid classes

An element outside any {name}`OneMemClass` subset differs from $`1`; additively, an element outside
any {name}`ZeroMemClass` subset (such as an additive submonoid, subgroup, ideal, or submodule) is
nonzero.

If elements of a submonoid $`P` can be moved past $`z` to the right, then powers of $`z \cdot w`
with $`w \in P` factor as $`z^n` times an element of $`P`.

## Main results

* {forward}`TauCeti.ne_one_of_notMem` and {forward}`TauCeti.ne_zero_of_notMem`:
  $`x \notin s \to x \ne 1` and $`x \notin s \to x \ne 0`.
* {forward}`TauCeti.exists_mul_pow_eq_pow_mul_of_mem`: if $`P \cdot z \subseteq z \cdot P` and
  $`w \in P`, then $`(z \cdot w)^n = z^n \cdot v` for some $`v \in P`.
* {forward}`TauCeti.directed_dvd_coe`: in a commutative monoid, the elements of a submonoid are
  directed for divisibility.
-/

public section

namespace TauCeti

/-- An element outside a subset containing $`1` is not $`1`. -/
@[to_additive /-- An element outside a subset containing $`0` is nonzero. -/]
theorem ne_one_of_notMem {S M : Type*} [One M] [SetLike S M] [OneMemClass S M] {s : S} {x : M}
    (hx : x ∉ s) : x ≠ 1 :=
  (ne_of_mem_of_not_mem (one_mem s) hx).symm

/-- If every element $`a \in P` satisfies $`a \cdot z = z \cdot b` for some $`b \in P`, then for
every $`w \in P` and $`n : \mathbb{N}`, the power $`(z \cdot w)^n` equals $`z^n \cdot v` for some
$`v \in P`. -/
theorem exists_mul_pow_eq_pow_mul_of_mem {M S : Type*} [Monoid M] [SetLike S M]
    [SubmonoidClass S M] {P : S} {z w : M}
    (hz : ∀ a ∈ P, ∃ b ∈ P, a * z = z * b) (hw : w ∈ P) (n : ℕ) :
    ∃ v ∈ P, (z * w) ^ n = z ^ n * v := by
  induction n with
  | zero => exact ⟨1, one_mem _, by simp⟩
  | succ n ih =>
    obtain ⟨v, hv, he⟩ := ih
    obtain ⟨b, hb, hf⟩ := hz v hv
    refine ⟨b * w, mul_mem hb hw, ?_⟩
    calc
      (z * w) ^ (n + 1) = z ^ n * (v * z) * w := by rw [pow_succ, he]; simp [mul_assoc]
      _ = z ^ (n + 1) * (b * w) := by rw [hf, pow_succ]; simp [mul_assoc]

/-- In a commutative monoid, the elements of a submonoid form a directed family for divisibility:
any two of them divide their product. -/
theorem directed_dvd_coe {M S : Type*} [CommMonoid M] [SetLike S M] [SubmonoidClass S M]
    (P : S) : Directed (· ∣ ·) ((↑) : P → M) :=
  fun a b ↦ ⟨a * b, dvd_mul_right (a : M) b, dvd_mul_left (b : M) a⟩

end TauCeti

end
