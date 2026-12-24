/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Logic.Relation
import scripts.DocRoles

set_option doc.verso true

/-!
# Steps by a set of moves

A set $`M` of integer vectors $`m : \iota \to \mathbb{Z}` acts on $`\mathbb{N}^{\iota}` by steps
$`x \mapsto x \pm m`: $`y` arises from $`x` by one step of $`M` if $`y = x + m` or $`x = y + m`
coordinatewise for some $`m \in M`. The relation uses no matrix and no polynomial. Markov bases of
an integer matrix ({module -checked}`TauCeti.Combinatorics.VectorPartition.MarkovBasis`) and the
binomials of moves ({module -checked}`TauCeti.RingTheory.MvPolynomial.Binomial.Move`) both use it.

## Main definitions

* {forward_lean}`Set.IsMoveStep M x y`: $`y = x + m` or $`x = y + m` coordinatewise for some
  $`m \in M`, the symmetric closure {name}`Relation.SymmGen` of the steps $`y = x + m`.

## Main statements

* {forward}`Set.isMoveStep_iff`: the unfolded form of {forward}`Set.IsMoveStep`.
* {forward}`Set.IsMoveStep.symm`: the relation {forward_lean}`Set.IsMoveStep M` is symmetric.
* {forward}`Set.IsMoveStep.add_right`: adding $`w` to both ends of a step of $`M` gives a step of
  $`M`.

## References

* Diaconis and Sturmfels (1998), for the fundamental theorem of Markov bases.
-/

public section

variable {ι : Type*}

namespace Set

/-- {lean}`y` arises from {lean}`x` by adding or subtracting one vector of {lean}`M`: the symmetric
closure of the relation "$`y = x + m` coordinatewise for some $`m \in M`". -/
def IsMoveStep (M : Set (ι → ℤ)) (x y : ι → ℕ) : Prop :=
  Relation.SymmGen (fun u v : ι → ℕ => ∃ m ∈ M, ∀ j, (v j : ℤ) = u j + m j) x y

variable {M : Set (ι → ℤ)} {x y : ι → ℕ}

/-- {lean}`y` arises from {lean}`x` by one step of {lean}`M` exactly when some $`m \in M` has
$`y = x + m` or $`x = y + m` coordinatewise. -/
theorem isMoveStep_iff :
    M.IsMoveStep x y ↔ ∃ m ∈ M, (∀ j, (y j : ℤ) = x j + m j) ∨ ∀ j, (x j : ℤ) = y j + m j := by
  simp only [IsMoveStep, Relation.SymmGen, and_or_left, exists_or]

/-- The relation {lean}`M.IsMoveStep` is symmetric. -/
@[symm]
theorem IsMoveStep.symm (h : M.IsMoveStep x y) : M.IsMoveStep y x :=
  Relation.SymmGen.symm h

/-- Adding the same vector {lean}`w` to both ends of a step of {lean}`M` gives a step of {lean}`M`.
-/
theorem IsMoveStep.add_right (h : M.IsMoveStep x y) (w : ι → ℕ) :
    M.IsMoveStep (x + w) (y + w) := by
  obtain ⟨m, hm, h⟩ := isMoveStep_iff.1 h
  refine isMoveStep_iff.2 ⟨m, hm, h.imp (fun h j => ?_) fun h j => ?_⟩ <;>
    rw [Pi.add_apply, Pi.add_apply, Nat.cast_add, Nat.cast_add, h j, add_right_comm]

end Set
