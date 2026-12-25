/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.Identity
public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# The double cosets of a point stabilizer in a symmetric group

Let $`\alpha` be a type with at least two elements and let $`x_0 : \alpha`. The stabilizer of $`x_0`
in {forward_lean}`Equiv.Perm α` has exactly two double cosets: a permutation either fixes $`x_0` or
does not, and each of the two possibilities is a single class. Fixing $`x_0` is membership in the
stabilizer, so that case is the identity double coset; and if $`\sigma` and $`\tau` both move $`x_0`
then the transposition of $`\sigma x_0` and $`\tau x_0` fixes $`x_0` and carries the one onto the
other.

## Main statements

* {forward}`TauCeti.doubleCoset_rel_stabilizer_of_ne_of_ne`: the permutations moving $`x_0` form a
  single double coset.
* {forward}`TauCeti.doubleCosetMk_stabilizer_eq_one_iff`: a double coset of the stabilizer of $`x_0`
  is the identity one exactly when its permutations fix $`x_0`.
* {forward}`TauCeti.card_doubleCosetQuotient_stabilizer`: a point stabilizer of a nontrivial
  $`\alpha` has exactly two double cosets in {forward_lean}`Equiv.Perm α`.

## Implementation notes

{forward}`TauCeti.doubleCoset_rel_stabilizer_of_ne_of_ne` is stated on the relation
{name}`DoubleCoset.setoid` and transported to the quotient with {name}`Quotient.sound'`, because
{name}`DoubleCoset.Quotient` is a plain definition that {tactic}`rw` will not see through.

The count is proved by hand rather than through
{name (scope := "TauCeti.GroupTheory.DoubleCoset.Orbits")}`TauCeti.doubleCosetEquivOrbitQuotient`,
which reads the same two classes as the two orbits of {forward_lean}`Equiv.Perm α` on ordered pairs
of points: the transposition exhibiting the second class is shorter than the transport.
-/

public section

open MulAction

namespace TauCeti

variable {α : Type*} (x₀ : α)

/-- *The permutations moving {lean}`x₀` form a single double coset.* If {lean}`σ` and {lean}`τ` both
move {lean}`x₀` then the transposition of {lean}`σ x₀` and {lean}`τ x₀` fixes {lean}`x₀` and carries
the one onto the other. -/
theorem doubleCoset_rel_stabilizer_of_ne_of_ne {σ τ : Equiv.Perm α} (hσ : σ x₀ ≠ x₀)
    (hτ : τ x₀ ≠ x₀) :
    DoubleCoset.setoid (↑(stabilizer (Equiv.Perm α) x₀)) (↑(stabilizer (Equiv.Perm α) x₀)) σ τ :=
    by
  classical
  have hax₀ : Equiv.swap (σ x₀) (τ x₀) x₀ = x₀ :=
    Equiv.swap_apply_of_ne_of_ne (Ne.symm hσ) (Ne.symm hτ)
  rw [DoubleCoset.rel_iff]
  refine ⟨Equiv.swap (σ x₀) (τ x₀), mem_stabilizer_iff.mpr hax₀,
    σ⁻¹ * (Equiv.swap (σ x₀) (τ x₀))⁻¹ * τ, mem_stabilizer_iff.mpr ?_, by group⟩
  simp

/-- A double coset of the stabilizer of {lean}`x₀` is the identity one exactly when its permutations
fix {lean}`x₀`. This is {name}`TauCeti.doubleCosetMk_eq_mk_one_iff_mem` for the stabilizer, whose
membership condition is fixing {lean}`x₀`.

Not a {tactic}`simp` lemma: {name}`TauCeti.doubleCosetMk_eq_mk_one_iff_mem` and
{name}`MulAction.mem_stabilizer_iff` are both {tactic}`simp` lemmas and between them already rewrite
this left-hand side to this right-hand side, so tagging this specialisation fails the
{name (full := Batteries.Linter.simpNF)}`simpNF` linter with "simp can prove this". -/
theorem doubleCosetMk_stabilizer_eq_one_iff {σ : Equiv.Perm α} :
    DoubleCoset.mk (stabilizer (Equiv.Perm α) x₀) (stabilizer (Equiv.Perm α) x₀) σ =
        DoubleCoset.mk (stabilizer (Equiv.Perm α) x₀) (stabilizer (Equiv.Perm α) x₀) 1 ↔
      σ x₀ = x₀ :=
  (doubleCosetMk_eq_mk_one_iff_mem _ σ).trans mem_stabilizer_iff

/-- *A point stabilizer has exactly two double cosets.* The identity double coset is the stabilizer
itself, and every permutation moving {lean}`x₀` lies in the other one; a nontrivial {lean}`α`
supplies such a permutation. -/
theorem card_doubleCosetQuotient_stabilizer [Nontrivial α] :
    Nat.card (DoubleCoset.Quotient (↑(stabilizer (Equiv.Perm α) x₀))
      (↑(stabilizer (Equiv.Perm α) x₀) : Set (Equiv.Perm α))) = 2 := by
  classical
  obtain ⟨y, hy⟩ := exists_ne x₀
  have hswap : Equiv.swap x₀ y x₀ ≠ x₀ := by
    rw [Equiv.swap_apply_left]
    exact hy
  rw [Nat.card_eq_two_iff' (DoubleCoset.mk _ _ 1)]
  refine ⟨DoubleCoset.mk _ _ (Equiv.swap x₀ y),
    fun h => hswap ((doubleCosetMk_stabilizer_eq_one_iff x₀).mp h), fun q hq => ?_⟩
  induction q using Quotient.inductionOn with
  | h σ =>
    exact Quotient.sound' (doubleCoset_rel_stabilizer_of_ne_of_ne x₀
      (fun h => hq ((doubleCosetMk_stabilizer_eq_one_iff x₀).mpr h)) hswap)

end TauCeti
