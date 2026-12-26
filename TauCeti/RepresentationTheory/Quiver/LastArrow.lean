/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.SetTheory.Cardinal.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# The last arrow of a path

A path $`i \to b` in a quiver is either trivial, which forces $`i = b`, or a path $`i \to a`
followed by a last arrow $`a \longrightarrow b`. This file records that dichotomy as an equivalence
and reads off the resulting recursion for the number of paths out of a fixed vertex. That recursion
is the combinatorial input to evaluating the Euler form of a finite quiver against a path-count
vector, in {module -checked}`TauCeti.RepresentationTheory.Quiver.EulerForm`.

## Main definitions

* {forward}`TauCeti.pathLastArrowEquiv`: the last-arrow decomposition
  {forward_lean (ns := TauCeti)}`∀ {V : Type} [Quiver V] (i b : V), Nonempty (Quiver.Path i b ≃ PLift (i = b) ⊕ Σ a, Quiver.Path i a × (a ⟶ b))`.

## Main results

* {forward}`TauCeti.card_path_eq_ite_add_sum_lastArrow`: the path count $`\#(i \to b)` equals
  $`\sum_a \#(i \to a) \cdot \#(a \longrightarrow b)`, plus $`1` when $`i = b` for the trivial path.

## Implementation notes

The equivalence is the constructor dichotomy of {name}`Quiver.Path`: {name}`Quiver.Path.nil` is the
left summand and {name}`Quiver.Path.cons` the right one, so both directions are definitional
matches. The proposition $`i = b` is wrapped in {name}`PLift` only to make the summand a type, so
that {name}`Nat.card` applies. The {tactic}`simp` lemmas {forward}`TauCeti.pathLastArrowEquiv_nil`,
{forward}`TauCeti.pathLastArrowEquiv_cons`, {forward}`TauCeti.pathLastArrowEquiv_symm_inl` and
{forward}`TauCeti.pathLastArrowEquiv_symm_inr` record those matches on both summands, so consumers
compute with the equivalence without unfolding it. Their proofs are written {lean}`(rfl)` rather
than {name}`rfl`: the parenthesised form keeps the proof opaque to the module system, so the
equivalence itself need not be {attr}`@[expose]`d.

The dual decomposition, by the _first_ arrow of a path, is not available in this form: the recursion
of {name}`Quiver.Path` is on the target vertex, so the first arrow is not visible to a match. It is
built instead by an explicit recursion over the path, in
{module -checked}`TauCeti.RepresentationTheory.Quiver.FirstArrow`.
-/

public section

namespace TauCeti

universe u v

variable {V : Type u} [Quiver.{v} V]

/-- *The last-arrow decomposition of a path.* A path $`i \to b` is either trivial, and then
$`i = b`, or a path $`i \to a` followed by a last arrow $`a \longrightarrow b`, uniquely so. -/
def pathLastArrowEquiv (i b : V) :
    Quiver.Path i b ≃ (PLift (i = b) ⊕ Σ a : V, Quiver.Path i a × (a ⟶ b)) where
  toFun p := match b, p with
    | _, .nil => Sum.inl ⟨rfl⟩
    | _, .cons q e => Sum.inr ⟨_, q, e⟩
  invFun x := match x with
    | Sum.inl ⟨rfl⟩ => Quiver.Path.nil
    | Sum.inr ⟨_, q, e⟩ => q.cons e
  left_inv p := by cases p <;> rfl
  right_inv := by rintro (⟨⟨rfl⟩⟩ | ⟨a, p, e⟩) <;> rfl

/-- The trivial path is the left summand of the last-arrow decomposition. -/
@[simp]
theorem pathLastArrowEquiv_nil (i : V) :
    pathLastArrowEquiv i i Quiver.Path.nil = Sum.inl ⟨rfl⟩ :=
  (rfl)

/-- A path with a last arrow is the right summand of the last-arrow decomposition. -/
@[simp]
theorem pathLastArrowEquiv_cons {i a b : V} (p : Quiver.Path i a) (e : a ⟶ b) :
    pathLastArrowEquiv i b (p.cons e) = Sum.inr ⟨a, p, e⟩ :=
  (rfl)

/-- The left summand of the last-arrow decomposition recomposes to the trivial path. -/
@[simp]
theorem pathLastArrowEquiv_symm_inl (i : V) :
    (pathLastArrowEquiv i i).symm (Sum.inl ⟨rfl⟩) = Quiver.Path.nil :=
  (rfl)

/-- The right summand of the last-arrow decomposition recomposes by appending the last arrow. -/
@[simp]
theorem pathLastArrowEquiv_symm_inr {i b : V} (a : V) (p : Quiver.Path i a) (e : a ⟶ b) :
    (pathLastArrowEquiv i b).symm (Sum.inr ⟨a, p, e⟩) = p.cons e :=
  (rfl)

/-- *The last-arrow recursion for path counts.* The paths $`i \to b` are the trivial one, present
exactly when $`i = b`, together with a path $`i \to a` and an arrow $`a \longrightarrow b`. Only the
paths $`i \to b` need to be finite. A single factor $`\#(i \to a)` or $`\#(a \longrightarrow b)` may
then be the junk value $`0` of an infinite type, but each summand
$`\#(i \to a) \cdot \#(a \longrightarrow b)` is still an honest count: if either type is nonempty,
the other one injects into the paths $`i \to b`, so an infinite factor only occurs alongside an
empty one.

This is the mirror image of
{name (scope := "TauCeti.RepresentationTheory.Quiver.FirstArrow")}`TauCeti.card_path_eq_ite_add_sum_firstArrow`.
-/
theorem card_path_eq_ite_add_sum_lastArrow [DecidableEq V] [Fintype V] (i b : V)
    [Finite (Quiver.Path i b)] :
    Nat.card (Quiver.Path i b)
      = (if i = b then 1 else 0)
        + ∑ a : V, Nat.card (Quiver.Path i a) * Nat.card (a ⟶ b) := by
  have : Finite (Σ a : V, Quiver.Path i a × (a ⟶ b)) :=
    .of_injective _ ((pathLastArrowEquiv i b).symm.injective.comp Sum.inr_injective)
  have (a : V) : Finite (Quiver.Path i a × (a ⟶ b)) :=
    .of_injective (Sigma.mk (β := fun a ↦ Quiver.Path i a × (a ⟶ b)) a) sigma_mk_injective
  rw [Nat.card_congr (pathLastArrowEquiv i b), Nat.card_sum, Nat.card_sigma]
  split_ifs with h <;> simp [h]

end TauCeti
