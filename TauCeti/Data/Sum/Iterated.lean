/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Sum
import scripts.DocRoles

set_option doc.verso true

/-!
# Iterated sums $`X \oplus Y \oplus \cdots \oplus Y`

The type {forward_lean}`TauCeti.IteratedSum X Y k` is $`X \oplus Y \oplus \cdots \oplus Y` with $`k`
summands $`Y`, nested to the left, so that
{forward_lean (ns := TauCeti.IteratedSum)}`IteratedSum X Y (k + 1)` unfolds to
{forward_lean (ns := TauCeti.IteratedSum)}`IteratedSum X Y k ⊕ Y`. Local moves on a Heegaard diagram
that add a fixed finite set of new intersection points, regions or basepoints, such as a connected
sum with $`S^1 \times S^2` or the addition of a basepoint, take a type $`X` of such data to
$`X \oplus Y`; the $`k`-fold iterate of the move takes it to
{forward_lean (ns := TauCeti.IteratedSum)}`IteratedSum X Y k`.

## Main definitions

* {forward}`TauCeti.IteratedSum`: the type $`X \oplus Y \oplus \cdots \oplus Y` with $`k` summands
  $`Y`.
* {forward}`TauCeti.IteratedSum.inl`: the inclusion of $`X` as its first summand.

## Main results

* {forward}`TauCeti.IteratedSum.card_iteratedSum`: it has
  $`\operatorname{card} X + k \cdot \operatorname{card} Y` elements.
-/

public section

namespace TauCeti

universe u

/-- The type $`X \oplus Y \oplus \cdots \oplus Y` with $`k` summands {lean}`Y`, nested to the left.

Its body is exposed so that {forward_lean}`IteratedSum X Y (k + 1)` unfolds to
{forward_lean}`IteratedSum X Y k ⊕ Y`, as the types of iterated local moves on Heegaard diagrams
require. -/
@[expose] def IteratedSum (X : Type u) (Y : Type) : ℕ → Type u
  | 0 => X
  | k + 1 => IteratedSum X Y k ⊕ Y

namespace IteratedSum

variable {X : Type u} {Y : Type}

instance instFintype [Fintype X] [Fintype Y] : ∀ k, Fintype (IteratedSum X Y k)
  | 0 => inferInstanceAs (Fintype X)
  | k + 1 => @instFintypeSum _ _ (instFintype k) _

instance instDecidableEq [DecidableEq X] [DecidableEq Y] : ∀ k, DecidableEq (IteratedSum X Y k)
  | 0 => inferInstanceAs (DecidableEq X)
  | k + 1 => @instDecidableEqSum _ _ (instDecidableEq k) _

/-- The inclusion of {lean}`X` as the first summand of $`X \oplus Y \oplus \cdots \oplus Y`. -/
def inl (x : X) : ∀ k, IteratedSum X Y k
  | 0 => x
  | k + 1 => Sum.inl (inl x k)

@[simp]
theorem inl_zero (x : X) : (inl x 0 : IteratedSum X Y 0) = x :=
  (rfl)

@[simp]
theorem inl_succ (x : X) (k : ℕ) :
    (inl x (k + 1) : IteratedSum X Y (k + 1)) = Sum.inl (inl x k) :=
  (rfl)

/-- $`X \oplus Y \oplus \cdots \oplus Y` with {lean}`k` summands {lean}`Y` has
$`\operatorname{card} X + k \cdot \operatorname{card} Y` elements. -/
@[simp]
theorem card_iteratedSum [Fintype X] [Fintype Y] :
    ∀ k, Fintype.card (IteratedSum X Y k) = Fintype.card X + k * Fintype.card Y
  -- The `Fintype` instances are defined by the same recursion as `IteratedSum`, so the cardinality
  -- unfolds definitionally to that of `X` and of the sum `IteratedSum X Y k ⊕ Y`.
  | 0 => by
    rw [show Fintype.card (IteratedSum X Y 0) = Fintype.card X from rfl, Nat.zero_mul,
      Nat.add_zero]
  | k + 1 => by
    rw [show Fintype.card (IteratedSum X Y (k + 1)) = Fintype.card (IteratedSum X Y k ⊕ Y) from rfl,
      Fintype.card_sum, card_iteratedSum k, Nat.succ_mul, Nat.add_assoc]

end IteratedSum

end TauCeti
