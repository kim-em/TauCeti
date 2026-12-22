/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Data.Finset.Lattice.Fold
import scripts.DocRoles

set_option doc.verso true

/-!
# Addition distributes over finite suprema in {forward_lean}`WithBot α`

In {forward_lean}`WithBot α`, for a linearly ordered $`\alpha` with monotone addition, adding an
element $`a` is a monotone map sending $`\bot` to $`\bot`, so it commutes with {name}`Finset.sup`,
the supremum of the empty family being $`\bot` on both sides. This is the distributivity of the
max-plus product over the max-plus sum, used to compute products of max-plus matrices.

Mathlib's {name (scope := "Mathlib.Algebra.Order.Group.Finset")}`Finset.sup_add` and
{name (scope := "Mathlib.Algebra.Order.Group.Finset")}`Finset.add_sup` state the same distributivity
in a canonically ordered additive monoid and for nonempty finite sets.

## Main results

* {forward}`WithBot.finset_sup_add`:
  {lean}`∀ {ι α : Type} [Add α] [LinearOrder α] (s : Finset ι) (f : ι → WithBot α) (a : WithBot α), s.sup f + a = s.sup fun i ↦ f i + a`.
* {forward}`WithBot.add_finset_sup`:
  {lean}`∀ {ι α : Type} [Add α] [LinearOrder α] (s : Finset ι) (f : ι → WithBot α) (a : WithBot α), a + s.sup f = s.sup fun i ↦ a + f i`.
-/

public section

namespace WithBot

variable {ι α : Type*} [Add α] [LinearOrder α]

/-- Adding an element on the right distributes over a finite supremum in {lean}`WithBot α`. -/
theorem finset_sup_add [AddRightMono α] (s : Finset ι) (f : ι → WithBot α) (a : WithBot α) :
    s.sup f + a = s.sup fun i ↦ f i + a :=
  Finset.apply_sup_eq_sup_comp_of_linearOrder (· + a) (fun _ _ h ↦ add_le_add_left h a)
    (bot_add a)

/-- Adding an element on the left distributes over a finite supremum in {lean}`WithBot α`. -/
theorem add_finset_sup [AddLeftMono α] (s : Finset ι) (f : ι → WithBot α) (a : WithBot α) :
    a + s.sup f = s.sup fun i ↦ a + f i :=
  Finset.apply_sup_eq_sup_comp_of_linearOrder (a + ·) (fun _ _ h ↦ add_le_add_right h a)
    (add_bot a)

end WithBot
