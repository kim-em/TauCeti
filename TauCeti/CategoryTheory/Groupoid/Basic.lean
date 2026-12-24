/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.SetTheory.Cardinal.NatCard

import Mathlib.CategoryTheory.HomCongr
import scripts.DocRoles

set_option doc.verso true

/-!
# Counting arrows in a groupoid

In a groupoid, an arrow $`f : a \longrightarrow b` identifies the arrows $`a \longrightarrow b` with
the automorphisms of $`b`, by composing with the inverse of $`f`. So every hom-set of a groupoid is
empty or in bijection with an automorphism group of its target.

## Main results

* {forward}`CategoryTheory.Groupoid.natCard_hom_eq_natCard_aut`: if there is an arrow
  $`a \longrightarrow b`, there are as many arrows $`a \longrightarrow b` as automorphisms of $`b`.
* {forward}`CategoryTheory.Groupoid.finite_hom`: in a groupoid whose automorphism groups are finite,
  every hom-set is finite.
-/

public section

namespace CategoryTheory.Groupoid

variable {D : Type*} [Groupoid D]

/-- In a groupoid, an arrow $`f : a \longrightarrow b` puts the arrows $`a \longrightarrow b` in
bijection with the automorphisms of {lean}`b`, so they have the same cardinality. -/
theorem natCard_hom_eq_natCard_aut {a b : D} (f : a ⟶ b) : Nat.card (a ⟶ b) = Nat.card (Aut b) :=
  Nat.card_congr ((Aut.isoEquiv.trans (isoEquivHom b b)).trans
    ((asIso f).homCongr (.refl b)).symm).symm

/-- In a groupoid whose automorphism groups are finite, every hom-set is finite: it is empty or
in bijection with the automorphisms of its target. -/
instance finite_hom [∀ y : D, Finite (Aut y)] (a b : D) : Finite (a ⟶ b) := by
  rcases isEmpty_or_nonempty (a ⟶ b) with h | ⟨⟨f⟩⟩
  · infer_instance
  · exact Nat.finite_of_card_ne_zero (by rw [natCard_hom_eq_natCard_aut f]; exact Nat.card_pos.ne')

end CategoryTheory.Groupoid
