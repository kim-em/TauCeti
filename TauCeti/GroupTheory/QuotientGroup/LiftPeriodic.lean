/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coset.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Functions on a coset space induced by periodic functions

A function $`g` on a group $`G` that is invariant under right multiplication by a subgroup $`s`,
$`g(a \cdot v) = g(a)` for $`v \in s`, is constant on the left cosets of $`s`, so it descends to a
function {forward}`QuotientGroup.liftPeriodic` applied to $`s`, $`g` and $`hg` on $`G / s`. In
additive notation this descends an $`s`-periodic function, for example a function on a real vector
space that is periodic for a lattice, to the quotient torus. Mathlib's
{name (scope := "Mathlib.GroupTheory.QuotientGroup.Defs")}`QuotientGroup.lift` descends only
homomorphisms, and its {name (scope := "Mathlib.Algebra.Ring.Periodic")}`Function.Periodic.lift`
only functions periodic for $`\operatorname{zmultiples}(c)`.

## Main results

* {forward}`QuotientGroup.liftPeriodic`, {forward}`QuotientAddGroup.liftPeriodic`: the induced
  function.
* {forward}`QuotientGroup.liftPeriodic_mk`: its value on the coset of $`a` is $`g(a)`.
* {forward}`QuotientGroup.eq_liftPeriodic_iff`: it is the only function on $`G / s` whose composite
  with the quotient map is $`g`.
-/

public section

namespace QuotientGroup

variable {G α : Type*} [Group G] (s : Subgroup G)

/-- The function on $`G / s` induced by a function {lean}`g` on {lean}`G` that is invariant under
right multiplication by {lean}`s`. -/
@[to_additive /-- The function on $`G / s` induced by an {lean}`s`-periodic function {lean}`g` on
{lean}`G`. -/]
def liftPeriodic (g : G → α) (hg : ∀ a, ∀ v ∈ s, g (a * v) = g a) : G ⧸ s → α :=
  fun x ↦ Quotient.liftOn' x g fun a b h ↦ by
    rw [← mul_inv_cancel_left a b]
    exact (hg a _ (leftRel_apply.1 h)).symm

/-- The function induced by {lean}`g` takes the value {lean}`g a` on the coset of {lean}`a`. -/
@[to_additive (attr := simp) /-- The function induced by an {lean}`s`-periodic {lean}`g` takes the
value {lean}`g a` on the coset of {lean}`a`. -/]
theorem liftPeriodic_mk (g : G → α) (hg : ∀ a, ∀ v ∈ s, g (a * v) = g a) (a : G) :
    liftPeriodic s g hg a = g a := by
  unfold liftPeriodic
  rfl

/-- The function induced by {lean}`g`, composed with the quotient map, is {lean}`g`. -/
@[to_additive /-- The function induced by an {lean}`s`-periodic {lean}`g`, composed with the
quotient map, is {lean}`g`. -/]
theorem liftPeriodic_comp_mk (g : G → α) (hg : ∀ a, ∀ v ∈ s, g (a * v) = g a) :
    liftPeriodic s g hg ∘ ((↑) : G → G ⧸ s) = g :=
  funext (liftPeriodic_mk s g hg)

/-- A function on $`G / s` is the function induced by {lean}`g` exactly when its composite with the
quotient map is {lean}`g`. -/
@[to_additive /-- A function on $`G / s` is the function induced by an {lean}`s`-periodic {lean}`g`
exactly when its composite with the quotient map is {lean}`g`. -/]
theorem eq_liftPeriodic_iff {g : G → α} (hg : ∀ a, ∀ v ∈ s, g (a * v) = g a) {F : G ⧸ s → α} :
    F = liftPeriodic s g hg ↔ F ∘ ((↑) : G → G ⧸ s) = g := by
  refine ⟨fun h ↦ h ▸ liftPeriodic_comp_mk s g hg, fun h ↦ funext fun x ↦ ?_⟩
  induction x using QuotientGroup.induction_on with
  | H a => rw [liftPeriodic_mk, ← h, Function.comp_apply]

end QuotientGroup
