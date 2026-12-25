/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Cover
import scripts.DocRoles

set_option doc.verso true

/-!
# The covering relation of an arbitrary relation

Mathlib's covering relation {name}`CovBy` ($`u \lessdot v`) needs an order instance. A relation $`r`
on a type with no order instance, such as the relation read off a code of an order, has the same
notion: reading $`r` as a non-strict order, {forward_lean (ns := TauCeti.RelCovBy)}`RelCovBy r u v`
says that $`u < v` and that no $`w` satisfies $`u < w < v`, where $`a < b` means $`r(a, b)` and not
$`r(b, a)`. For the order of a preorder it is {name}`CovBy`
({forward}`TauCeti.relCovBy_le_iff_covBy`).

## Main definitions

* {forward_lean}`TauCeti.RelCovBy r u v`: $`v` covers $`u` for the relation $`r` read as a
  non-strict order.

## Main results

* {forward}`TauCeti.RelCovBy.rel`, {forward}`TauCeti.RelCovBy.not_rel`,
  {forward}`TauCeti.RelCovBy.ne`: if $`v` covers $`u`, then $`r(u, v)`, not $`r(v, u)`, and
  $`u \ne v`.
* {forward}`TauCeti.relCovBy_le_iff_covBy`: for the order of a preorder,
  {forward (full := TauCeti.RelCovBy)}`RelCovBy` is {name}`CovBy`.
* {forward}`TauCeti.relCovBy_comap_equiv`: {forward (full := TauCeti.RelCovBy)}`RelCovBy` is
  unchanged by relabelling along an equivalence.
-/

public section

namespace TauCeti

variable {V : Type*}

/-- In a relation {lean}`r` read as a non-strict order, {lean}`u` *is covered by* {lean}`v`
(Mathlib's {name}`CovBy`, $`u \lessdot v`, for the relation {lean}`r`): $`u < v`, and no $`w`
satisfies $`u < w < v`, where $`a < b` means $`r(a, b)` and not $`r(b, a)`. -/
def RelCovBy (r : V → V → Prop) (u v : V) : Prop :=
  (r u v ∧ ¬ r v u) ∧ ∀ w, ¬ ((r u w ∧ ¬ r w u) ∧ (r w v ∧ ¬ r v w))

/-- Unfolding lemma for {name}`RelCovBy`. -/
theorem relCovBy_iff {r : V → V → Prop} {u v : V} :
    RelCovBy r u v ↔ (r u v ∧ ¬ r v u) ∧ ∀ w, ¬ ((r u w ∧ ¬ r w u) ∧ (r w v ∧ ¬ r v w)) :=
  Iff.rfl

/-- If {lean}`v` covers {lean}`u` for {lean}`r`, then {lean}`r u v`. -/
theorem RelCovBy.rel {r : V → V → Prop} {u v : V} (h : RelCovBy r u v) : r u v :=
  h.1.1

/-- If {lean}`v` covers {lean}`u` for {lean}`r`, then not {lean}`r v u`. -/
theorem RelCovBy.not_rel {r : V → V → Prop} {u v : V} (h : RelCovBy r u v) : ¬ r v u :=
  h.1.2

/-- If {lean}`v` covers {lean}`u` for {lean}`r`, then $`u \ne v`. -/
theorem RelCovBy.ne {r : V → V → Prop} {u v : V} (h : RelCovBy r u v) : u ≠ v := by
  rintro rfl
  exact h.not_rel h.rel

/-- {name}`RelCovBy` is unchanged by relabelling along an equivalence: {lean}`u` is covered by
{lean}`v` for the relation {lean}`r` pulled back along {lean}`e` exactly when {lean}`e u` is covered
by {lean}`e v` for {lean}`r`. -/
theorem relCovBy_comap_equiv {W : Type*} (e : V ≃ W) {r : W → W → Prop} {u v : V} :
    RelCovBy (fun a b => r (e a) (e b)) u v ↔ RelCovBy r (e u) (e v) := by
  simp only [relCovBy_iff]
  exact and_congr Iff.rfl (e.forall_congr fun _ => Iff.rfl)

/-- For the order of a preorder, {name}`RelCovBy` is Mathlib's {name}`CovBy`. -/
@[simp]
theorem relCovBy_le_iff_covBy {α : Type*} [Preorder α] {u v : α} :
    RelCovBy (· ≤ ·) u v ↔ u ⋖ v := by
  simp only [relCovBy_iff, ← lt_iff_le_not_ge, CovBy, not_and]

end TauCeti
