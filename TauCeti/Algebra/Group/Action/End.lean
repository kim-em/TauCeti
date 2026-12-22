/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.End
import scripts.DocRoles

set_option doc.verso true

/-!
# Actions of {name}`MulAut`: conjugation laws, coordinates of {name}`mulAutArrow` and the dual
action

A group $`G` acts on any type $`\alpha` with an action of $`\operatorname{MulAut}(G)` through the
inner automorphisms, $`s \mapsto \operatorname{MulAut.conj}(s) \bullet (-)`. This file records the
laws making this an action of $`G` in the form $`\operatorname{MulAut.conj}(s) \bullet a`, in which
Mathlib writes the conjugate $`sHs^{-1}` of a subgroup $`H`.

Mathlib's {name}`mulAutArrow` lets a group $`G` acting on $`A` act on $`A \to M` by multiplicative
automorphisms. This file also records that action's evaluation formula in plain coordinates,
supporting coordinate calculations in semidirect products built from {name}`mulAutArrow`,
particularly arbitrary-action permutation wreath products.

An action of a monoid $`\Gamma` by automorphisms of a monoid $`M` gives the dual action on the
homomorphisms $`M \to A` (as a {name}`MonoidHom`) to a commutative monoid.

## Main definitions

* {forward}`MonoidHom.dualAction`: the action on $`M \to A` (as a {name}`MonoidHom`) that is dual to
  an action on $`M`.

## Main results

* {forward}`TauCeti.conj_one_smul`, {forward}`TauCeti.conj_mul_smul`,
  {forward}`TauCeti.conj_inv_smul_smul`: conjugation is an action of $`G` on any type on which
  {name}`MulAut` of $`G` acts, for instance on the subgroups of $`G`.
* {forward}`TauCeti.mulAutArrow_apply_apply_eq_apply_inv_smul`:
  $`\operatorname{mulAutArrow}(g, f, a) = f(g^{-1} \cdot a)`.
* {forward}`TauCeti.arrowAction_smul_eq_comp`, {forward}`TauCeti.arrowAction_smul_apply`: under
  Mathlib's {name}`arrowAction`, $`g \cdot x = x \circ (g^{-1} \cdot \cdot)`, that is
  $`(g \cdot x) a = x (g^{-1} \cdot a)`.
-/

public section

namespace MonoidHom

variable {Γ M : Type*} [Monoid Γ] [MulOneClass M]

/-- The action of a monoid {lean}`Γ` on the homomorphisms {lean}`M →* A` that is dual to an action
by automorphisms on {lean}`M`: the element $`\gamma` sends $`\chi` to
$`m \mapsto \chi (\gamma^{-1} \cdot m)`, where $`\gamma^{-1} \cdot` is the inverse of the
automorphism $`\gamma \cdot`. -/
def dualAction (β : Γ →* MulAut M) (A : Type*) [CommMonoid A] : Γ →* MulAut (M →* A) where
  toFun γ := (β γ).monoidHomCongrLeft
  map_one' := by ext χ m; simp [MulAut.one_def]
  map_mul' γ δ := by ext χ m; simp [MulAut.mul_def]

@[simp]
theorem dualAction_apply (β : Γ →* MulAut M) {A : Type*} [CommMonoid A] (γ : Γ) (χ : M →* A)
    (m : M) : β.dualAction A γ χ m = χ ((β γ).symm m) := by
  simp [dualAction]

/-- The dual of the trivial action is trivial. -/
@[simp]
theorem dualAction_one (A : Type*) [CommMonoid A] : (1 : Γ →* MulAut M).dualAction A = 1 := by
  ext γ χ m
  simp [MulAut.one_def]

end MonoidHom

namespace TauCeti

section Conj

variable {G α : Type*} [Group G] [MulAction (MulAut G) α]

/-- Conjugating by $`1` acts trivially, for instance on the subgroups of {lean}`G`. -/
theorem conj_one_smul (a : α) : MulAut.conj (1 : G) • a = a := by
  simp

/-- Conjugating by $`s \cdot t` is conjugating by {lean}`t` and then by {lean}`s`, for instance on
the subgroups of {lean}`G`. -/
theorem conj_mul_smul (s t : G) (a : α) :
    MulAut.conj (s * t) • a = MulAut.conj s • (MulAut.conj t • a) := by
  rw [map_mul, mul_smul]

/-- Conjugating by $`s^{-1}` undoes conjugating by {lean}`s`, for instance on the subgroups of
{lean}`G`. -/
theorem conj_inv_smul_smul (s : G) (a : α) : MulAut.conj s⁻¹ • (MulAut.conj s • a) = a := by
  rw [map_inv, inv_smul_smul]

end Conj

section ArrowAction

variable {G A B : Type*} [Group G] [MulAction G A]

/-- Under {name}`arrowAction`, a group acts on $`A \to B` by reindexing:
$`g \cdot x = x \circ (g^{-1} \cdot \cdot)`. -/
-- This is the defining equation of `arrowAction`. Mathlib's simps lemma `arrowAction_smul` is
-- stated with a bare `SMul.smul` and does not rewrite `g • x`.
theorem arrowAction_smul_eq_comp (g : G) (x : A → B) :
    letI := arrowAction (G := G) (A := A) (B := B)
    g • x = x ∘ (g⁻¹ • ·) :=
  (rfl)

/-- Under {name}`arrowAction`, $`(g \cdot x) a = x (g^{-1} \cdot a)`. -/
theorem arrowAction_smul_apply (g : G) (x : A → B) (a : A) :
    letI := arrowAction (G := G) (A := A) (B := B)
    (g • x) a = x (g⁻¹ • a) :=
  (rfl)

end ArrowAction

variable {G M A : Type*} [Group G] [MulAction G A] [Monoid M]

/-- The automorphism $`\operatorname{mulAutArrow}(g)` of $`A \to M` evaluates coordinates through
$`g^{-1}`: {lean}`mulAutArrow g f a = f (g⁻¹ • a)`. -/
-- `mulAutArrow_apply_apply` leaves `(g • f) a` for the non-instance `arrowAction`; its
-- `arrowAction_smul` is stated with a bare `SMul.smul` and does not match, so the remaining
-- step is the defining equation of that action. The `high` priority makes `simp` use this
-- lemma before Mathlib's `mulAutArrow_apply_apply`, which has the same left-hand side.
@[simp high]
theorem mulAutArrow_apply_apply_eq_apply_inv_smul (g : G) (f : A → M) (a : A) :
    mulAutArrow g f a = f (g⁻¹ • a) := by
  rw [mulAutArrow_apply_apply]
  rfl

end TauCeti
