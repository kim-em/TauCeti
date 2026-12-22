/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.WithOne.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjoining an identity to a semigroup action

An action of a semigroup $`S` on $`X` extends to a monoid action of {forward_lean}`WithOne S`, the
adjoined identity acting trivially ({forward}`TauCeti.instMulActionWithOne`). A condition on the
parameter maps that holds for the identity map then holds for every element of
{forward_lean}`WithOne S` exactly when it holds for every element of $`S`
({forward}`TauCeti.forall_withOne_smul_iff`).
-/

public section

namespace TauCeti

variable {S X : Type*} [Semigroup S] [SemigroupAction S X]

/-- The monoid action of {lean}`WithOne S` extending a semigroup action of {lean}`S`, the adjoined
identity acting trivially. -/
instance instMulActionWithOne : MulAction (WithOne S) X where
  smul g x := WithOne.recOneCoe x (fun s ↦ s • x) g
  one_smul _ := rfl
  mul_smul g h x := by
    induction g using WithOne.cases_on with
    | one => rw [one_mul]; rfl
    | coe s =>
      induction h using WithOne.cases_on with
      | one => rw [mul_one]; rfl
      | coe t => rw [← WithOne.coe_mul]; exact SemigroupAction.mul_smul s t x

/-- A semigroup element acts through {lean}`WithOne S` as it acts on {lean}`X`. -/
@[simp]
theorem withOne_coe_smul (s : S) (x : X) : (s : WithOne S) • x = s • x :=
  (rfl)

/-- A condition on the parameter maps holds for every element of {lean}`WithOne S` exactly when it
holds for every element of {lean}`S`, provided it holds for the identity map. -/
theorem forall_withOne_smul_iff {P : (X → X) → Prop} (h₁ : P id) :
    (∀ g : WithOne S, P (g • ·)) ↔ ∀ s : S, P (s • ·) := by
  refine ⟨fun h s ↦ h s, fun h g ↦ ?_⟩
  induction g using WithOne.cases_on with
  | one =>
    have h : (fun x : X ↦ (1 : WithOne S) • x) = id := funext fun x ↦ one_smul (WithOne S) x
    exact h ▸ h₁
  | coe s => exact h s

end TauCeti
