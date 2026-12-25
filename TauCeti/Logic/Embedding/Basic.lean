/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Embedding.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Congruence equivalences on subtypes of injective functions

Transferring an injective function $`f : \alpha_1 \to \beta_1` along equivalences
$`e_1 : \alpha_1 \simeq \alpha_2` and $`e_2 : \beta_1 \simeq \beta_2` defines an equivalence
{forward_lean}`Equiv.subtypeInjectiveCongr e₁ e₂` between
{forward_lean}`{f : α₁ → β₁ // Function.Injective f}` and
{forward_lean}`{f : α₂ → β₂ // Function.Injective f}`, obtained by conjugating
{forward_lean}`Equiv.embeddingCongr e₁ e₂` along {name}`Equiv.subtypeInjectiveEquivEmbedding`.

The one-point embedding {name}`Function.Embedding.punit` evaluates to its chosen value.

## Main definitions

* {forward}`Equiv.subtypeInjectiveCongr`: equivalence on subtypes of injective functions induced by
  equivalences on the domain and codomain.
-/

public section

namespace Equiv

/-- Equivalences on the domain and codomain induce an equivalence on subtypes of injective
functions, sending $`f` to {lean}`fun f : α₁ → β₁ => e₂ ∘ f ∘ e₁.symm`. -/
def subtypeInjectiveCongr {α₁ α₂ β₁ β₂ : Sort*} (e₁ : α₁ ≃ α₂) (e₂ : β₁ ≃ β₂) :
    {f : α₁ → β₁ // Function.Injective f} ≃ {f : α₂ → β₂ // Function.Injective f} :=
  (subtypeInjectiveEquivEmbedding α₁ β₁).trans
    ((embeddingCongr e₁ e₂).trans (subtypeInjectiveEquivEmbedding α₂ β₂).symm)

/-- Applying {lean}`subtypeInjectiveCongr e₁ e₂` conjugates an injective function by {lean}`e₁.symm`
on the right and {lean}`e₂` on the left. -/
@[simp]
theorem subtypeInjectiveCongr_apply {α₁ α₂ β₁ β₂ : Sort*} (e₁ : α₁ ≃ α₂) (e₂ : β₁ ≃ β₂)
    (f : {f : α₁ → β₁ // Function.Injective f}) :
    subtypeInjectiveCongr e₁ e₂ f =
      ⟨e₂ ∘ f.val ∘ e₁.symm, e₂.injective.comp (f.property.comp e₁.symm.injective)⟩ :=
  Subtype.ext rfl

/-- The inverse of {lean}`subtypeInjectiveCongr e₁ e₂` is
{lean}`subtypeInjectiveCongr e₁.symm e₂.symm`. -/
@[simp]
theorem subtypeInjectiveCongr_symm {α₁ α₂ β₁ β₂ : Sort*} (e₁ : α₁ ≃ α₂) (e₂ : β₁ ≃ β₂) :
    (subtypeInjectiveCongr e₁ e₂).symm = subtypeInjectiveCongr e₁.symm e₂.symm :=
  (rfl)

/-- {name}`subtypeInjectiveCongr` sends identity equivalences to the identity equivalence. -/
@[simp]
theorem subtypeInjectiveCongr_refl {α β : Sort*} :
    subtypeInjectiveCongr (Equiv.refl α) (Equiv.refl β) =
      Equiv.refl {f : α → β // Function.Injective f} :=
  (rfl)

/-- {name}`subtypeInjectiveCongr` respects composition of equivalences. -/
@[simp]
theorem subtypeInjectiveCongr_trans {α₁ α₂ α₃ β₁ β₂ β₃ : Sort*} (e₁ : α₁ ≃ α₂) (e₁' : β₁ ≃ β₂)
    (e₂ : α₂ ≃ α₃) (e₂' : β₂ ≃ β₃) :
    subtypeInjectiveCongr (e₁.trans e₂) (e₁'.trans e₂') =
      (subtypeInjectiveCongr e₁ e₁').trans (subtypeInjectiveCongr e₂ e₂') :=
  (rfl)

end Equiv

namespace Function.Embedding

/-- The embedding of a one-point type takes its unique point to the chosen value. -/
@[simp]
theorem punit_apply {α : Sort*} (a : α) (x : PUnit.{u}) : punit a x = a := (rfl)

end Function.Embedding
