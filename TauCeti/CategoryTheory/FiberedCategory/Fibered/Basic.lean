/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.Fibered
import scripts.DocRoles

set_option doc.verso true

/-!
# Fibered categories

Supplements to Mathlib's {name (full := CategoryTheory.Functor.IsFibered)}`Functor.IsFibered` API,
providing the bidirectional characterization of fibered functors in terms of the existence of
strongly cartesian lifts.

## Main declarations

* {forward}`CategoryTheory.Functor.IsFibered.iff_exists_isStronglyCartesian`: a functor
  {forward_lean}`∀ {𝒳 𝒮 : Type} [CategoryTheory.Category 𝒳] [CategoryTheory.Category 𝒮] (p : CategoryTheory.Functor 𝒳 𝒮), p = p`
  is fibered iff every morphism into the image of an object admits a strongly cartesian lift.

## References

* [A. Grothendieck, M. Raynaud, _SGA 1_](https://arxiv.org/abs/math/0206203), Exposé VI
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳]

/-- A functor {lean}`p : 𝒳 ⥤ 𝒮` is fibered iff every morphism into the image of an object admits a
strongly cartesian lift. -/
lemma IsFibered.iff_exists_isStronglyCartesian (p : 𝒳 ⥤ 𝒮) :
    p.IsFibered ↔
      ∀ (a : 𝒳) (R : 𝒮) (f : R ⟶ p.obj a),
        ∃ (b : 𝒳) (φ : b ⟶ a), p.IsStronglyCartesian f φ := by
  refine ⟨fun _ a R f => ?_, IsFibered.of_exists_isStronglyCartesian⟩
  obtain ⟨b, φ, hφ⟩ := IsPreFibered.exists_isCartesian' (p := p) (a := a) (R := R) f
  exact ⟨b, φ, inferInstance⟩

end CategoryTheory.Functor
