/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Local
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Testing a base change on a cover of the original source

For a precoverage stable under base change, a single cover of the source of $`f` can be used
to test a source-local property on different base changes of $`f`. The criterion
{forward}`CategoryTheory.MorphismProperty.pullback_snd_iff_of_zeroHypercover_source` only requires
the pullbacks of $`f` and of its restrictions to the cover to exist.
-/

public section

open CategoryTheory.Limits

namespace CategoryTheory.MorphismProperty

universe w

/-- Let {lean}`P` be local on the source for a precoverage {lean}`K` stable under base change. The
base change of {lean}`f` along {lean}`g` has {lean}`P` if and only if the base change of each
restriction {lean}`𝒰.f` $`i` composed with {lean}`f` along {lean}`g` has {lean}`P`. -/
theorem pullback_snd_iff_of_zeroHypercover_source {C : Type*} [Category* C]
    (P : MorphismProperty C) {K : Precoverage C} [K.IsStableUnderBaseChange]
    [P.IsLocalAtSource K] {X Y Z : C} (𝒰 : K.ZeroHypercover.{w} X)
    (f : X ⟶ Z) (g : Y ⟶ Z) [HasPullback f g] [∀ i, HasPullback (𝒰.f i ≫ f) g] :
    P (pullback.snd f g) ↔ ∀ i, P (pullback.snd (𝒰.f i ≫ f) g) := by
  have (i : 𝒰.I₀) := hasPullback_fst_of_comp (𝒰.f i) f g
  rw [P.iff_of_zeroHypercover_source (𝒰.pullbackCoverOfLeft f g),
    Precoverage.ZeroHypercover.pullbackCoverOfLeft_toPreZeroHypercover]
  -- Unfold the family together with its dependent index type to expose the pullback maps.
  simp only [PreZeroHypercover.pullbackCoverOfLeft, pullback.lift_snd, Category.comp_id]

end CategoryTheory.MorphismProperty
