/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Basic
import TauCeti.CategoryTheory.Filtered.Basic
import TauCeti.CategoryTheory.MorphismProperty.Local
import scripts.DocRoles

set_option doc.verso true

/-!
# Spreading out from affine source charts

Let $`p : X \longrightarrow D_i` be a family with quasi-compact source over a stage of a cofiltered
diagram. Suppose a property is Zariski local on the source and stable under base change along the
transition maps. If it holds over the limit and spreads out to some stage on each affine open of
$`X`, then it holds at a single stage for all of $`X`.

{forward}`CategoryTheory.MorphismProperty.exists_pullback_snd_of_forall_isAffine` allows any map
to $`D_i` in place of the limit projection.

The reduction to a finite affine cover adapts the argument of
{name (scope := "TauCeti.AlgebraicGeometry.Limits.Proper")}`CategoryTheory.Limits.IsLimit.exists_isProper_pullback_snd`
in {module -checked}`TauCeti.AlgebraicGeometry.Limits.Proper` to a cover of the source.
-/

public section

open AlgebraicGeometry CategoryTheory.Limits

namespace CategoryTheory.MorphismProperty

universe u

/-- Suppose {lean}`P` is Zariski local on the source and stable under base change along the
transition maps of a cofiltered diagram {lean}`D`. For every affine open $`U` of {lean}`X`, assume
that if $`U \longrightarrow D_i` has {lean}`P` after base change along {lean}`s`, then it has
{lean}`P` after base change to some stage over {lean}`i`. If {lean}`X` is quasi-compact, the same
implication holds for $`p : X \longrightarrow D_i`. -/
theorem exists_pullback_snd_of_forall_isAffine (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtSource P]
    {I : Type*} [Category* I] [IsCofilteredOrEmpty I] {D : I ⥤ Scheme.{u}} {i : I}
    {S X : Scheme.{u}} [CompactSpace X] (p : X ⟶ D.obj i) (s : S ⟶ D.obj i)
    (h : ∀ {U : Scheme.{u}} [IsAffine U] (e : U ⟶ X) [IsOpenImmersion e],
      P (pullback.snd (e ≫ p) s) → ∃ (j : I) (t : j ⟶ i), P (pullback.snd (e ≫ p) (D.map t)))
    (hp : P (pullback.snd p s))
    -- For concrete properties such as smoothness, instance search finds global stability
    -- but can miss the instance for stability along a given morphism.
    (hstable : ∀ {j k : I} (t : j ⟶ k), P.IsStableUnderBaseChangeAlong (D.map t) := by
      first
      | infer_instance
      | exact fun _ ↦ ⟨CategoryTheory.MorphismProperty.IsStableUnderBaseChange.of_isPullback⟩) :
    ∃ (j : I) (t : j ⟶ i), P (pullback.snd p (D.map t)) := by
  let 𝒰 := X.affineCover.finiteSubcover
  simp_rw [P.pullback_snd_iff_of_zeroHypercover_source 𝒰 p] at hp ⊢
  refine IsCofiltered.exists_forall_of_stable ?_ (fun b ↦ h (𝒰.f b) (hp b))
  intro b j k t g ht
  rw [D.map_comp]
  exact (hstable g).of_isPullback
    ((IsPullback.of_hasPullback _ _).of_right' (.of_hasPullback _ (D.map t))) ht

end CategoryTheory.MorphismProperty
