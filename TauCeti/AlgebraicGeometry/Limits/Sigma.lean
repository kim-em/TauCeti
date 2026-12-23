/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Coproducts of morphisms of schemes

For a family of morphisms $`f i : X i \longrightarrow Y i` of schemes, indexed by a possibly
infinite type, the square formed by $`f i`, the coprojections $`X i \longrightarrow \coprod X` and
$`Y i \longrightarrow \coprod Y`, and $`\coprod f : \coprod X \longrightarrow \coprod Y` is a
pullback: the preimage of the component $`Y i` is the component $`X i`
({forward}`AlgebraicGeometry.isPullback_sigmaι_sigmaι_sigmaMap`). Since the components $`Y i` form
an open cover of $`\coprod Y`, a property of morphisms that is local on the target holds for
$`\coprod f` exactly when it holds for every $`f i`
({forward}`AlgebraicGeometry.IsZariskiLocalAtTarget.sigmaMap_iff`). For instance a coproduct of
quasi-compact quasi-separated morphisms is quasi-compact and quasi-separated, even over an infinite
index type, where $`\coprod Y` is not quasi-compact.

## Main results

* {forward}`AlgebraicGeometry.sigmaMap_preimage_opensRange_sigmaι`,
  {forward}`AlgebraicGeometry.isPullback_sigmaι_sigmaι_sigmaMap`: the components of $`\coprod f` are
  pullbacks.
* {forward}`AlgebraicGeometry.IsZariskiLocalAtTarget.sigmaMap_iff`: a property local on the target
  holds for $`\coprod f` iff it holds for every $`f i`.

These generalize and adapt, from binary to arbitrary coproducts, Mathlib's
{name}`AlgebraicGeometry.isPullback_inl_inl_coprodMap` (in
{module}`Mathlib.AlgebraicGeometry.Limits`) and
{name}`AlgebraicGeometry.IsZariskiLocalAtTarget.coprodMap` (in
{module}`Mathlib.AlgebraicGeometry.Morphisms.Basic`).
-/

public section

universe v u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {σ : Type v} [Small.{u} σ] {X Y : σ → Scheme.{u}} (f : ∀ i, X i ⟶ Y i)

/-- The preimage under $`\coprod f` of the component {lean}`Y i` of {lean}`∐ Y` is the component
{lean}`X i` of {lean}`∐ X`. -/
@[simp]
lemma sigmaMap_preimage_opensRange_sigmaι (i : σ) :
    Limits.Sigma.map f ⁻¹ᵁ (Sigma.ι Y i).opensRange = (Sigma.ι X i).opensRange := by
  apply le_antisymm
  · rintro x ⟨y, hxy⟩
    obtain ⟨j, x, rfl⟩ : ∃ (j : σ) (x' : X j), Sigma.ι X j x' = x :=
      (sigmaOpenCover X).exists_eq x
    rw [← Scheme.Hom.comp_apply, Sigma.ι_map, Scheme.Hom.comp_apply] at hxy
    obtain ⟨rfl, -⟩ := Sigma.mk.inj ((sigmaι_eq_iff Y i j y _).mp hxy)
    exact ⟨x, by simp⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨f i x, by simp [← Scheme.Hom.comp_apply, -Scheme.Hom.comp_base]⟩

/-- *The components of a coproduct of morphisms are pullbacks.* For {lean}`f i : X i ⟶ Y i`, the
square formed by {lean}`f i`, $`\coprod f` and the coprojections of {lean}`X i` and {lean}`Y i` is a
pullback. -/
lemma isPullback_sigmaι_sigmaι_sigmaMap (i : σ) :
    IsPullback (f i) (Sigma.ι X i) (Sigma.ι Y i) (Limits.Sigma.map f) :=
  IsOpenImmersion.isPullback _ _ _ _ (by simp) (sigmaMap_preimage_opensRange_sigmaι f i)

/-- *Properties local on the target and coproducts.* A property of morphisms of schemes that is
local on the target holds for the coproduct $`\coprod f` of a family of morphisms exactly when it
holds for each of them. -/
lemma IsZariskiLocalAtTarget.sigmaMap_iff (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P] : P (Limits.Sigma.map f) ↔ ∀ i, P (f i) := by
  refine ⟨fun h i ↦
      IsZariskiLocalAtTarget.of_isPullback (isPullback_sigmaι_sigmaι_sigmaMap f i).flip h,
    fun h ↦ IsZariskiLocalAtTarget.of_openCover (sigmaOpenCover Y) fun (i : σ) ↦ ?_⟩
  have hi := (isPullback_sigmaι_sigmaι_sigmaMap f i).flip
  refine (P.cancel_left_of_respectsIso hi.isoPullback.hom _).mp ?_
  convert! h i
  simp only [Scheme.Cover.pullbackHom]
  -- `(sigmaOpenCover Y).f i` is `Sigma.ι Y i` by definition (`sigmaOpenCover_f` is `rfl`).
  exact hi.isoPullback_hom_snd

end AlgebraicGeometry
