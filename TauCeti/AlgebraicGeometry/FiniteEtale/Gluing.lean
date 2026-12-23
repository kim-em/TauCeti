/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Fiber
public import TauCeti.AlgebraicGeometry.Gluing.Pushout
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Gluing finite étale covers along two opens

Let $`S` be covered by the images of two open immersions $`j_1 : W_1 \longrightarrow S` and
$`j_2 : W_2 \longrightarrow S`, with overlap $`W_{12} = W_1 \times_S W_2` and inclusions
$`i_1 : W_{12} \longrightarrow W_1`, $`i_2 : W_{12} \longrightarrow W_2`. Finite étale covers $`Y_1`
of $`W_1` and $`Y_2` of $`W_2` together with an isomorphism $`e` between their restrictions to
$`W_{12}` glue to a finite étale cover $`Y` of $`S` whose restrictions to $`W_1` and $`W_2` are
$`Y_1` and $`Y_2`, compatibly with $`e`
({forward}`TauCeti.FiniteEtaleScheme.exists_pullback_iso_of_isPullback`).

The glued scheme is the pushout of $`Y_1` and $`Y_2` along $`Y_1 \times_{W_1} W_{12}`, which $`e`
identifies with the open $`Y_2 \times_{W_2} W_{12}` of $`Y_2`. Its inverse images of $`W_1` and
$`W_2` are $`Y_1` and $`Y_2` ({name}`AlgebraicGeometry.Scheme.isPullback_pushout_desc_comp_inl`), so
it is finite and étale over $`S`, these properties being local on the target.

This is how a finite étale cover of an open $`U` is extended across an open $`W`: a cover of $`W`
which agrees with the given one over $`U \cap W` glues with it to a cover of $`U \cup W`. Extensions
of covers obtained locally, for instance by spreading out a cover of the spectrum of a local ring to
a neighbourhood of the point, are assembled in this way.

## References

* [The Stacks Project, Section 26.14, Gluing schemes](https://stacks.math.columbia.edu/tag/01JA)
* [The Stacks Project, Lemma 32.20.3](https://stacks.math.columbia.edu/tag/0BQ5), the gluing step
  in spreading out from a local scheme.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

variable {S W₁ W₂ W₁₂ : Scheme.{u}} {i₁ : W₁₂ ⟶ W₁} {i₂ : W₁₂ ⟶ W₂} {j₁ : W₁ ⟶ S}
  {j₂ : W₂ ⟶ S} [IsOpenImmersion i₁] [IsOpenImmersion i₂] [IsOpenImmersion j₁]
  [IsOpenImmersion j₂] {Y₁ : FiniteEtaleScheme W₁} {Y₂ : FiniteEtaleScheme W₂}

/-- *Gluing finite étale covers along two opens.* Let $`j_1 : W_1 \longrightarrow S` and
$`j_2 : W_2 \longrightarrow S` be open immersions covering {lean}`S`, with overlap {lean}`W₁₂` given
by a cartesian square $`i_1 \gg j_1 = i_2 \gg j_2`. Let {lean}`Y₁` and {lean}`Y₂` be finite étale
covers of {lean}`W₁` and {lean}`W₂`, and {lean}`e` an isomorphism between their restrictions to
{lean}`W₁₂`. Then there is a finite étale cover $`Y` of {lean}`S` whose restrictions to {lean}`W₁`
and {lean}`W₂` are isomorphic to {lean}`Y₁` and {lean}`Y₂`, such that the two resulting embeddings
of the overlap $`Y_1 \times_{W_1} W_{12}` into $`Y`, directly and through {lean}`e`, agree. -/
theorem exists_pullback_iso_of_isPullback (h : IsPullback i₁ i₂ j₁ j₂)
    (hcover : j₁.opensRange ⊔ j₂.opensRange = ⊤)
    (e : (pullback i₁).obj Y₁ ≅ (pullback i₂).obj Y₂) :
    ∃ (Y : FiniteEtaleScheme S) (e₁ : (pullback j₁).obj Y ≅ Y₁)
      (e₂ : (pullback j₂).obj Y ≅ Y₂),
      Limits.pullback.fst Y₁.obj.hom i₁ ≫ e₁.inv.hom.left ≫ Limits.pullback.fst Y.obj.hom j₁ =
        e.hom.hom.left ≫ Limits.pullback.fst Y₂.obj.hom i₂ ≫ e₂.inv.hom.left ≫
          Limits.pullback.fst Y.obj.hom j₂ := by
  have h₁ := IsPullback.of_hasPullback Y₁.obj.hom i₁
  -- The underlying morphism of `e`, with source and target written as the pullbacks they are by
  -- definition, so that instances for pushouts along it are found.
  let φ : Limits.pullback Y₁.obj.hom i₁ ⟶ Limits.pullback Y₂.obj.hom i₂ := e.hom.hom.left
  have h₂ : IsPullback (φ ≫ Limits.pullback.fst Y₂.obj.hom i₂)
      (Limits.pullback.snd Y₁.obj.hom i₁) Y₂.obj.hom i₂ :=
    IsPullback.of_over_pullback_iso ((ObjectProperty.ι _).mapIso e)
  have : IsOpenImmersion (Limits.pullback.fst Y₁.obj.hom i₁) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) h₁.flip inferInstance
  have : IsOpenImmersion (φ ≫ Limits.pullback.fst Y₂.obj.hom i₂) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) h₂.flip inferInstance
  have w : Limits.pullback.fst Y₁.obj.hom i₁ ≫ Y₁.obj.hom ≫ j₁ =
      (φ ≫ Limits.pullback.fst Y₂.obj.hom i₂) ≫ Y₂.obj.hom ≫ j₂ := by
    rw [h₁.w_assoc, h.w, ← h₂.w_assoc]
  have : IsFinite (pushout.desc (Y₁.obj.hom ≫ j₁) (Y₂.obj.hom ≫ j₂) w) :=
    (IsZariskiLocalAtTarget.pushout_desc_comp_iff h h₁ h₂ w hcover).mpr
      ⟨inferInstance, inferInstance⟩
  have : Etale (pushout.desc (Y₁.obj.hom ≫ j₁) (Y₂.obj.hom ≫ j₂) w) :=
    (IsZariskiLocalAtTarget.pushout_desc_comp_iff h h₁ h₂ w hcover).mpr
      ⟨inferInstance, inferInstance⟩
  have chart₁ := (Scheme.isPullback_pushout_desc_comp_inl h h₁.toCommSq h₂ w).flip
  have chart₂ := (Scheme.isPullback_pushout_desc_comp_inr h h₁ h₂.toCommSq w).flip
  -- Build `Y` with `ofHom`, then use `ofHom_obj` to see its structure morphism as `pushout.desc`.
  obtain ⟨⟨Y, hY⟩, hYobj⟩ : ∃ Y : FiniteEtaleScheme S,
      Y.obj = Over.mk (pushout.desc (Y₁.obj.hom ≫ j₁) (Y₂.obj.hom ≫ j₂) w) :=
    ⟨ofHom _, ofHom_obj _⟩
  subst hYobj
  let Y : FiniteEtaleScheme S := ⟨_, hY⟩
  let e₁ : (pullback j₁).obj Y ≅ Y₁ :=
    ObjectProperty.isoMk _ (Over.isoMk chart₁.isoPullback.symm chart₁.isoPullback_inv_snd)
  let e₂ : (pullback j₂).obj Y ≅ Y₂ :=
    ObjectProperty.isoMk _ (Over.isoMk chart₂.isoPullback.symm chart₂.isoPullback_inv_snd)
  -- Through `e₁` and `e₂`, the embeddings of `Y₁` and `Y₂` into `Y` are the pushout inclusions.
  have c₁ : e₁.inv.hom.left ≫ Limits.pullback.fst Y.obj.hom j₁ = pushout.inl _ _ :=
    chart₁.isoPullback_hom_fst
  have c₂ : e₂.inv.hom.left ≫ Limits.pullback.fst Y.obj.hom j₂ = pushout.inr _ _ :=
    chart₂.isoPullback_hom_fst
  refine ⟨Y, e₁, e₂, ?_⟩
  rw [c₁, c₂]
  exact pushout.condition.trans (Category.assoc _ _ _)

end TauCeti.FiniteEtaleScheme
