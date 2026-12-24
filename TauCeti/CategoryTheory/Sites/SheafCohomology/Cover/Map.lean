/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Morphisms of covers acting on sheaf cohomology

Let $`p : Y \to X` and $`p' : Y' \to X'` be two covers and $`g : X' \to X`, $`h : Y' \to Y`
morphisms with $`p \circ h = g \circ p'`. On abelian sheaves, write $`P = p^{-1}`, $`P' = p'^{-1}`,
$`G = g^{-1}` and $`\mathit{Hf} = h^{-1}`, and let $`e : P \ggg \mathit{Hf} \cong G \ggg P'` be the
composite $`h^{-1} p^{-1} \cong (p \circ h)^{-1} = (g \circ p')^{-1} \cong p'^{-1} g^{-1}`. The
induced map $`h^\sharp : H^n(Y, p^{-1} F) \to H^n(Y', p'^{-1} g^{-1} F)`, as in de Jong–van der Put,
§3.6, is the cohomology pullback along $`\mathit{Hf}` followed by $`e` on coefficients. This file
builds it from the functors alone, as {forward}`CategoryTheory.Sheaf.H.coverMap`, for exact functors
$`\mathit{Hf}` between categories of abelian sheaves on arbitrary sites. Only the exactness of the
inverse images and the isomorphism $`e` are used, so the statements apply to any commutative square
of morphisms of sites, from one setting to another; no fibre product is assumed.

The comparison $`\mathbb{Z}_{Y'} \longrightarrow \mathit{Hf}(\mathbb{Z}_Y)` is transported from $`e`
through the given identifications of the constant sheaves, so that the laws follow from the
composition rules of {name (full := CategoryTheory.Sheaf.H.pullback)}`Sheaf.H.pullback`. The action
{name (scope := "TauCeti.CategoryTheory.Sites.SheafCohomology.Cover.Action")}`CategoryTheory.Sheaf.H.coverAction`
of an endomorphism of a cover is the case $`G = 𝟭`; see
{module -checked}`TauCeti.CategoryTheory.Sites.SheafCohomology.Cover.Action`.

## Main declarations

* {forward}`CategoryTheory.Sheaf.H.coverMap`: the map of additive groups
  $`H^n(Y, P(F)) \to H^n(Y', P'(G(F)))` induced by a square $`(G, \mathit{Hf}, e)`.
* {forward}`CategoryTheory.Sheaf.H.coverMap_comp_apply`: pasting two squares, as
  {name}`CategoryTheory.CatCommSq.vComp'`, gives the composite map,
  $`(h \circ h')^\sharp = h'^\sharp \circ h^\sharp`.
* {forward}`CategoryTheory.Sheaf.H.coverMap_congr`: transporting $`e` along an isomorphism
  $`\mathit{Hf} \cong \mathit{Hf}_2` of the top functors does not change the map.
* {forward}`CategoryTheory.Sheaf.H.coverMap_congr_base`: transporting the square along an
  isomorphism $`G \cong G_2` of the bottom functors changes the map by the induced map on
  coefficients.
* {forward}`CategoryTheory.Sheaf.H.coverMap_id`: the identity square acts by the identity.
* {forward}`CategoryTheory.Sheaf.H.coverMap_naturality`,
  {forward}`CategoryTheory.Sheaf.H.coverMap_δ`: naturality in the coefficient sheaf and
  compatibility with connecting homomorphisms.

## References

* A. J. de Jong and M. van der Put, _Étale cohomology of rigid analytic spaces_, Documenta Math.
  1 (1996), §3.6.
-/

public section

open CategoryTheory Abelian Limits AddCommGrpCat

universe w w₂

namespace CategoryTheory.Sheaf.H

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {D : Type*} [Category* D] {K : GrothendieckTopology D}
  {C' : Type*} [Category* C'] {J' : GrothendieckTopology C'}
  {D' : Type*} [Category* D'] {K' : GrothendieckTopology D'}
  [HasSheafify J AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}]
  [HasSheafify J' AddCommGrpCat.{w}] [HasSheafify K' AddCommGrpCat.{w}]
  [HasExt.{w₂} (Sheaf K AddCommGrpCat.{w})] [HasExt.{w₂} (Sheaf K' AddCommGrpCat.{w})]
  (P : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w})
  (ε : (constantSheaf K AddCommGrpCat.{w}).obj (of (ULift ℤ)) ≅
    P.obj ((constantSheaf J AddCommGrpCat.{w}).obj (of (ULift ℤ))))
  (P' : Sheaf J' AddCommGrpCat.{w} ⥤ Sheaf K' AddCommGrpCat.{w})
  (ε' : (constantSheaf K' AddCommGrpCat.{w}).obj (of (ULift ℤ)) ≅
    P'.obj ((constantSheaf J' AddCommGrpCat.{w}).obj (of (ULift ℤ))))
  (G : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf J' AddCommGrpCat.{w})
  (εG : (constantSheaf J' AddCommGrpCat.{w}).obj (of (ULift ℤ)) ≅
    G.obj ((constantSheaf J AddCommGrpCat.{w}).obj (of (ULift ℤ))))

noncomputable section

/-- The map $`h^\sharp : H^n(Y, P(F)) \to_{+} H^n(Y', P'(G(F)))` induced by an exact additive
functor {lean}`Hf : Sheaf K Ab ⥤ Sheaf K' Ab` and an isomorphism {lean}`e : P ⋙ Hf ≅ G ⋙ P'`: the
cohomology pullback along {lean}`Hf`, followed by {lean}`e` on coefficients. The comparison
$`\mathbb{Z}_{K'} \longrightarrow \mathit{Hf}(\mathbb{Z}_K)` of the pullback is
$`\mathbb{Z}_{K'} \cong P'(\mathbb{Z}_{J'}) \cong P'(G(\mathbb{Z}_J)) \cong \mathit{Hf}(P(\mathbb{Z}_J)) \cong \mathit{Hf}(\mathbb{Z}_K)`,
built from {lean}`ε'`, {lean}`εG`, {lean}`e` and {lean}`ε`. -/
def coverMap (Hf : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf K' AddCommGrpCat.{w}) [Hf.Additive]
    [PreservesFiniteLimits Hf] [PreservesFiniteColimits Hf] (e : P ⋙ Hf ≅ G ⋙ P')
    (F : Sheaf J AddCommGrpCat.{w}) (n : ℕ) : H (P.obj F) n →+ H (P'.obj (G.obj F)) n :=
  (H.map (e.hom.app F) n).comp
    (pullback Hf (ε'.hom ≫ P'.map εG.hom ≫ e.inv.app _ ≫ Hf.map ε.inv) (P.obj F) n)

variable (Hf : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf K' AddCommGrpCat.{w}) [Hf.Additive]
  [PreservesFiniteLimits Hf] [PreservesFiniteColimits Hf] (e : P ⋙ Hf ≅ G ⋙ P')

/-- $`h^\sharp(x)` is the image under {lean}`e` of the cohomology pullback of {lean}`x` along
{lean}`Hf`.
-/
lemma coverMap_apply (F : Sheaf J AddCommGrpCat.{w}) {n : ℕ} (x : H (P.obj F) n) :
    coverMap P ε P' ε' G εG Hf e F n x =
      H.map (e.hom.app F) n
        (pullback Hf (ε'.hom ≫ P'.map εG.hom ≫ e.inv.app _ ≫ Hf.map ε.inv) (P.obj F) n x) :=
  (rfl)

/-- Transporting $`e` along an isomorphism {lean}`φ : Hf ≅ Hf₂` of the top functors does not change
the map; {lean}`P`, {lean}`P'`, {lean}`G` and the constant-sheaf isomorphisms stay fixed. -/
lemma coverMap_congr {Hf₂ : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf K' AddCommGrpCat.{w}}
    [Hf₂.Additive] [PreservesFiniteLimits Hf₂] [PreservesFiniteColimits Hf₂] (φ : Hf ≅ Hf₂)
    (e₂ : P ⋙ Hf₂ ≅ G ⋙ P') (F : Sheaf J AddCommGrpCat.{w}) (n : ℕ) :
    coverMap P ε P' ε' G εG Hf (Functor.isoWhiskerLeft P φ ≪≫ e₂) F n =
      coverMap P ε P' ε' G εG Hf₂ e₂ F n := by
  ext x
  have hκ : (ε'.hom ≫ P'.map εG.hom ≫ (Functor.isoWhiskerLeft P φ ≪≫ e₂).inv.app _ ≫
      Hf.map ε.inv) ≫ φ.hom.app _ = ε'.hom ≫ P'.map εG.hom ≫ e₂.inv.app _ ≫ Hf₂.map ε.inv := by
    simp
  rw [coverMap_apply, coverMap_apply, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, H.map_comp_apply, map_app_pullback, hκ]

/-- Transporting the square along an isomorphism $`\psi : G \cong G_2` of the bottom functors
changes the map by {lean}`P'.map (ψ.hom.app F)` on coefficients; {lean}`P`, {lean}`P'`, {lean}`Hf`
and the constant-sheaf isomorphisms of {lean}`P` and {lean}`P'` stay fixed. -/
lemma coverMap_congr_base {G₂ : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf J' AddCommGrpCat.{w}}
    (ψ : G ≅ G₂) (F : Sheaf J AddCommGrpCat.{w}) {n : ℕ} (x : H (P.obj F) n) :
    coverMap P ε P' ε' G₂ (εG ≪≫ ψ.app _) Hf (e ≪≫ Functor.isoWhiskerRight ψ P') F n x =
      H.map (P'.map (ψ.hom.app F)) n (coverMap P ε P' ε' G εG Hf e F n x) := by
  have hκ : ε'.hom ≫ P'.map (εG ≪≫ ψ.app _).hom ≫
      (e ≪≫ Functor.isoWhiskerRight ψ P').inv.app _ ≫ Hf.map ε.inv =
        ε'.hom ≫ P'.map εG.hom ≫ e.inv.app _ ≫ Hf.map ε.inv := by
    simp [← P'.map_comp_assoc]
  rw [coverMap_apply, coverMap_apply, hκ, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, H.map_comp_apply]

/-- The identity square acts by the identity. -/
@[simp]
lemma coverMap_id (F : Sheaf J AddCommGrpCat.{w}) (n : ℕ) :
    coverMap P ε P ε (𝟭 _) (Iso.refl _) (𝟭 _)
      (Functor.rightUnitor P ≪≫ (Functor.leftUnitor P).symm) F n = AddMonoidHom.id _ := by
  ext x
  have hκ : ε.hom ≫ P.map (Iso.refl _).hom ≫
      (Functor.rightUnitor P ≪≫ (Functor.leftUnitor P).symm).inv.app _ ≫ (𝟭 _).map ε.inv =
        𝟙 _ := by
    simp
  rw [AddMonoidHom.id_apply, coverMap_apply, hκ, pullback_id_apply]
  simp

/-- The map is natural in the coefficient sheaf. -/
lemma coverMap_naturality {F₁ F₂ : Sheaf J AddCommGrpCat.{w}} (f : F₁ ⟶ F₂) {n : ℕ}
    (x : H (P.obj F₁) n) :
    coverMap P ε P' ε' G εG Hf e F₂ n (H.map (P.map f) n x) =
      H.map (P'.map (G.map f)) n (coverMap P ε P' ε' G εG Hf e F₁ n x) := by
  rw [coverMap_apply, coverMap_apply, pullback_naturality, ← H.map_comp_apply,
    ← H.map_comp_apply]
  congr 2
  exact e.hom.naturality f

/-- The map commutes with the connecting homomorphisms of a short exact sequence of abelian
sheaves on $`(C, J)` whose images under {lean}`P` and under {lean}`G ⋙ P'` are short exact. -/
lemma coverMap_δ [P.PreservesZeroMorphisms] [(G ⋙ P').PreservesZeroMorphisms]
    {S : ShortComplex (Sheaf J AddCommGrpCat.{w})} (hS : (S.map P).ShortExact)
    (hS' : (S.map (G ⋙ P')).ShortExact) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (x : H (P.obj S.X₃) n₀) :
    coverMap P ε P' ε' G εG Hf e S.X₁ n₁ (H.δ hS n₀ n₁ h x) =
      H.δ hS' n₀ n₁ h (coverMap P ε P' ε' G εG Hf e S.X₃ n₀ x) :=
  map_pullback_δ Hf _ hS hS'
    { τ₁ := e.hom.app S.X₁
      τ₂ := e.hom.app S.X₂
      τ₃ := e.hom.app S.X₃
      comm₁₂ := (e.hom.naturality S.f).symm
      comm₂₃ := (e.hom.naturality S.g).symm } n₀ n₁ h x

section Comp

variable {C'' : Type*} [Category* C''] {J'' : GrothendieckTopology C''}
  {D'' : Type*} [Category* D''] {K'' : GrothendieckTopology D''}
  [HasSheafify J'' AddCommGrpCat.{w}] [HasSheafify K'' AddCommGrpCat.{w}]
  [HasExt.{w₂} (Sheaf K'' AddCommGrpCat.{w})]
  (P'' : Sheaf J'' AddCommGrpCat.{w} ⥤ Sheaf K'' AddCommGrpCat.{w})
  (ε'' : (constantSheaf K'' AddCommGrpCat.{w}).obj (of (ULift ℤ)) ≅
    P''.obj ((constantSheaf J'' AddCommGrpCat.{w}).obj (of (ULift ℤ))))
  (G' : Sheaf J' AddCommGrpCat.{w} ⥤ Sheaf J'' AddCommGrpCat.{w})
  (εG' : (constantSheaf J'' AddCommGrpCat.{w}).obj (of (ULift ℤ)) ≅
    G'.obj ((constantSheaf J' AddCommGrpCat.{w}).obj (of (ULift ℤ))))
  (Hf' : Sheaf K' AddCommGrpCat.{w} ⥤ Sheaf K'' AddCommGrpCat.{w}) [Hf'.Additive]
  [PreservesFiniteLimits Hf'] [PreservesFiniteColimits Hf'] (e' : P' ⋙ Hf' ≅ G' ⋙ P'')

/-- *Pasting squares composes the maps*: $`(h \circ h')^\sharp = h'^\sharp \circ h^\sharp`, where
the pasted square {lean}`P ⋙ Hf ⋙ Hf' ≅ (G ⋙ G') ⋙ P''` is the vertical composite
{name}`CategoryTheory.CatCommSq.vComp'` of {lean}`e` and {lean}`e'`. -/
lemma coverMap_comp_apply (F : Sheaf J AddCommGrpCat.{w}) {n : ℕ} (x : H (P.obj F) n) :
    coverMap P ε P'' ε'' (G ⋙ G') (εG' ≪≫ G'.mapIso εG) (Hf ⋙ Hf')
        (CatCommSq.vComp' ⟨e⟩ ⟨e'⟩).iso F n x =
      coverMap P' ε' P'' ε'' G' εG' Hf' e' (G.obj F) n (coverMap P ε P' ε' G εG Hf e F n x) := by
  have hκ : ε''.hom ≫ P''.map (εG' ≪≫ G'.mapIso εG).hom ≫
        (CatCommSq.vComp' ⟨e⟩ ⟨e'⟩).iso.inv.app _ ≫ (Hf ⋙ Hf').map ε.inv =
      (ε''.hom ≫ P''.map εG'.hom ≫ e'.inv.app _ ≫ Hf'.map ε'.inv) ≫
        Hf'.map (ε'.hom ≫ P'.map εG.hom ≫ e.inv.app _ ≫ Hf.map ε.inv) := by
    have hnat := e'.inv.naturality εG.hom
    simp only [Functor.comp_obj, Functor.comp_map] at hnat
    simp only [CatCommSq.vComp_iso_inv_app, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp,
      Functor.comp_map, Category.assoc, Iso.inv_hom_id_map_assoc]
    rw [reassoc_of% hnat]
  rw [coverMap_apply, coverMap_apply, coverMap_apply, hκ, pullback_comp_apply,
    pullback_naturality, ← H.map_comp_apply, CatCommSq.vComp_iso_hom_app]
  simp only [Functor.comp_obj]

end Comp

end

end CategoryTheory.Sheaf.H
