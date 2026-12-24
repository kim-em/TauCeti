/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cover.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Endomorphisms of a cover acting on sheaf cohomology

Let $`P : \operatorname{Sheaf}(J, \mathrm{Ab}) \to \operatorname{Sheaf}(K, \mathrm{Ab})` be a
functor between categories of abelian sheaves on sites $`(C, J)` and $`(D, K)`, together with an
isomorphism $`\varepsilon : \mathbb{Z}_K \cong P \mathbb{Z}_J` between the constant sheaves. The
motivating case is the inverse image $`p^{-1}` along a morphism $`p : Y \to X`, where $`(C, J)` and
$`(D, K)` are the sites of $`X` and $`Y`. An endomorphism $`a : Y \to Y` with $`p \circ a = p` gives
an exact inverse image
$`A = a^{-1} : \operatorname{Sheaf}(K, \mathrm{Ab}) \to \operatorname{Sheaf}(K, \mathrm{Ab})` and an
isomorphism $`c : P \ggg A \cong P`, the composite $`a^{-1} p^{-1} \cong (p \circ a)^{-1} = p^{-1}`.

From such a pair $`(A, c)` this file builds the induced map
{forward}`CategoryTheory.Sheaf.H.coverAction` $`P\ \varepsilon\ A\ c\ G\ n`, an additive
homomorphism $`H^n(D, P(G)) \to H^n(D, P(G))`, written $`a^\natural` in de Jong–van der Put, §3.6.
It is the cohomology pullback
{name (full := CategoryTheory.Sheaf.H.pullback)}`Sheaf.H.pullback` along $`A` followed by the map
induced by $`c` on coefficients. The comparison $`\mathbb{Z}_K \longrightarrow A \mathbb{Z}_K` it
needs is the one transported from $`c` through $`\varepsilon`, that is
$`\mathbb{Z}_K \cong P \mathbb{Z}_J \cong A (P \mathbb{Z}_J) \cong A \mathbb{Z}_K`. With this choice
every law below follows from the composition rules of
{name (full := CategoryTheory.Sheaf.H.pullback)}`Sheaf.H.pullback`, without separate coherence data
for the constant sheaves. The action is the map {name}`CategoryTheory.Sheaf.H.coverMap` of the
square with $`G = 𝟭` and $`P' = P`, from which it takes its identity, congruence, naturality and
connecting-map laws.

The map reverses composition: for a second pair $`(B, d)`, the composite pair
$`(A \ggg B,\ P \ggg A \ggg B \cong P \ggg B \cong P)` acts by the action of $`(B, d)` after that of
$`(A, c)`. For an endomorphism $`a` this says $`(a \circ b)^\natural = b^\natural \circ a^\natural`,
since $`(a \circ b)^{-1} \cong a^{-1} \ggg b^{-1}`, i.e. take $`A = a^{-1}` and $`B = b^{-1}`. A
morphism of covers $`h` with $`h \circ a' = a \circ h` intertwines the actions:
$`{a'}^\natural \circ h^\sharp = h^\sharp \circ a^\natural`.

## Main declarations

* {forward}`CategoryTheory.Sheaf.H.coverAction`: the map additive group homomorphism from
  $`H^n(D, P(G))` to itself induced by $`(A, c)`.
* {forward}`CategoryTheory.Sheaf.H.coverAction_eq_coverMap`: the action is the map of the square
  with $`G = 𝟭`.
* {forward}`CategoryTheory.Sheaf.H.coverAction_comp_apply`: the composite pair acts by the composite
  map.
* {forward}`CategoryTheory.Sheaf.H.coverAction_congr`: isomorphic pairs act in the same way.
* {forward}`CategoryTheory.Sheaf.H.coverAction_id`: the identity pair acts by the identity.
* {forward}`CategoryTheory.Sheaf.H.coverAction_naturality`,
  {forward}`CategoryTheory.Sheaf.H.coverAction_δ`: naturality in the coefficient sheaf and
  compatibility with connecting homomorphisms.
* {forward}`CategoryTheory.Sheaf.H.coverAction_coverMap`: if $`h \circ a' = a \circ h` compatibly
  with the coefficient isomorphisms, then
  $`{a'}^\natural \circ h^\sharp = h^\sharp \circ a^\natural`.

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
  [HasSheafify J AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}]
  [HasExt.{w₂} (Sheaf K AddCommGrpCat.{w})]
  (P : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w})
  (ε : (constantSheaf K AddCommGrpCat.{w}).obj (of (ULift ℤ)) ≅
    P.obj ((constantSheaf J AddCommGrpCat.{w}).obj (of (ULift ℤ))))

noncomputable section

/-- The map $`a^\natural`, an additive group homomorphism from $`H^n(D, P(G))` to itself, induced by
an exact additive functor {lean}`A : Sheaf K Ab ⥤ Sheaf K Ab` and an isomorphism
{lean}`c : P ⋙ A ≅ P`: the cohomology pullback along {lean}`A`, followed by {lean}`c` on
coefficients. The comparison $`\mathbb{Z}_K \longrightarrow A \mathbb{Z}_K` of the pullback is
$`\mathbb{Z}_K \cong P \mathbb{Z}_J \cong A (P \mathbb{Z}_J) \cong A \mathbb{Z}_K`, built from
{lean}`ε` and {lean}`c`. -/
def coverAction (A : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w}) [A.Additive]
    [PreservesFiniteLimits A] [PreservesFiniteColimits A] (c : P ⋙ A ≅ P)
    (G : Sheaf J AddCommGrpCat.{w}) (n : ℕ) : H (P.obj G) n →+ H (P.obj G) n :=
  (H.map (c.hom.app G) n).comp (pullback A (ε.hom ≫ c.inv.app _ ≫ A.map ε.inv) (P.obj G) n)

variable (A : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w}) [A.Additive]
  [PreservesFiniteLimits A] [PreservesFiniteColimits A] (c : P ⋙ A ≅ P)

/-- $`a^\natural(x)` is the image under {lean}`c` of the cohomology pullback of {lean}`x` along
{lean}`A`. -/
lemma coverAction_apply (G : Sheaf J AddCommGrpCat.{w}) {n : ℕ} (x : H (P.obj G) n) :
    coverAction P ε A c G n x =
      H.map (c.hom.app G) n (pullback A (ε.hom ≫ c.inv.app _ ≫ A.map ε.inv) (P.obj G) n x) :=
  (rfl)

/-- *The action reverses composition.* The composite pair {lean}`(A ⋙ B, P ⋙ A ⋙ B ≅ P)` acts by
the action of $`(B, d)` after that of $`(A, c)`. -/
lemma coverAction_comp_apply (B : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w})
    [B.Additive] [PreservesFiniteLimits B] [PreservesFiniteColimits B] (d : P ⋙ B ≅ P)
    (G : Sheaf J AddCommGrpCat.{w}) {n : ℕ} (x : H (P.obj G) n) :
    coverAction P ε (A ⋙ B) ((Functor.associator P A B).symm ≪≫ Functor.isoWhiskerRight c B ≪≫ d)
        G n x =
      coverAction P ε B d G n (coverAction P ε A c G n x) := by
  have hκ : ε.hom ≫ ((Functor.associator P A B).symm ≪≫ Functor.isoWhiskerRight c B ≪≫ d).inv.app
        ((constantSheaf J AddCommGrpCat.{w}).obj (of (ULift ℤ))) ≫ (A ⋙ B).map ε.inv =
      (ε.hom ≫ d.inv.app _ ≫ B.map ε.inv) ≫ B.map (ε.hom ≫ c.inv.app _ ≫ A.map ε.inv) := by
    simp
  rw [coverAction_apply, coverAction_apply, coverAction_apply, hκ, pullback_comp_apply,
    pullback_naturality, ← H.map_comp_apply]
  simp

/-- The action of an endomorphism $`(A, c)` of a cover is the map of the square with $`G = 𝟭`
and $`e = c`. -/
lemma coverAction_eq_coverMap (F : Sheaf J AddCommGrpCat.{w}) (n : ℕ) :
    coverAction P ε A c F n =
      coverMap P ε P ε (𝟭 _) (Iso.refl _) A (c ≪≫ (Functor.leftUnitor P).symm) F n := by
  ext x
  rw [coverAction_apply, coverMap_apply]
  simp

/-- *Isomorphic pairs act in the same way*: transporting $`c` along an isomorphism
$`\varphi : A \cong A'` of exact functors does not change the action. -/
lemma coverAction_congr {A' : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w}}
    [A'.Additive] [PreservesFiniteLimits A'] [PreservesFiniteColimits A'] (φ : A ≅ A')
    (c' : P ⋙ A' ≅ P) (G : Sheaf J AddCommGrpCat.{w}) (n : ℕ) :
    coverAction P ε A (Functor.isoWhiskerLeft P φ ≪≫ c') G n = coverAction P ε A' c' G n := by
  rw [coverAction_eq_coverMap, coverAction_eq_coverMap, Iso.trans_assoc, coverMap_congr]

/-- The identity pair acts by the identity. -/
@[simp]
lemma coverAction_id (G : Sheaf J AddCommGrpCat.{w}) (n : ℕ) :
    coverAction P ε (𝟭 _) (Functor.rightUnitor P) G n = AddMonoidHom.id _ := by
  rw [coverAction_eq_coverMap, coverMap_id]

/-- The action is natural in the coefficient sheaf. -/
lemma coverAction_naturality {G₁ G₂ : Sheaf J AddCommGrpCat.{w}} (f : G₁ ⟶ G₂) {n : ℕ}
    (x : H (P.obj G₁) n) :
    coverAction P ε A c G₂ n (H.map (P.map f) n x) =
      H.map (P.map f) n (coverAction P ε A c G₁ n x) := by
  rw [coverAction_eq_coverMap, coverAction_eq_coverMap]
  exact coverMap_naturality P ε P ε (𝟭 _) (Iso.refl _) A _ f x

/-- The action commutes with the connecting homomorphisms of a short exact sequence of abelian
sheaves on $`(C, J)` whose image under {lean}`P` is short exact. -/
lemma coverAction_δ [P.PreservesZeroMorphisms] {S : ShortComplex (Sheaf J AddCommGrpCat.{w})}
    (hS : (S.map P).ShortExact) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) (x : H (P.obj S.X₃) n₀) :
    coverAction P ε A c S.X₁ n₁ (H.δ hS n₀ n₁ h x) =
      H.δ hS n₀ n₁ h (coverAction P ε A c S.X₃ n₀ x) := by
  rw [coverAction_eq_coverMap, coverAction_eq_coverMap]
  exact coverMap_δ P ε P ε (𝟭 _) (Iso.refl _) A _ hS hS n₀ n₁ h x

section Intertwine

variable {C' : Type*} [Category* C'] {J' : GrothendieckTopology C'}
  {D' : Type*} [Category* D'] {K' : GrothendieckTopology D'}
  [HasSheafify J' AddCommGrpCat.{w}] [HasSheafify K' AddCommGrpCat.{w}]
  [HasExt.{w₂} (Sheaf K' AddCommGrpCat.{w})]
  (P' : Sheaf J' AddCommGrpCat.{w} ⥤ Sheaf K' AddCommGrpCat.{w})
  (ε' : (constantSheaf K' AddCommGrpCat.{w}).obj (of (ULift ℤ)) ≅
    P'.obj ((constantSheaf J' AddCommGrpCat.{w}).obj (of (ULift ℤ))))
  (G : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf J' AddCommGrpCat.{w})
  (εG : (constantSheaf J' AddCommGrpCat.{w}).obj (of (ULift ℤ)) ≅
    G.obj ((constantSheaf J AddCommGrpCat.{w}).obj (of (ULift ℤ))))
  (Hf : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf K' AddCommGrpCat.{w}) [Hf.Additive]
  [PreservesFiniteLimits Hf] [PreservesFiniteColimits Hf] (e : P ⋙ Hf ≅ G ⋙ P')

/-- *Morphisms of covers intertwine the actions.* Let $`(A, c)` act on the cover {lean}`P` and
$`(A', c')` on {lean}`P'`, and let {lean}`φ : A ⋙ Hf ≅ Hf ⋙ A'` be compatible with the coefficient
isomorphisms, as for $`h \circ a' = a \circ h`. Then
$`{a'}^\natural \circ h^\sharp = h^\sharp \circ a^\natural`. -/
lemma coverAction_coverMap (A' : Sheaf K' AddCommGrpCat.{w} ⥤ Sheaf K' AddCommGrpCat.{w})
    [A'.Additive] [PreservesFiniteLimits A'] [PreservesFiniteColimits A'] (c' : P' ⋙ A' ≅ P')
    (φ : A ⋙ Hf ≅ Hf ⋙ A')
    (hφ : ∀ F, Hf.map (c.hom.app F) ≫ e.hom.app F =
      φ.hom.app (P.obj F) ≫ A'.map (e.hom.app F) ≫ c'.hom.app (G.obj F))
    (F : Sheaf J AddCommGrpCat.{w}) {n : ℕ} (x : H (P.obj F) n) :
    coverAction P' ε' A' c' (G.obj F) n (coverMap P ε P' ε' G εG Hf e F n x) =
      coverMap P ε P' ε' G εG Hf e F n (coverAction P ε A c F n x) := by
  have hκ : ((ε'.hom ≫ P'.map εG.hom ≫ e.inv.app _ ≫ Hf.map ε.inv) ≫
        Hf.map (ε.hom ≫ c.inv.app _ ≫ A.map ε.inv)) ≫ φ.hom.app _ =
      (ε'.hom ≫ c'.inv.app _ ≫ A'.map ε'.inv) ≫
        A'.map (ε'.hom ≫ P'.map εG.hom ≫ e.inv.app _ ≫ Hf.map ε.inv) := by
    have hinv : e.inv.app _ ≫ Hf.map (c.inv.app _) ≫ φ.hom.app _ =
        c'.inv.app (G.obj ((constantSheaf J AddCommGrpCat.{w}).obj (of (ULift ℤ)))) ≫
          A'.map (e.inv.app _) := by
      rw [← cancel_epi (Hf.map (c.hom.app _) ≫ e.hom.app _)]
      conv_rhs => rw [hφ]
      simp
    have hnat := φ.hom.naturality ε.inv
    simp only [Functor.comp_obj, Functor.comp_map] at hnat
    have hnat' := c'.inv.naturality εG.hom
    simp only [Functor.comp_obj, Functor.comp_map] at hnat'
    simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc]
    rw [hnat, reassoc_of% hinv, reassoc_of% hnat']
  rw [coverAction_apply, coverMap_apply, coverMap_apply, coverAction_apply,
    pullback_naturality, ← H.map_comp_apply, pullback_naturality, ← H.map_comp_apply]
  simp only [Functor.comp_obj]
  -- Both sides are now pullbacks along a composite functor, `Hf ⋙ A'` on the left and
  -- `A ⋙ Hf` on the right; `hφ` and `hκ` identify them through `φ : A ⋙ Hf ≅ Hf ⋙ A'`.
  rw [← pullback_comp_apply, ← pullback_comp_apply, hφ]
  conv_rhs => rw [H.map_comp_apply, map_app_pullback, hκ]

end Intertwine

end

end CategoryTheory.Sheaf.H
