/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.OpenImmersion
public import TauCeti.CategoryTheory.Triangulated.Biproduct
import TauCeti.CategoryTheory.Preadditive.IsIso
import scripts.DocRoles

set_option doc.verso true

/-!
# Gluing objects of derived categories of module sheaves along two opens

Let $`U` and $`V` be opens of a scheme $`X`, $`A \in D(\mathcal{O}_U)`, $`B \in D(\mathcal{O}_V)`,
and $`\varphi : A|_{U\cap V} \cong B|_{U\cap V}`. Completing the map
$`\operatorname{gluingTwoOpensMap}(A, B, \varphi) : Rj_{U*} A \oplus Rj_{V*} B \longrightarrow Rj_{U\cap V*} (B|_{U\cap V})`,
the restriction map followed by $`Rj_{U\cap V*} \varphi` on the first summand and minus the
restriction map on the second, to a distinguished triangle
$`K \longrightarrow Rj_{U*} A \oplus Rj_{V*} B \longrightarrow Rj_{U\cap V*} (B|_{U\cap V}) \longrightarrow K[1]`
gives an object $`K \in D(\mathcal{O}_X)` with isomorphisms $`K|_U \cong A` and $`K|_V \cong B`
compatible with $`\varphi`
({forward}`TauCeti.AlgebraicGeometry.Coherent.exists_derivedGluing_two_opens`).

The map is described on the two summands by
{forward}`TauCeti.AlgebraicGeometry.Coherent.inl_gluingTwoOpensMap` and
{forward}`TauCeti.AlgebraicGeometry.Coherent.inr_gluingTwoOpensMap`. Restricted to $`U`, its second
summand becomes invertible, so the triangle identifies $`K|_U` with $`(Rj_{U*} A)|_U \cong A`
({name}`CategoryTheory.Functor.isIso_map_comp_biprod_fst`); the same holds on $`V`. Compatibility
with $`\varphi` on $`U \cap V` follows from the vanishing of the composite of the first two
morphisms of the triangle and the compatibility of restriction maps with the derived counits
({name}`AlgebraicGeometry.Scheme.Hom.derivedRestrict_map_totalDirectImageRestrict_app`).

## References

* [Stacks: Lemma 20.45.1](https://stacks.math.columbia.edu/tag/08DG), used in the proof of
  Lemma 36.15.1 of [Stacks: Section 36.15](https://stacks.math.columbia.edu/tag/09IP).
-/

public section

noncomputable section

open CategoryTheory Limits DerivedCategory Functor Pretriangulated

universe w₁ w₂ w₃ w₄ u

namespace TauCeti.AlgebraicGeometry.Coherent

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}} (U V : X.Opens) [HasDerivedCategory.{w₁} X.Modules]
  [HasDerivedCategory.{w₂} U.toScheme.Modules] [HasDerivedCategory.{w₃} V.toScheme.Modules]
  [HasDerivedCategory.{w₄} (U ⊓ V).toScheme.Modules]

/-- The map $`Rj_{U*} A \oplus Rj_{V*} B \longrightarrow Rj_{U\cap V*} (B|_{U\cap V})` whose fibre
glues $`A \in D(\mathcal{O}_U)` and $`B \in D(\mathcal{O}_V)` along an isomorphism
$`\varphi : A|_{U\cap V} \cong B|_{U\cap V}`: on $`Rj_{U*} A` it is the restriction map to
$`U \cap V` followed by $`Rj_{U\cap V*} \varphi`, and on $`Rj_{V*} B` it is minus the restriction
map. -/
def gluingTwoOpensMap (A : DerivedCategory U.toScheme.Modules)
    (B : DerivedCategory V.toScheme.Modules)
    (φ : (X.homOfLE inf_le_left : (U ⊓ V : X.Opens).toScheme ⟶ U).derivedRestrict.obj A ≅
      (X.homOfLE inf_le_right : (U ⊓ V : X.Opens).toScheme ⟶ V).derivedRestrict.obj B) :
    U.ι.totalDirectImage.obj A ⊞ V.ι.totalDirectImage.obj B ⟶
      (U ⊓ V).ι.totalDirectImage.obj
        ((X.homOfLE inf_le_right : (U ⊓ V : X.Opens).toScheme ⟶ V).derivedRestrict.obj B) :=
  biprod.desc
    (((X.homOfLE inf_le_left).totalDirectImageRestrict U.ι (U ⊓ V).ι
        (X.homOfLE_ι inf_le_left)).app A ≫ (U ⊓ V).ι.totalDirectImage.map φ.hom)
    (-((X.homOfLE inf_le_right).totalDirectImageRestrict V.ι (U ⊓ V).ι
        (X.homOfLE_ι inf_le_right)).app B)

/-- On the summand $`Rj_{U*} A`, the map {name}`gluingTwoOpensMap` is the restriction map to
$`U \cap V` followed by $`Rj_{U\cap V*} \varphi`. -/
@[reassoc (attr := simp)]
lemma inl_gluingTwoOpensMap (A : DerivedCategory U.toScheme.Modules)
    (B : DerivedCategory V.toScheme.Modules)
    (φ : (X.homOfLE inf_le_left : (U ⊓ V : X.Opens).toScheme ⟶ U).derivedRestrict.obj A ≅
      (X.homOfLE inf_le_right : (U ⊓ V : X.Opens).toScheme ⟶ V).derivedRestrict.obj B) :
    biprod.inl ≫ gluingTwoOpensMap U V A B φ =
      ((X.homOfLE inf_le_left).totalDirectImageRestrict U.ι (U ⊓ V).ι
        (X.homOfLE_ι inf_le_left)).app A ≫ (U ⊓ V).ι.totalDirectImage.map φ.hom :=
  biprod.inl_desc _ _

/-- On the summand $`Rj_{V*} B`, the map {name}`gluingTwoOpensMap` is minus the restriction map to
$`U \cap V`. -/
@[reassoc (attr := simp)]
lemma inr_gluingTwoOpensMap (A : DerivedCategory U.toScheme.Modules)
    (B : DerivedCategory V.toScheme.Modules)
    (φ : (X.homOfLE inf_le_left : (U ⊓ V : X.Opens).toScheme ⟶ U).derivedRestrict.obj A ≅
      (X.homOfLE inf_le_right : (U ⊓ V : X.Opens).toScheme ⟶ V).derivedRestrict.obj B) :
    biprod.inr ≫ gluingTwoOpensMap U V A B φ =
      -((X.homOfLE inf_le_right).totalDirectImageRestrict V.ι (U ⊓ V).ι
        (X.homOfLE_ι inf_le_right)).app B :=
  biprod.inr_desc _ _

variable {U V} {A : DerivedCategory U.toScheme.Modules} {B : DerivedCategory V.toScheme.Modules}
  {φ : (X.homOfLE inf_le_left : (U ⊓ V : X.Opens).toScheme ⟶ U).derivedRestrict.obj A ≅
    (X.homOfLE inf_le_right : (U ⊓ V : X.Opens).toScheme ⟶ V).derivedRestrict.obj B}
  {K : DerivedCategory X.Modules} {k : K ⟶ U.ι.totalDirectImage.obj A ⊞ V.ι.totalDirectImage.obj B}

/-- If {lean}`k ≫ gluingTwoOpensMap U V A B φ = 0`, the morphisms $`K|_U \longrightarrow A` and
$`K|_V \longrightarrow B` induced by {lean}`k` and the derived counits are compatible with {lean}`φ`
on $`U \cap V`. -/
private lemma derivedRestrict_map_comp_hom_eq (hk : k ≫ gluingTwoOpensMap U V A B φ = 0) :
    (X.homOfLE inf_le_left : (U ⊓ V : X.Opens).toScheme ⟶ U).derivedRestrict.map
        (U.ι.derivedRestrict.map (k ≫ biprod.fst) ≫
          (U.ι.totalDirectImageCompDerivedRestrictIso).hom.app A) ≫ φ.hom =
      ((X.homOfLE inf_le_left).derivedRestrictComp U.ι (U ⊓ V).ι
          (X.homOfLE_ι inf_le_left)).hom.app K ≫
        ((X.homOfLE inf_le_right).derivedRestrictComp V.ι (U ⊓ V).ι
          (X.homOfLE_ι inf_le_right)).inv.app K ≫
          (X.homOfLE inf_le_right : (U ⊓ V : X.Opens).toScheme ⟶ V).derivedRestrict.map
            (V.ι.derivedRestrict.map (k ≫ biprod.snd) ≫
              (V.ι.totalDirectImageCompDerivedRestrictIso).hom.app B) := by
  have h₀ : k ≫ biprod.fst ≫ ((X.homOfLE inf_le_left).totalDirectImageRestrict U.ι (U ⊓ V).ι
        (X.homOfLE_ι inf_le_left)).app A ≫ (U ⊓ V).ι.totalDirectImage.map φ.hom =
      k ≫ biprod.snd ≫ ((X.homOfLE inf_le_right).totalDirectImageRestrict V.ι (U ⊓ V).ι
        (X.homOfLE_ι inf_le_right)).app B := by
    rw [← Category.id_comp (gluingTwoOpensMap U V A B φ), ← biprod.total] at hk
    simpa only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      inl_gluingTwoOpensMap, inr_gluingTwoOpensMap, Preadditive.comp_neg, add_neg_eq_zero] using hk
  have cU := ((X.homOfLE inf_le_left).derivedRestrictComp U.ι (U ⊓ V).ι
    (X.homOfLE_ι inf_le_left)).hom.naturality (k ≫ biprod.fst)
  have cV := ((X.homOfLE inf_le_right).derivedRestrictComp V.ι (U ⊓ V).ι
    (X.homOfLE_ι inf_le_right)).inv.naturality (k ≫ biprod.snd)
  have εφ := ((U ⊓ V).ι.totalDirectImageCompDerivedRestrictIso).hom.naturality φ.hom
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at cU cV εφ
  rw [(X.homOfLE inf_le_left).derivedRestrict.map_comp,
    (X.homOfLE inf_le_right).derivedRestrict.map_comp, Category.assoc]
  have e : (X.homOfLE inf_le_left).derivedRestrict.map
      (U.ι.derivedRestrict.map (k ≫ biprod.fst)) =
      ((X.homOfLE inf_le_left).derivedRestrictComp U.ι (U ⊓ V).ι
        (X.homOfLE_ι inf_le_left)).hom.app K ≫ (U ⊓ V).ι.derivedRestrict.map (k ≫ biprod.fst) ≫
        ((X.homOfLE inf_le_left).derivedRestrictComp U.ι (U ⊓ V).ι
          (X.homOfLE_ι inf_le_left)).inv.app _ := by
    rw [← reassoc_of% cU]
    simp
  rw [e]
  simp only [Category.assoc]
  rw [← Scheme.Hom.derivedRestrict_map_totalDirectImageRestrict_app_assoc, ← εφ,
    ← reassoc_of% cV, ← Scheme.Hom.derivedRestrict_map_totalDirectImageRestrict_app]
  simp only [← Functor.map_comp_assoc, Category.assoc]
  rw [h₀]

variable (U V) in
/-- *Gluing of objects of $`D(\mathcal{O}_X)` along two opens* (\[Stacks, Lemma 20.45.1\]): for
opens {lean}`U` and {lean}`V` of a scheme {lean}`X`, objects $`A \in D(\mathcal{O}_U)` and
$`B \in D(\mathcal{O}_V)` and an isomorphism $`\varphi : A|_{U\cap V} \cong B|_{U\cap V}`, there are
$`K \in D(\mathcal{O}_X)` and isomorphisms $`\alpha : K|_U \cong A` and $`\beta : K|_V \cong B` that
are compatible with {lean}`φ` on $`U \cap V`, together with a distinguished triangle
$`K \longrightarrow Rj_{U*} A \oplus Rj_{V*} B \longrightarrow Rj_{U\cap V*} (B|_{U\cap V}) \longrightarrow K[1]`
whose second morphism is {name}`TauCeti.AlgebraicGeometry.Coherent.gluingTwoOpensMap`. The
isomorphisms $`\alpha` and $`\beta` are induced by the first morphism of the triangle and the
derived counits {name}`Scheme.Hom.totalDirectImageCompDerivedRestrictIso`. When
$`U \sqcup V = \top`, $`K` glues {lean}`A` and {lean}`B`; in general its restriction to
$`U \sqcup V` does. -/
theorem exists_derivedGluing_two_opens (A : DerivedCategory U.toScheme.Modules)
    (B : DerivedCategory V.toScheme.Modules)
    (φ : (X.homOfLE inf_le_left : (U ⊓ V : X.Opens).toScheme ⟶ U).derivedRestrict.obj A ≅
      (X.homOfLE inf_le_right : (U ⊓ V : X.Opens).toScheme ⟶ V).derivedRestrict.obj B) :
    ∃ (K : DerivedCategory X.Modules)
      (k : K ⟶ U.ι.totalDirectImage.obj A ⊞ V.ι.totalDirectImage.obj B)
      (δ : (U ⊓ V).ι.totalDirectImage.obj
        ((X.homOfLE inf_le_right : (U ⊓ V : X.Opens).toScheme ⟶ V).derivedRestrict.obj B) ⟶
          K⟦(1 : ℤ)⟧)
      (α : U.ι.derivedRestrict.obj K ≅ A) (β : V.ι.derivedRestrict.obj K ≅ B),
      Triangle.mk k (gluingTwoOpensMap U V A B φ) δ ∈ distTriang _ ∧
      α.hom = U.ι.derivedRestrict.map (k ≫ biprod.fst) ≫
        (U.ι.totalDirectImageCompDerivedRestrictIso).hom.app A ∧
      β.hom = V.ι.derivedRestrict.map (k ≫ biprod.snd) ≫
        (V.ι.totalDirectImageCompDerivedRestrictIso).hom.app B ∧
      (X.homOfLE inf_le_left : (U ⊓ V : X.Opens).toScheme ⟶ U).derivedRestrict.map α.hom ≫
          φ.hom =
        ((X.homOfLE inf_le_left).derivedRestrictComp U.ι (U ⊓ V).ι
            (X.homOfLE_ι inf_le_left)).hom.app K ≫
          ((X.homOfLE inf_le_right).derivedRestrictComp V.ι (U ⊓ V).ι
            (X.homOfLE_ι inf_le_right)).inv.app K ≫
            (X.homOfLE inf_le_right : (U ⊓ V : X.Opens).toScheme ⟶ V).derivedRestrict.map
              β.hom := by
  obtain ⟨K, k, δ, hT⟩ := distinguished_cocone_triangle₁ (gluingTwoOpensMap U V A B φ)
  -- Restricted to `U`, `gluingTwoOpensMap` is invertible on the summand `Rj_{V*} B`, and
  -- restricted to `V` on the summand `Rj_{U*} A`, by base change of restriction maps.
  have := isIso_derivedRestrict_map_totalDirectImageRestrict_app (U := U)
    (inf_le_right : U ⊓ V ≤ V) le_rfl B
  have := isIso_derivedRestrict_map_totalDirectImageRestrict_app (U := V)
    (inf_le_left : U ⊓ V ≤ U) (le_of_eq (inf_comm V U)) A
  have : IsIso (U.ι.derivedRestrict.map (biprod.inr ≫ gluingTwoOpensMap U V A B φ)) := by
    rw [inr_gluingTwoOpensMap, Functor.map_neg]
    infer_instance
  have : IsIso (V.ι.derivedRestrict.map (biprod.inl ≫ gluingTwoOpensMap U V A B φ)) := by
    rw [inl_gluingTwoOpensMap, Functor.map_comp]
    infer_instance
  have := U.ι.derivedRestrict.isIso_map_comp_biprod_fst hT
  have := V.ι.derivedRestrict.isIso_map_comp_biprod_snd hT
  exact ⟨K, k, δ, asIso (U.ι.derivedRestrict.map (k ≫ biprod.fst)) ≪≫
    (U.ι.totalDirectImageCompDerivedRestrictIso).app A,
    asIso (V.ι.derivedRestrict.map (k ≫ biprod.snd)) ≪≫
    (V.ι.totalDirectImageCompDerivedRestrictIso).app B, hT, rfl, rfl,
    derivedRestrict_map_comp_hom_eq (comp_distTriang_mor_zero₁₂ _ hT)⟩

end TauCeti.AlgebraicGeometry.Coherent
