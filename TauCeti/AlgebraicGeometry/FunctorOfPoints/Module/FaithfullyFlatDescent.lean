/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.BaseChange
public import TauCeti.CategoryTheory.Sites.Descent.DescentToCoalgebra.Equivalence
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import scripts.DocRoles

set_option doc.verso true

/-!
# Faithfully flat descent of modules

Let $`\varphi : A \longrightarrow B` be a faithfully flat map of commutative $`R`-algebras, that is,
a single-map cover $`\operatorname{Spec} B \longrightarrow \operatorname{Spec} A` of the affine test
category $`\operatorname{CommAlgCat}(R)^{\mathrm{op}}`. Descent data for the module pseudofunctor
along it are $`B`-modules $`N` with an isomorphism between the two pullbacks of $`N` to
$`B \otimes_A B` satisfying the cocycle condition. Pullback of $`A`-modules to such descent data is
an equivalence of categories
({forward}`TauCeti.CommAlgCat.moduleAdjFamily_comp_forget₁_isEquivalence_toDescentData_of_faithfullyFlat`).

The proof composes three existing results. Mathlib's comonadicity of extension of scalars along
faithfully flat ring maps
({name (scope := "Mathlib.Algebra.Category.ModuleCat.Descent")}`ModuleCat.comonadicExtendScalars`,
by Beck's theorem) identifies $`A`-modules with coalgebras for the comonad $`B \otimes_A -`. Since
$`\operatorname{moduleAdjFamily}(R)` satisfies base change along pushouts of algebras
({name}`TauCeti.CommAlgCat.moduleAdjFamily_hasPullbackBaseChange`), the general comparison
{name (full := CategoryTheory.Pseudofunctor.isEquivalence_toDescentData_iff_isEquivalence_comonadComparison)}`Pseudofunctor.isEquivalence_toDescentData_iff_isEquivalence_comonadComparison`
identifies descent data along a single map with these coalgebras.

## Main declarations

* {forward}`TauCeti.CommAlgCat.moduleAdjFamily_comp_forget₁_isEquivalence_toDescentData_of_faithfullyFlat`:
  effective descent of modules along a faithfully flat map, for the composite of
  {name}`TauCeti.CommAlgCat.moduleAdjFamily` (over $`R`) with
  {name}`CategoryTheory.Bicategory.Adj.forget₁`.
* {forward}`TauCeti.CommAlgCat.moduleAdjFamilyForgetStrongTrans`: the strong transformation with
  identity components from the composite of {name}`TauCeti.CommAlgCat.moduleAdjFamily` (over $`R`)
  with {name}`CategoryTheory.Bicategory.Adj.forget₁` to $`\operatorname{moduleFamily}(R)`.
* {forward}`TauCeti.CommAlgCat.moduleFamily_isEquivalence_toDescentData_of_faithfullyFlat`: the same
  descent statement for $`\operatorname{moduleFamily}(R)`, transported along it.
-/

public section

universe u

open CategoryTheory Opposite Bicategory ModuleCat Limits

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R]

/-- Faithfully flat descent of modules: along a faithfully flat map of commutative algebras
$`\varphi : A \longrightarrow B`, the functor from {lean}`A`-modules to descent data for
{lean}`moduleAdjFamily R` along the single-map cover {lean}`φ.op : op B ⟶ op A` is an equivalence.
-/
theorem moduleAdjFamily_comp_forget₁_isEquivalence_toDescentData_of_faithfullyFlat (J : Type*)
    [Unique J] {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (hφ : φ.hom.toRingHom.FaithfullyFlat) :
    (((moduleAdjFamily R).comp Adj.forget₁).toDescentData (fun _ : J ↦ φ.op)).IsEquivalence := by
  rw [Pseudofunctor.isEquivalence_toDescentData_iff_isEquivalence_comonadComparison
    (moduleAdjFamily R) moduleAdjFamily_hasPullbackBaseChange J φ.op]
  exact (comonadicExtendScalars hφ).eqv

/-- The strong transformation from {lean}`(moduleAdjFamily R).comp Adj.forget₁` to
{lean}`moduleFamily R` with identity components and identity naturality isomorphisms: the two
pseudofunctors have the same fibres, pullback functors, identity and composition isomorphisms. -/
noncomputable def moduleAdjFamilyForgetStrongTrans :
    Pseudofunctor.StrongTrans ((moduleAdjFamily R).comp Adj.forget₁) (moduleFamily R) where
  app _ := 𝟙 _
  naturality f := ρ_ _ ≪≫ Iso.refl _ ≪≫ (λ_ _).symm
  naturality_naturality η :=
    Pseudofunctor.naturality_naturality_of_locallyDiscrete ((moduleAdjFamily R).comp Adj.forget₁)
      (moduleFamily R) (fun _ ↦ 𝟙 _)
      (fun _ ↦ ρ_ _ ≪≫ Iso.refl _ ≪≫ (λ_ _).symm) η
  -- The bicategorical simp lemmas of `Cat` do not apply to these goals, whose objects are fibres
  -- of two different pseudofunctors, so each condition is restated on components.
  naturality_id S := by
    ext (M : ModuleCat.{u} S.as.unop.unop)
    change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ (extendScalarsId S.as.unop.unop).hom.app M =
      ((extendScalarsId S.as.unop.unop).hom.app M ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
    simp
  naturality_comp f g := by
    ext (M : ModuleCat.{u} _)
    change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
        (extendScalarsComp f.as.unop.unop.hom.toRingHom g.as.unop.unop.hom.toRingHom).hom.app M =
      ((extendScalarsComp f.as.unop.unop.hom.toRingHom g.as.unop.unop.hom.toRingHom).hom.app M ≫
        𝟙 _) ≫ 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫
          (extendScalars g.as.unop.unop.hom.toRingHom).map (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm

/-- The components of {name}`moduleAdjFamilyForgetStrongTrans` are identities. -/
@[simp]
lemma moduleAdjFamilyForgetStrongTrans_app (S : LocallyDiscrete ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) :
    moduleAdjFamilyForgetStrongTrans.app S = 𝟙 _ :=
  (rfl)

/-- Each component of {name}`moduleAdjFamilyForgetStrongTrans` is an equivalence of categories,
being the identity functor on {name}`ModuleCat`. -/
instance isEquivalence_moduleAdjFamilyForgetStrongTrans_app
    (S : LocallyDiscrete ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) :
    (moduleAdjFamilyForgetStrongTrans.app S).toFunctor.IsEquivalence :=
  inferInstanceAs (𝟭 (ModuleCat.{u} S.as.unop.unop)).IsEquivalence

/-- Faithfully flat descent of modules for {lean}`moduleFamily R`: along a faithfully flat map of
commutative algebras $`\varphi : A \longrightarrow B`, the functor from {lean}`A`-modules to descent
data along the single-map cover {lean}`φ.op` is an equivalence. -/
theorem moduleFamily_isEquivalence_toDescentData_of_faithfullyFlat (J : Type*) [Unique J]
    {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (hφ : φ.hom.toRingHom.FaithfullyFlat) :
    ((moduleFamily R).toDescentData (fun _ : J ↦ φ.op)).IsEquivalence := by
  have h := Pseudofunctor.isEquivalence_toDescentData_iff_of_isEquivalence
    moduleAdjFamilyForgetStrongTrans (fun _ : J ↦ φ.op)
    (fun _ ↦ inferInstance)
  exact h.1 (moduleAdjFamily_comp_forget₁_isEquivalence_toDescentData_of_faithfullyFlat J φ hφ)

end TauCeti.CommAlgCat
