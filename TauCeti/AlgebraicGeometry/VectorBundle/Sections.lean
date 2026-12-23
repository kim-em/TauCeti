/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace

set_option doc.verso true

/-!
# Global sections of a geometric vector bundle

Sections of the structure morphism $`\mathbb{V}(E) \to X` correspond to global sections of the
finite locally free sheaf $`E`, expressed as maps $`\mathcal{O}_X \to E`. A geometric section is a
morphism from {name}`CategoryTheory.Over.mk` applied to the identity of $`X` in
{lean}`fun (X : AlgebraicGeometry.Scheme) => CategoryTheory.Over X`, so its defining equation is
part of its type. The correspondence is natural in $`E`: a bundle map acts on geometric sections by
composition and on sheaf sections by its underlying morphism of sheaves.

The construction specializes the section-valued universal property of the total space to $`X \to X`
and removes the identity pullback using
{name (full := AlgebraicGeometry.Scheme.Modules.pullbackId)}`Scheme.Modules.pullbackId`. The forward
and inverse formulas identify this normalization explicitly.

Here $`\mathbb{V}(E)` means $`\operatorname{Spec}_X(\operatorname{Sym} E^\vee)`, covariantly in the
sheaf of sections $`E`. The references instead write
$`V(F) = \operatorname{Spec}_X(\operatorname{Sym} F)`, so this is their $`V(E^\vee)`; its sections
are $`E^{\vee\vee} \cong E`.

## References

* The Stacks Project, [Tag 01M1](https://stacks.math.columbia.edu/tag/01M1).
* R. Hartshorne, _Algebraic Geometry_, Exercise II.5.18.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}}

/-- Sections of $`\mathbb{V}(E) \to X` are global sections $`\mathcal{O}_X \to E`. A section of the
scheme morphism is represented by a morphism in {lean}`Over X` from the identity of {lean}`X`. -/
def totalSpaceSectionEquiv (E : FiniteLocallyFreeSheaf X) :
    (Over.mk (𝟙 X) ⟶
      (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)) ≃
        (𝟙_ X.Modules ⟶ E.obj) :=
  (totalSpaceHomEquiv E (Over.mk (𝟙 X))).trans
    ((Iso.refl (𝟙_ X.Modules)).homCongr ((Scheme.Modules.pullbackId X).app E.obj))

/-- The sheaf section of a geometric section is obtained by identifying the identity
pullback of {lean}`E` with {lean}`E`. -/
theorem totalSpaceSectionEquiv_apply (E : FiniteLocallyFreeSheaf X)
    (s : Over.mk (𝟙 X) ⟶
      (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)) :
    totalSpaceSectionEquiv E s =
      totalSpaceHomEquiv E (Over.mk (𝟙 X)) s ≫ (Scheme.Modules.pullbackId X).hom.app E.obj := by
  simp only [totalSpaceSectionEquiv, Equiv.trans_apply, Iso.homCongr_apply,
    Iso.refl_inv, Category.id_comp, Iso.app_hom]

/-- A global sheaf section gives a point of the total space after transporting it to the
identity pullback of {lean}`E`. -/
theorem totalSpaceSectionEquiv_symm_apply (E : FiniteLocallyFreeSheaf X)
    (s : 𝟙_ X.Modules ⟶ E.obj) :
    (totalSpaceSectionEquiv E).symm s =
      (totalSpaceHomEquiv E (Over.mk (𝟙 X))).symm
        (s ≫ (Scheme.Modules.pullbackId X).inv.app E.obj) := by
  simp [totalSpaceSectionEquiv, Iso.homCongr]

-- Not a simp lemma: totalSpaceScheme_map already simplifies the map inside its left-hand side.
/-- A bundle map acts on geometric sections by composition and on sheaf sections by its
underlying morphism of sheaves. -/
theorem totalSpaceSectionEquiv_comp_map {E F : FiniteLocallyFreeSheaf X} (a : E ⟶ F)
    (s : Over.mk (𝟙 X) ⟶
      (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E)) :
    totalSpaceSectionEquiv F (s ≫ (MorphismProperty.Over.forget _ _ X).map
        ((totalSpaceScheme X).map a)) = totalSpaceSectionEquiv E s ≫ a.hom := by
  rw [totalSpaceSectionEquiv_apply, totalSpaceHomEquiv_comp_map, totalSpaceSectionEquiv_apply]
  exact (Category.assoc _ _ _).trans
    (congrArg (totalSpaceHomEquiv E (Over.mk (𝟙 X)) s ≫ ·)
      ((Scheme.Modules.pullbackId X).hom.naturality a.hom)) |>.trans
        (Category.assoc _ _ _).symm

/-- The geometric section associated to the image of a sheaf section is its composite with
the bundle map. -/
@[simp]
theorem totalSpaceSectionEquiv_symm_comp {E F : FiniteLocallyFreeSheaf X} (a : E ⟶ F)
    (s : 𝟙_ X.Modules ⟶ E.obj) :
    (totalSpaceSectionEquiv F).symm (s ≫ a.hom) =
      (totalSpaceSectionEquiv E).symm s ≫ (MorphismProperty.Over.forget _ _ X).map
        ((totalSpaceScheme X).map a) := by
  apply (totalSpaceSectionEquiv F).injective
  simp only [Equiv.apply_symm_apply, totalSpaceSectionEquiv_comp_map]

end

end TauCeti.AlgebraicGeometry
