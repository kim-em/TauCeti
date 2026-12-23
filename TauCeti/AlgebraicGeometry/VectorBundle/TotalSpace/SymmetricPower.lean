/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.SymmetricPower.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Points of the total space of a symmetric-power bundle

For a finite locally free sheaf $`E` on a scheme $`X` and $`n : \mathbb{N}`, the symmetric power
$`\operatorname{Sym}^n E` is finite locally free, so it has a geometric total space
$`\mathbb{V}(\operatorname{Sym}^n E) = \operatorname{Spec}_X(\operatorname{Sym}((\operatorname{Sym}^n E)^\vee))`.
This file identifies its points: for a scheme $`q : T \longrightarrow X` over $`X`, morphisms
$`T \longrightarrow \mathbb{V}(\operatorname{Sym}^n E)` over $`X` correspond to global sections
$`\mathcal{O}_T \longrightarrow \operatorname{Sym}^n(q^* E)` of the symmetric power of the
pulled-back sheaf
({forward (full := TauCeti.AlgebraicGeometry.totalSpaceSymmetricPowerHomEquiv)}`totalSpaceSymmetricPowerHomEquiv`).
The correspondence is natural in the bundle: the map of total spaces induced by
$`\operatorname{Sym}^n a` acts on points as $`\operatorname{Sym}^n(q^* a)` acts on sections
({forward (full := TauCeti.AlgebraicGeometry.totalSpaceSymmetricPowerHomEquiv_comp_map)}`totalSpaceSymmetricPowerHomEquiv_comp_map`).

The bijection combines the section-valued universal property
{forward_lean (ns := TauCeti.AlgebraicGeometry)}`totalSpaceHomEquiv` of the total space with the
base-change isomorphism $`q^*(\operatorname{Sym}^n E) \cong \operatorname{Sym}^n(q^* E)`
({name (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackSymmetricPowerIso)}`FiniteLocallyFreeSheaf.pullbackSymmetricPowerIso`).

Here $`\mathbb{V}(E)` means $`\operatorname{Spec}_X(\operatorname{Sym} E^\vee)`, covariantly in the
sheaf of sections $`E`; see {name}`TauCeti.AlgebraicGeometry.totalSpaceScheme`. In the convention
$`V(F) = \operatorname{Spec}_X(\operatorname{Sym} F)` of the references,
$`\mathbb{V}(\operatorname{Sym}^n E)` is $`V((\operatorname{Sym}^n E)^\vee)`.

## References

* A. Grothendieck, J. Dieudonné, _Éléments de géométrie algébrique II_, 1.7.
* The Stacks Project, [Tag 01M1](https://stacks.math.columbia.edu/tag/01M1).
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

noncomputable section

variable {X : Scheme.{u}}

/-- *Points of the symmetric-power bundle are sections of the symmetric power.* For a finite locally
free sheaf {lean}`E` on {lean}`X`, $`n : \mathbb{N}` and a scheme $`q : T \longrightarrow X` over
{lean}`X`, morphisms $`T \longrightarrow \mathbb{V}(\operatorname{Sym}^n E)` over {lean}`X`
correspond to global sections $`\mathcal{O}_T \longrightarrow \operatorname{Sym}^n(q^* E)`. -/
def totalSpaceSymmetricPowerHomEquiv (n : ℕ) (E : FiniteLocallyFreeSheaf X) (T : Over X) :
    (T ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((totalSpaceScheme X).obj ((symmetricPower X n).obj E))) ≃
      (𝟙_ T.left.Modules ⟶ ((symmetricPower T.left n).obj ((pullback T.hom).obj E)).obj) :=
  (totalSpaceHomEquiv ((symmetricPower X n).obj E) T).trans
    ((Iso.refl _).homCongr (eqToIso (pullback_obj_obj T.hom _).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree T.left).ι.mapIso
        ((pullbackSymmetricPowerIso T.hom n).app E)))

/-- The section of $`\operatorname{Sym}^n(q^* E)` of a point
$`t : T \longrightarrow \mathbb{V}(\operatorname{Sym}^n E)` is its section of
$`q^*(\operatorname{Sym}^n E)`, carried across the base-change isomorphism
$`q^*(\operatorname{Sym}^n E) \cong \operatorname{Sym}^n(q^* E)`. -/
theorem totalSpaceSymmetricPowerHomEquiv_apply (n : ℕ) (E : FiniteLocallyFreeSheaf X)
    (T : Over X) (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((totalSpaceScheme X).obj ((symmetricPower X n).obj E))) :
    totalSpaceSymmetricPowerHomEquiv n E T t =
      totalSpaceHomEquiv ((symmetricPower X n).obj E) T t ≫
        eqToHom (pullback_obj_obj T.hom _).symm ≫
          ((pullbackSymmetricPowerIso T.hom n).hom.app E).hom :=
  -- Unfolding the bijection leaves the identity of the conjugation by `Iso.refl`.
  Category.id_comp (totalSpaceHomEquiv ((symmetricPower X n).obj E) T t ≫
    eqToHom (pullback_obj_obj T.hom _).symm ≫ ((pullbackSymmetricPowerIso T.hom n).hom.app E).hom)

/-- The point of $`\mathbb{V}(\operatorname{Sym}^n E)` of a section {lean}`s` of
$`\operatorname{Sym}^n(q^* E)` is the point whose section of $`q^*(\operatorname{Sym}^n E)` is
{lean}`s` read through the inverse base-change isomorphism. -/
theorem totalSpaceSymmetricPowerHomEquiv_symm_apply (n : ℕ) (E : FiniteLocallyFreeSheaf X)
    (T : Over X)
    (s : 𝟙_ T.left.Modules ⟶ ((symmetricPower T.left n).obj ((pullback T.hom).obj E)).obj) :
    (totalSpaceSymmetricPowerHomEquiv n E T).symm s =
      (totalSpaceHomEquiv ((symmetricPower X n).obj E) T).symm
        (s ≫ ((pullbackSymmetricPowerIso T.hom n).inv.app E).hom ≫
          eqToHom (pullback_obj_obj T.hom _)) :=
  congrArg (totalSpaceHomEquiv ((symmetricPower X n).obj E) T).symm
    (Category.id_comp (s ≫ ((pullbackSymmetricPowerIso T.hom n).inv.app E).hom ≫
      eqToHom (pullback_obj_obj T.hom _)))

/-- *Naturality in the vector bundle.* Composing a point of $`\mathbb{V}(\operatorname{Sym}^n E)`
with the map of total spaces induced by $`\operatorname{Sym}^n a`, for $`a : E \longrightarrow F`,
corresponds to applying $`\operatorname{Sym}^n(q^* a)` to its section of
$`\operatorname{Sym}^n(q^* E)`. -/
theorem totalSpaceSymmetricPowerHomEquiv_comp_map (n : ℕ) {E F : FiniteLocallyFreeSheaf X}
    (a : E ⟶ F) (T : Over X) (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((totalSpaceScheme X).obj ((symmetricPower X n).obj E))) :
    totalSpaceSymmetricPowerHomEquiv n F T (t ≫ (MorphismProperty.Over.forget _ _ X).map
        ((totalSpaceScheme X).map ((symmetricPower X n).map a))) =
      totalSpaceSymmetricPowerHomEquiv n E T t ≫
        ((symmetricPower T.left n).map ((pullback T.hom).map a)).hom := by
  rw [totalSpaceSymmetricPowerHomEquiv_apply, totalSpaceSymmetricPowerHomEquiv_apply,
    totalSpaceHomEquiv_comp_map]
  -- The base-change isomorphism is natural in the bundle.
  have h := congrArg InducedCategory.Hom.hom
    ((pullbackSymmetricPowerIso T.hom n).hom.naturality a)
  simp only [Functor.comp_map, ObjectProperty.FullSubcategory.comp_hom, pullback_map_hom,
    Category.assoc] at h
  simp only [Category.assoc]
  rw [← h, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end

end TauCeti.AlgebraicGeometry
