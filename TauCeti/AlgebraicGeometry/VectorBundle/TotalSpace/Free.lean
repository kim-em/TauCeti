/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Free-bundle maps act on section vectors by matrices

For a finite type $`I` and a scheme $`q : T \longrightarrow X` over $`X`, a point
$`t : T \longrightarrow \mathbb{V}(\mathcal{O}_X^I)` over $`X` of the geometric total space
$`\mathbb{V}(\mathcal{O}_X^I) = \operatorname{Spec}_X(\operatorname{Sym}((\mathcal{O}_X^I)^\vee))`
of the free bundle has a section $`\mathcal{O}_T \longrightarrow q^* \mathcal{O}_X^I`
({forward_lean (ns := TauCeti.AlgebraicGeometry)}`totalSpaceHomEquiv`), and through Mathlib's
identification $`q^* \mathcal{O}_X^I \cong \mathcal{O}_T^I`
({name}`SheafOfModules.pullbackObjFreeIso`) this section has a coordinate vector
$`I \to \Gamma(T, \top)`
({name (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.unitHomFreeEquiv)}`FiniteLocallyFreeSheaf.unitHomFreeEquiv`).

A morphism of free bundles $`\mathcal{O}_X^I \longrightarrow \mathcal{O}_X^J` with matrix $`A` over
$`\Gamma(X, \mathcal{O}_X)`
({name (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.freeMatrixHom)}`FiniteLocallyFreeSheaf.freeMatrixHom`)
acts on these section vectors over $`T` by the matrix obtained by pulling back every entry of $`A`
along $`q`
({forward (full := TauCeti.AlgebraicGeometry.unitHomFreeEquiv_totalSpaceHomEquiv_comp_map)}`unitHomFreeEquiv_totalSpaceHomEquiv_comp_map`).

## References

* The Stacks Project, [Tag 01M1](https://stacks.math.columbia.edu/tag/01M1).
* A. Grothendieck, J. Dieudonné, _Éléments de géométrie algébrique II_, 1.7.
-/

public section

open CategoryTheory Matrix

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

noncomputable section

variable {X : Scheme.{u}}

/-- *Free-bundle maps act on section vectors by matrices.* For a matrix {lean}`A` over
$`\Gamma(X, \mathcal{O}_X)` and a scheme $`q : T \longrightarrow X` over {lean}`X`, composing a
point of $`\mathbb{V}(\mathcal{O}_X^I)` with the map of total spaces induced by the morphism
$`\mathcal{O}_X^I \longrightarrow \mathcal{O}_X^J` of matrix {lean}`A` multiplies the coordinate
vector of its section of $`q^* \mathcal{O}_X^I \cong \mathcal{O}_T^I` by the matrix obtained by
pulling back every entry of {lean}`A` along $`q`. -/
theorem unitHomFreeEquiv_totalSpaceHomEquiv_comp_map {I J : Type u} [Fintype I] [Fintype J]
    (A : Matrix J I Γ(X, ⊤)) (T : Over X)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (free X I))) :
    unitHomFreeEquiv T.left J (totalSpaceHomEquiv (free X J) T
        (t ≫ (MorphismProperty.Over.forget _ _ X).map
          ((totalSpaceScheme X).map (freeMatrixHom A))) ≫
        (SheafOfModules.pullbackObjFreeIso T.hom.toRingCatSheafHom J).hom) =
      A.map T.hom.appTop *ᵥ unitHomFreeEquiv T.left I (totalSpaceHomEquiv (free X I) T t ≫
        (SheafOfModules.pullbackObjFreeIso T.hom.toRingCatSheafHom I).hom) := by
  rw [totalSpaceHomEquiv_comp_map]
  -- Pulling back the matrix morphism along `q` gives the pulled-back matrix. The composite with
  -- Mathlib's `pullbackObjFreeIso` is not reducibly a composite in `T.left.Modules`, so
  -- `rw [Category.assoc]` finds no match and it is rewritten by `Eq.trans`.
  exact (congrArg (unitHomFreeEquiv T.left J) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (pullback_map_freeMatrixHom_comp_pullbackObjFreeIso_hom T.hom A)).trans
      (Category.assoc _ _ _).symm))).trans (unitHomFreeEquiv_comp_freeMatrixHom _ _)

end

end TauCeti.AlgebraicGeometry
