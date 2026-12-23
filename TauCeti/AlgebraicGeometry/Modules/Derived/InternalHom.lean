/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Flat
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
public import TauCeti.Algebra.Homology.DerivedCategory.InternalHom.Adjunction
public import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution
public import TauCeti.AlgebraicGeometry.Modules.Derived.Tensor
import scripts.DocRoles

set_option doc.verso true

/-!
# The derived tensor–internal Hom adjunction on $`D(\mathcal{O}_X)`

For a scheme $`X`, the derived tensor product $`L \otimes^{L} -` on the unbounded derived category
$`D(\mathcal{O}_X)` of $`\mathcal{O}_X`-modules is left adjoint to the derived internal Hom
$`R\mathcal{H}om(L, -)`:

$`\operatorname{Hom}_{D(\mathcal{O}_X)}(L \otimes^{L} K, M) \simeq \operatorname{Hom}_{D(\mathcal{O}_X)}(K, R\mathcal{H}om(L, M))`

naturally in $`K` and $`M`, with no boundedness assumption
({forward}`TauCeti.AlgebraicGeometry.Coherent.derivedTensorInternalHomAdj`, Stacks, Lemma 20.42.1
(08DI)). Taking $`L = \mathcal{O}_X[0]` gives $`R\mathcal{H}om(\mathcal{O}_X[0], M) \cong M`
({forward}`TauCeti.AlgebraicGeometry.Coherent.derivedInternalHomStructureSheafIso`).

These are the general results {name}`TauCeti.derivedTensorInternalHomAdj` and
{name}`TauCeti.derivedInternalHomSingleUnitIso` for the closed symmetric monoidal Grothendieck
abelian category {name}`AlgebraicGeometry.Scheme.Modules` of $`X`, on which the derived tensor
product {name}`TauCeti.derivedTensor` of {name}`AlgebraicGeometry.Scheme.Modules` of $`X` exists by
{name}`TauCeti.AlgebraicGeometry.Coherent.isLeftDerivabilityStructure_kFlat_localizerMorphism`
({module}`TauCeti.AlgebraicGeometry.Modules.Derived.Tensor`). The separating family is the
extensions by zero $`j_! \mathcal{O}_U` of the structure sheaf of the opens $`U` of $`X`
({name}`SheafOfModules.isSeparating_freeYonedaFunctor`); they are flat, so tensoring with them
preserves acyclic complexes
({forward}`TauCeti.AlgebraicGeometry.Coherent.acyclic_tensorRight_of_ofObj_freeYonedaFunctor_obj`).
The lemmas {forward}`TauCeti.AlgebraicGeometry.Coherent.derivedTensorInternalHomAdj_eq` and
{forward}`TauCeti.AlgebraicGeometry.Coherent.derivedInternalHomStructureSheafIso_eq` identify the
two constructions with the general ones, so that their API (for instance
{name}`TauCeti.exists_derivedTensorInternalHomAdj_eq` and
{name}`TauCeti.derivedInternalHomSingleUnitIso_hom_app`) applies to them.

## References

* [Stacks Project, Lemma 20.42.1 (08DI)](https://stacks.math.columbia.edu/tag/08DI) and
  [Stacks Project, Section 21.35 (08J7)](https://stacks.math.columbia.edu/tag/08J7).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry

universe w u

namespace TauCeti.AlgebraicGeometry.Coherent

variable (X : Scheme.{u})

/-- Tensoring on the right with a member of the family of extensions by zero $`j_! \mathcal{O}_U` of
the structure sheaf of the opens $`U` of {lean}`X` preserves acyclic complexes, since these sheaves
are flat ({name}`HomologicalComplex.Acyclic.mapHomologicalComplex_tensorRight`). -/
lemma acyclic_tensorRight_of_ofObj_freeYonedaFunctor_obj (G : X.Modules)
    (hG : ObjectProperty.ofObj (SheafOfModules.freeYonedaFunctor X.ringCatSheaf).obj G)
    (E : CochainComplex X.Modules ℤ) (hE : E.Acyclic) :
    (((tensorRight G).mapHomologicalComplex _).obj E).Acyclic := by
  have : PreservesFiniteLimits (tensorLeft G) := by
    obtain ⟨U⟩ := hG
    exact SheafOfModules.preservesFiniteLimits_tensorLeft_freeYonedaFunctor_obj (R := X.sheaf) U
  exact hE.mapHomologicalComplex_tensorRight G

variable [HasDerivedCategory.{w} X.Modules]

/-- *The derived tensor–internal Hom adjunction on $`D(\mathcal{O}_X)`.* For an object {lean}`L` of
the unbounded derived category of $`\mathcal{O}_X`-modules, the derived tensor product
$`L \otimes^{L} -` is left adjoint to the derived internal Hom $`R\mathcal{H}om(L, -)`, so that
$`\operatorname{Hom}(L \otimes^{L} K, M) \simeq \operatorname{Hom}(K, R\mathcal{H}om(L, M))`
naturally in $`K` and $`M` (Stacks, Lemma 20.42.1 (08DI)). -/
def derivedTensorInternalHomAdj (L : DerivedCategory X.Modules) :
    (derivedTensor X.Modules).obj L ⊣ (derivedInternalHom X.Modules).obj (op L) :=
  -- `X.Modules` and the separating family are given explicitly: otherwise the category is read
  -- off the type of `SheafOfModules.isSeparating_freeYonedaFunctor` as the unfolded
  -- `SheafOfModules X.ringCatSheaf`, on which the instances for `X.Modules` are not found.
  TauCeti.derivedTensorInternalHomAdj (C := X.Modules)
    (S := ObjectProperty.ofObj (SheafOfModules.freeYonedaFunctor X.ringCatSheaf).obj)
    (SheafOfModules.isSeparating_freeYonedaFunctor _)
    (acyclic_tensorRight_of_ofObj_freeYonedaFunctor_obj X) (derivedTensor X.Modules)
    (derivedTensorCounit X.Modules) L

/-- {lean}`Coherent.derivedTensorInternalHomAdj X L` is the general adjunction
{name}`TauCeti.derivedTensorInternalHomAdj` for the separating family of the $`j_! \mathcal{O}_U`,
so that its API ({name}`TauCeti.exists_derivedTensorInternalHomAdj_eq`,
{name}`TauCeti.derivedTensorInternalHomAdjOfQuasiIso_homEquiv`) applies. -/
lemma derivedTensorInternalHomAdj_eq (L : DerivedCategory X.Modules) :
    derivedTensorInternalHomAdj X L =
      TauCeti.derivedTensorInternalHomAdj (C := X.Modules)
        (S := ObjectProperty.ofObj (SheafOfModules.freeYonedaFunctor X.ringCatSheaf).obj)
        (SheafOfModules.isSeparating_freeYonedaFunctor _)
        (acyclic_tensorRight_of_ofObj_freeYonedaFunctor_obj X) (derivedTensor X.Modules)
        (derivedTensorCounit X.Modules) L :=
  (rfl)

/-- The derived internal Hom $`R\mathcal{H}om(\mathcal{O}_X[0], -)` out of the structure sheaf
placed in degree $`0` is the identity functor of $`D(\mathcal{O}_X)`. -/
def derivedInternalHomStructureSheafIso :
    (derivedInternalHom X.Modules).obj
        (op ((DerivedCategory.singleFunctor X.Modules 0).obj (𝟙_ X.Modules))) ≅ 𝟭 _ :=
  derivedInternalHomSingleUnitIso X.Modules
    (S := ObjectProperty.ofObj (SheafOfModules.freeYonedaFunctor X.ringCatSheaf).obj)
    (SheafOfModules.isSeparating_freeYonedaFunctor _)
    (acyclic_tensorRight_of_ofObj_freeYonedaFunctor_obj X)

/-- {lean}`Coherent.derivedInternalHomStructureSheafIso X` is the general isomorphism
{name}`TauCeti.derivedInternalHomSingleUnitIso` for the separating family of the
$`j_! \mathcal{O}_U`, so that its components are given by
{name}`TauCeti.derivedInternalHomSingleUnitIso_hom_app` and
{name}`TauCeti.derivedInternalHomSingleUnitIso_inv_app`. -/
lemma derivedInternalHomStructureSheafIso_eq :
    derivedInternalHomStructureSheafIso X =
      derivedInternalHomSingleUnitIso X.Modules
        (S := ObjectProperty.ofObj (SheafOfModules.freeYonedaFunctor X.ringCatSheaf).obj)
        (SheafOfModules.isSeparating_freeYonedaFunctor _)
        (acyclic_tensorRight_of_ofObj_freeYonedaFunctor_obj X) :=
  (rfl)

end TauCeti.AlgebraicGeometry.Coherent
