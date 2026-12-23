/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import TauCeti.Analysis.InnerProductSpace.Category.Basic
public import TauCeti.CategoryTheory.Dagger.Monoidal

set_option doc.verso true

/-!
# The tensor category of finite-dimensional Hilbert spaces

Finite-dimensional Hilbert spaces form a monoidal category under the algebraic tensor product
$`E \otimes_{\Bbbk} F`, with Mathlib's inner product
$`\langle x \otimes y, x' \otimes y' \rangle = \langle x, x' \rangle \langle y, y' \rangle` and unit
$`\Bbbk`.
Tensor products of arrows are Mathlib's {name}`TensorProduct.mapL`, and the associator and
unitors are Mathlib's linear isometric equivalences {name}`TensorProduct.assocIsometry`,
{name}`TensorProduct.lidIsometry` and {name}`TensorProduct.ridIsometry`. No completion is needed,
since algebraic tensor products of finite-dimensional spaces are finite-dimensional.

The monoidal structure is induced along the faithful forgetful functor
{name}`TauCeti.FDHilbertCat.forgetToModule` to the category {name}`ModuleCat` of
$`\Bbbk`-modules, which is therefore monoidal with identity
comparison morphisms ({forward}`TauCeti.FDHilbertCat.forgetToModule_μ`).
The structure is bilinear, the dagger (the Hilbert adjoint) commutes with tensor products of
arrows, and the coherence isomorphisms are unitary. Over $`\mathbb{C}` this makes
{lean}`TauCeti.FDHilbertCat ℂ` a $`C^*`-tensor category, the target category $`\mathrm{Hilb}_f`
of unitary fiber functors.

## Main declarations

* {forward}`TauCeti.FDHilbertCat.instMonoidalCategory`: the tensor product of finite-dimensional
  Hilbert spaces, with {forward}`TauCeti.FDHilbertCat.tensorHom_hom` and the coherence formulas
  {forward}`TauCeti.FDHilbertCat.associator_hom_hom`,
  {forward}`TauCeti.FDHilbertCat.leftUnitor_hom_hom` and
  {forward}`TauCeti.FDHilbertCat.rightUnitor_hom_hom`.
* {forward}`TauCeti.FDHilbertCat.forgetToModule_ε`,
  {forward}`TauCeti.FDHilbertCat.forgetToModule_μ`:
  the forgetful functor to the category {name}`ModuleCat` of $`\Bbbk`-modules is monoidal with
  identity comparison morphisms.
* {forward}`TauCeti.FDHilbertCat.instDaggerMonoidalCategory`: dagger compatibility of the tensor
  product.

## References

* S. Neshveyev and L. Tuset, _Compact Quantum Groups and Their Representation Categories_,
  Cours Spécialisés 20, Société Mathématique de France (2013), §2.1, Example 2.1.2.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

universe u

namespace TauCeti.FDHilbertCat

variable {𝕜 : Type u} [RCLike 𝕜]

/-! # The monoidal structure -/

/-- The tensor operations on finite-dimensional Hilbert spaces: Mathlib's Hilbert tensor product,
tensor products of continuous linear maps, and its coherence isometries. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct (FDHilbertCat.{u, u} 𝕜) where
  tensorObj X Y := of 𝕜 (X ⊗[𝕜] Y)
  whiskerLeft X _ _ f := ObjectProperty.homMk ((f.hom : _ →L[𝕜] _).lTensor X)
  whiskerRight f Y := ObjectProperty.homMk ((f.hom : _ →L[𝕜] _).rTensor Y)
  tensorHom f g := ObjectProperty.homMk (mapL (f.hom : _ →L[𝕜] _) (g.hom : _ →L[𝕜] _))
  tensorUnit := of 𝕜 𝕜
  associator X Y Z := (assocIsometry 𝕜 X Y Z).toFDHilbertCatIso
  leftUnitor X := (lidIsometry 𝕜 X).toFDHilbertCatIso
  rightUnitor X := (ridIsometry 𝕜 X).toFDHilbertCatIso

section Formulas

variable (X Y Z : FDHilbertCat.{u, u} 𝕜)

/-- The tensor product of two finite-dimensional Hilbert spaces is their Hilbert tensor product. -/
@[simp] theorem tensorObj_carrier : ((X ⊗ Y : FDHilbertCat.{u, u} 𝕜) : Type u) = (X ⊗[𝕜] Y) :=
  (rfl)

/-- The tensor unit is the scalar field. -/
@[simp] theorem tensorUnit_carrier : ((𝟙_ (FDHilbertCat.{u, u} 𝕜)) : Type u) = 𝕜 := (rfl)

variable {X Y Z}

/-- Left whiskering is {name}`ContinuousLinearMap.lTensor`. -/
@[simp] theorem whiskerLeft_hom {Y₁ Y₂ : FDHilbertCat.{u, u} 𝕜} (f : Y₁ ⟶ Y₂) :
    (X ◁ f).hom = (f.hom : Y₁ →L[𝕜] Y₂).lTensor X := (rfl)

/-- Right whiskering is {name}`ContinuousLinearMap.rTensor`. -/
@[simp] theorem whiskerRight_hom {X₁ X₂ : FDHilbertCat.{u, u} 𝕜} (f : X₁ ⟶ X₂) :
    (f ▷ Y).hom = (f.hom : X₁ →L[𝕜] X₂).rTensor Y := (rfl)

/-- The tensor product of arrows is {name}`TensorProduct.mapL`. -/
@[simp] theorem tensorHom_hom {X₁ Y₁ X₂ Y₂ : FDHilbertCat.{u, u} 𝕜} (f : X₁ ⟶ Y₁)
    (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).hom = mapL (f.hom : X₁ →L[𝕜] Y₁) (g.hom : X₂ →L[𝕜] Y₂) := (rfl)

/-- The associator is {name}`TensorProduct.assocIsometry`. -/
@[simp] theorem associator_hom_hom :
    (α_ X Y Z).hom.hom = (assocIsometry 𝕜 X Y Z : (X ⊗[𝕜] Y) ⊗[𝕜] Z →L[𝕜] _) :=
  LinearIsometryEquiv.toFDHilbertCatIso_hom_hom _

/-- The inverse associator is the inverse of {name}`TensorProduct.assocIsometry`. -/
@[simp] theorem associator_inv_hom :
    (α_ X Y Z).inv.hom = ((assocIsometry 𝕜 X Y Z).symm : X ⊗[𝕜] (Y ⊗[𝕜] Z) →L[𝕜] _) :=
  LinearIsometryEquiv.toFDHilbertCatIso_inv_hom _

/-- The left unitor is {name}`TensorProduct.lidIsometry`. -/
@[simp] theorem leftUnitor_hom_hom :
    (λ_ X).hom.hom = (lidIsometry 𝕜 X : 𝕜 ⊗[𝕜] X →L[𝕜] X) :=
  LinearIsometryEquiv.toFDHilbertCatIso_hom_hom _

/-- The inverse left unitor is the inverse of {name}`TensorProduct.lidIsometry`. -/
@[simp] theorem leftUnitor_inv_hom :
    (λ_ X).inv.hom = ((lidIsometry 𝕜 X).symm : X →L[𝕜] 𝕜 ⊗[𝕜] X) :=
  LinearIsometryEquiv.toFDHilbertCatIso_inv_hom _

/-- The right unitor is {name}`TensorProduct.ridIsometry`. -/
@[simp] theorem rightUnitor_hom_hom :
    (ρ_ X).hom.hom = (ridIsometry 𝕜 X : X ⊗[𝕜] 𝕜 →L[𝕜] X) :=
  LinearIsometryEquiv.toFDHilbertCatIso_hom_hom _

/-- The inverse right unitor is the inverse of {name}`TensorProduct.ridIsometry`. -/
@[simp] theorem rightUnitor_inv_hom :
    (ρ_ X).inv.hom = ((ridIsometry 𝕜 X).symm : X →L[𝕜] X ⊗[𝕜] 𝕜) :=
  LinearIsometryEquiv.toFDHilbertCatIso_inv_hom _

end Formulas

/-- The tensor category of finite-dimensional Hilbert spaces, induced along the forgetful functor
to {lean}`ModuleCat 𝕜`, which preserves the tensor operations on the nose. -/
instance instMonoidalCategory : MonoidalCategory (FDHilbertCat.{u, u} 𝕜) :=
  Monoidal.induced forgetToModule
    { μIso _ _ := Iso.refl _
      whiskerLeft_eq X _ _ _ := by ext1; exact ContinuousLinearMap.toLinearMap_lTensor (G := X) _
      whiskerRight_eq _ Y := by ext1; exact ContinuousLinearMap.toLinearMap_rTensor Y _
      tensorHom_eq _ _ := by ext1; exact TensorProduct.toLinearMap_mapL _ _
      εIso := Iso.refl _
      associator_eq _ _ _ := by
        ext1
        simp only [forgetToModule_map, associator_hom_hom]
        exact TensorProduct.ext (TensorProduct.ext rfl)
      leftUnitor_eq _ := by
        ext1
        simp only [forgetToModule_map, leftUnitor_hom_hom]
        exact TensorProduct.ext rfl
      rightUnitor_eq _ := by
        ext1
        simp only [forgetToModule_map, rightUnitor_hom_hom]
        exact TensorProduct.ext rfl }

/-- The forgetful functor to {lean}`𝕜`-modules is monoidal. -/
instance : (forgetToModule (𝕜 := 𝕜) : FDHilbertCat.{u, u} 𝕜 ⥤ _).Monoidal :=
  Monoidal.fromInducedMonoidal _ _

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The unit comparison of the forgetful functor is the identity. -/
@[simp] theorem forgetToModule_ε :
    ε (forgetToModule (𝕜 := 𝕜) : FDHilbertCat.{u, u} 𝕜 ⥤ _) = 𝟙 (ModuleCat.of 𝕜 𝕜) := (rfl)

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The inverse unit comparison of the forgetful functor is the identity. -/
@[simp] theorem forgetToModule_η :
    η (forgetToModule (𝕜 := 𝕜) : FDHilbertCat.{u, u} 𝕜 ⥤ _) = 𝟙 (ModuleCat.of 𝕜 𝕜) := (rfl)

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The tensor comparison of the forgetful functor is the identity. -/
@[simp] theorem forgetToModule_μ (X Y : FDHilbertCat.{u, u} 𝕜) :
    μ forgetToModule X Y = 𝟙 (ModuleCat.of 𝕜 (X ⊗[𝕜] Y)) := (rfl)

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The inverse tensor comparison of the forgetful functor is the identity. -/
@[simp] theorem forgetToModule_δ (X Y : FDHilbertCat.{u, u} 𝕜) :
    δ forgetToModule X Y = 𝟙 (ModuleCat.of 𝕜 (X ⊗[𝕜] Y)) := (rfl)

/-! # Linearity and dagger compatibility -/

instance : MonoidalPreadditive (FDHilbertCat.{u, u} 𝕜) :=
  monoidalPreadditive_of_faithful forgetToModule

instance : MonoidalLinear 𝕜 (FDHilbertCat.{u, u} 𝕜) :=
  MonoidalLinear.ofFaithful 𝕜 forgetToModule

/-- The Hilbert adjoint commutes with tensor products of arrows, and the associators and unitors
of {lean}`FDHilbertCat 𝕜` are unitary. -/
instance instDaggerMonoidalCategory : DaggerMonoidalCategory (FDHilbertCat.{u, u} 𝕜) where
  dagger_whiskerLeft X Y Z f := by
    have := FiniteDimensional.completeSpace 𝕜 (X ⊗[𝕜] Y)
    have := FiniteDimensional.completeSpace 𝕜 (X ⊗[𝕜] Z)
    ext1
    exact ContinuousLinearMap.adjoint_lTensor X _
  dagger_whiskerRight {X Z} f Y := by
    have := FiniteDimensional.completeSpace 𝕜 (X ⊗[𝕜] Y)
    have := FiniteDimensional.completeSpace 𝕜 (Z ⊗[𝕜] Y)
    ext1
    exact ContinuousLinearMap.adjoint_rTensor Y _
  isUnitary_associator X Y Z := LinearIsometryEquiv.isUnitary_toFDHilbertCatIso_hom _
  isUnitary_leftUnitor X := LinearIsometryEquiv.isUnitary_toFDHilbertCatIso_hom _
  isUnitary_rightUnitor X := LinearIsometryEquiv.isUnitary_toFDHilbertCatIso_hom _

end TauCeti.FDHilbertCat
