/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral classes with values in {lean}`ULift ℤ`

Integral Euler and Chern classes, such as
{name (scope := "TauCeti.Topology.VectorBundle.Orientation.EulerClass")}`TauCeti.VectorBundleOrientation.eulerClass`,
are formed with singular chain coefficients and cochain values both {lean}`ULift ℤ`, and they are
multiplied by the cup product along the multiplication {lean}`ModuleCat.uliftTensorSelfIso ℤ` of
{lean}`ULift ℤ`, as in the Whitney product formula
{name (scope := "TauCeti.Topology.VectorBundle.Orientation.Whitney")}`TauCeti.VectorBundleOrientation.eulerClass_prod`.
The integral cohomology {name}`TopCat.integralCohomology`, which pairs with fundamental classes,
takes its cochain values in $`\mathbb{Z}` instead, and is multiplied by the integral cup product
{name}`TopCat.integralCup`.

The two are identified by changing the cochain values along the isomorphism {lean}`ULift ℤ ≅ ℤ`
({name}`TopCat.singularCohomologyValueIso` for {name}`TauCeti.integralCoeffIso`). This file shows
that the identification is multiplicative: it carries the cup product along the multiplication of
{lean}`ULift ℤ` to the integral cup product
({forward}`TopCat.singularCohomologyValueMap_integralCoeffIso_hom_singularCup`) and the class of the
constant cocycle $`1` to the unit class {name}`TopCat.integralCohomologyOne`
({forward}`TopCat.singularCohomologyValueMap_integralCoeffIso_hom_homologyπ_constSingularCocycle`).

Composed with {name}`TopCat.integralCohomologyEquiv`, which carries the integral cup product to the
cup product with unit coefficients, this gives the equivalence
{forward}`TopCat.uliftIntegralCohomologyEquiv` reading classes with values in {lean}`ULift ℤ` in
unit coefficients. It carries the cup product along the multiplication of {lean}`ULift ℤ` to the cup
product along the left unitor ({forward}`TopCat.uliftIntegralCohomologyEquiv_singularCup`) and the
class of the constant cocycle $`1` to the unit class
({forward}`TopCat.uliftIntegralCohomologyEquiv_homologyπ_constSingularCocycle`), so products of
classes with values in {lean}`ULift ℤ` can be computed in the cohomology ring with unit coefficients
{name (scope := "TauCeti.AlgebraicTopology.Cohomology.Cup.Ring")}`TopCat.evenSingularCohomologyGCommRing`.

## Main definitions

* {forward}`TopCat.uliftIntegralCohomologyEquiv`: classes with values in {lean}`ULift ℤ` read in
  unit coefficients.

## Main results

* {forward}`TopCat.singularCohomologyValueMap_integralCoeffIso_hom_singularCup`: changing the
  cochain values along {lean}`ULift ℤ ≅ ℤ` carries the cup product along the multiplication of
  {lean}`ULift ℤ` to the integral cup product.
* {forward}`TopCat.singularCohomologyValueMap_integralCoeffIso_hom_homologyπ_constSingularCocycle`:
  it sends the class of the constant cocycle $`1` to the unit class.
* {forward}`TopCat.uliftIntegralCohomologyEquiv_singularCup`,
  {forward}`TopCat.uliftIntegralCohomologyEquiv_homologyπ_constSingularCocycle`: reading in unit
  coefficients is multiplicative and preserves the unit.
* {forward}`TopCat.uliftIntegralCohomologyEquiv_naturality`: reading in unit coefficients commutes
  with the maps induced by continuous maps.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti

-- Integral cup products need `ModuleCat ℤ` to be monoidal linear over `ℤ` for the `ℤ`-linear
-- structure found by instance search.
attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TopCat

variable (X : TopCat.{0})

/-- *Changing the values to $`\mathbb{Z}` is multiplicative.* Changing the cochain values along
{lean}`ULift ℤ ≅ ℤ` carries the cup product along the multiplication of {lean}`ULift ℤ`
({name}`ModuleCat.uliftTensorSelfIso`) to the integral cup product {name}`TopCat.integralCup`. -/
theorem singularCohomologyValueMap_integralCoeffIso_hom_singularCup (p q n : ℕ) (h : p + q = n)
    (a : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) p)
    (b : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) q) :
    X.singularCohomologyValueMap ℤ integralCoeffIso.hom n
        (X.singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom
          p q n h a b) =
      X.integralCup p q n h (X.singularCohomologyValueMap ℤ integralCoeffIso.hom p a)
        (X.singularCohomologyValueMap ℤ integralCoeffIso.hom q b) := by
  -- The diagonal `a ↦ 1 ⊗ a` of `ULift ℤ` is the diagonal `n ↦ n (1 ⊗ 1)` of the integral cup
  -- product, and the multiplication of `ULift ℤ` followed by `ULift ℤ ≅ ℤ` is the multiplication
  -- of `ℤ` after `ULift ℤ ≅ ℤ` on both factors.
  have hu : (ModuleCat.uliftTensorSelfIso ℤ).inv = integralCoeffComul := by
    ext n
    rw [ModuleCat.uliftTensorSelfIso_inv_apply, integralCoeffComul_apply, ← TensorProduct.tmul_smul]
    congr 1
    ext
    simp
  have hμ : (ModuleCat.uliftTensorSelfIso ℤ).hom ≫ integralCoeffIso.hom =
      ModuleCat.of ℤ (ULift.{0} ℤ) ◁ integralCoeffIso.hom ≫ integralCoeffIso.hom ▷
        ModuleCat.of ℤ ℤ ≫ integralCoeffMul :=
    ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ by
      simp only [ConcreteCategory.comp_apply]
      rw [ModuleCat.uliftTensorSelfIso_hom_tmul, ModuleCat.MonoidalCategory.whiskerLeft_apply,
        ModuleCat.MonoidalCategory.whiskerRight_apply, integralCoeffMul_apply,
        integralCoeffIso_hom_apply, integralCoeffIso_hom_apply, integralCoeffIso_hom_apply]
  rw [homologyMap_linearYonedaObjMap_singularCup,
    integralCup_def, singularCup_homologyMap_linearYonedaObjMap_left,
    singularCup_homologyMap_linearYonedaObjMap_right, hu, hμ]

/-- *Changing the values to $`\mathbb{Z}` preserves the unit.* Changing the cochain values along
{lean}`ULift ℤ ≅ ℤ` sends the class of the constant cocycle $`1` with values in {lean}`ULift ℤ` to
the unit class $`1 \in H^0(X; \mathbb{Z})` ({name}`TopCat.integralCohomologyOne`). -/
theorem singularCohomologyValueMap_integralCoeffIso_hom_homologyπ_constSingularCocycle :
    X.singularCohomologyValueMap ℤ integralCoeffIso.hom 0
        ((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ 0
          (X.constSingularCocycle ℤ (𝟙 (ModuleCat.of ℤ (ULift.{0} ℤ))))) =
      X.integralCohomologyOne := by
  set one := (X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
    (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ 0
      (X.constSingularCocycle ℤ (𝟙 (ModuleCat.of ℤ (ULift.{0} ℤ))))
  -- The class `one` is a left unit for the cup product along the multiplication of `ULift ℤ`.
  have hone (b : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 0) :
      X.singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom
        0 0 0 rfl one b = b := by
    refine X.singularCup_constSingularCocycle_left ℤ (η := integralCoeffIso.inv) ?_ ?_ rfl b
    · rw [id_whiskerRight, Category.comp_id]
      ext n
      rw [ModuleCat.uliftTensorSelfIso_inv_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
        ModuleCat.MonoidalCategory.whiskerRight_apply, integralCoeffIso_inv_apply]
    · refine ModuleCat.MonoidalCategory.tensor_ext fun r b ↦ ?_
      simp only [ConcreteCategory.comp_apply]
      rw [ModuleCat.MonoidalCategory.whiskerRight_apply, integralCoeffIso_inv_apply,
        ModuleCat.uliftTensorSelfIso_hom_tmul, ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
      ext
      simp
  -- So its image is a left unit for the integral cup product, hence the unit class.
  obtain ⟨b, hb⟩ := ((X.singularCohomologyValueIso ℤ integralCoeffIso 0).toLinearEquiv).surjective
    X.integralCohomologyOne
  rw [Iso.toLinearEquiv_apply, singularCohomologyValueIso_hom] at hb
  rw [← X.integralCup_integralCohomologyOne_right 0
      (X.singularCohomologyValueMap ℤ integralCoeffIso.hom 0 one), ← hb,
    ← singularCohomologyValueMap_integralCoeffIso_hom_singularCup, hone]

/-- *Classes with values in {lean}`ULift ℤ` in unit coefficients.* The cohomology with chain
coefficients and cochain values {lean}`ULift ℤ`, in which Euler and Chern classes are formed, is the
cohomology with chain coefficients and cochain values the unit object $`\mathbb{Z}` of
{lean}`ModuleCat ℤ`: change the cochain values along {lean}`ULift ℤ ≅ ℤ`
({name}`TopCat.singularCohomologyValueIso`), then apply {name}`TopCat.integralCohomologyEquiv`. -/
-- The codomain is the codomain of `TopCat.integralCohomologyEquiv`, taken with the `ℤ`-linear
-- structure `ModuleCat.instLinear` of a category of modules, which the cohomology ring
-- `TopCat.evenSingularCohomologyGCommRing` uses; instance search would find the structure
-- `Linear.preadditiveIntLinear` of a preadditive category, which the domain carries.
def uliftIntegralCohomologyEquiv (n : ℕ) :
    X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n ≃ₗ[ℤ]
      @TopCat.singularCohomology _ _ _ _ (𝟙_ (ModuleCat.{0} ℤ)) ℤ _ ModuleCat.instLinear
        (𝟙_ (ModuleCat.{0} ℤ)) X n :=
  (X.singularCohomologyValueIso ℤ integralCoeffIso n).toLinearEquiv ≪≫ₗ
    X.integralCohomologyEquiv n

/-- {name}`TopCat.uliftIntegralCohomologyEquiv` changes the cochain values along {lean}`ULift ℤ ≅ ℤ`
and then applies {name}`TopCat.integralCohomologyEquiv`. -/
theorem uliftIntegralCohomologyEquiv_apply (n : ℕ)
    (a : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n) :
    X.uliftIntegralCohomologyEquiv n a =
      X.integralCohomologyEquiv n (X.singularCohomologyValueMap ℤ integralCoeffIso.hom n a) := by
  rw [uliftIntegralCohomologyEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply,
    singularCohomologyValueIso_hom]

/-- *Reading in unit coefficients preserves the unit.* {name}`TopCat.uliftIntegralCohomologyEquiv`
sends the class of the constant cocycle $`1` with values in {lean}`ULift ℤ` to the unit class
{name}`TopCat.singularCohomologyZeroOne`. -/
@[simp]
theorem uliftIntegralCohomologyEquiv_homologyπ_constSingularCocycle :
    X.uliftIntegralCohomologyEquiv 0
        ((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ 0
          (X.constSingularCocycle ℤ (𝟙 (ModuleCat.of ℤ (ULift.{0} ℤ))))) =
      X.singularCohomologyZeroOne := by
  rw [uliftIntegralCohomologyEquiv_apply,
    singularCohomologyValueMap_integralCoeffIso_hom_homologyπ_constSingularCocycle,
    integralCohomologyEquiv_integralCohomologyOne]

/-- *Reading in unit coefficients is multiplicative.* {name}`TopCat.uliftIntegralCohomologyEquiv`
carries the cup product along the multiplication of {lean}`ULift ℤ`
({name}`ModuleCat.uliftTensorSelfIso`) to the cup product along the inverse left unitor and the left
unitor of $`\mathbb{Z}`, the product of the cohomology ring
{name (scope := "TauCeti.AlgebraicTopology.Cohomology.Cup.Ring")}`TopCat.evenSingularCohomologyGCommRing`.
-/
theorem uliftIntegralCohomologyEquiv_singularCup (p q n : ℕ) (h : p + q = n)
    (a : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) p)
    (b : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) q) :
    X.uliftIntegralCohomologyEquiv n
        (X.singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom
          p q n h a b) =
      -- the cup product with unit coefficients, taken with the `ℤ`-linear structure
      -- `ModuleCat.instLinear` of the codomain
      @TopCat.singularCup _ _ _ _ _ _ (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ))
        (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ))
        (𝟙_ (ModuleCat.{0} ℤ)) X ℤ _ ModuleCat.instLinear _
        (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom p q n h
        (X.uliftIntegralCohomologyEquiv p a) (X.uliftIntegralCohomologyEquiv q b) := by
  rw [uliftIntegralCohomologyEquiv_apply, uliftIntegralCohomologyEquiv_apply,
    uliftIntegralCohomologyEquiv_apply, singularCohomologyValueMap_integralCoeffIso_hom_singularCup,
    integralCohomologyEquiv_integralCup]

/-- *Naturality of reading in unit coefficients.* {name}`TopCat.uliftIntegralCohomologyEquiv`
commutes with the maps induced by continuous maps. -/
theorem uliftIntegralCohomologyEquiv_naturality {Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (a : Y.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n) :
    X.uliftIntegralCohomologyEquiv n (TopCat.singularCohomologyMap f n a) =
      -- the pullback with unit coefficients, taken with the `ℤ`-linear structure
      -- `ModuleCat.instLinear` of the codomain
      @TopCat.singularCohomologyMap _ _ _ _ (𝟙_ (ModuleCat.{0} ℤ)) ℤ _ ModuleCat.instLinear
        (𝟙_ (ModuleCat.{0} ℤ)) X Y f n (Y.uliftIntegralCohomologyEquiv n a) := by
  rw [uliftIntegralCohomologyEquiv_apply, uliftIntegralCohomologyEquiv_apply,
    singularCohomologyValueMap_singularCohomologyMap_apply, integralCohomologyEquiv_naturality]

end TopCat
