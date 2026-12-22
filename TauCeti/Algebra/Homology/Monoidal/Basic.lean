/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Monoidal
public import TauCeti.Algebra.Homology.Bifunctor.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The tensor product of morphisms of homological complexes

Mathlib's {name}`HomologicalComplex.monoidalCategory` (in
{module}`Mathlib.Algebra.Homology.Monoidal`) defines $`\otimes`,
{name}`CategoryTheory.MonoidalCategory.whiskerLeft` and
{name}`CategoryTheory.MonoidalCategory.whiskerRight` on homological complexes as the totalizations
{name}`HomologicalComplex.mapBifunctorMap` of the degreewise tensor product, but states no lemma
exposing these definitions. This file records them, together with the vanishing of $`\otimes`,
{name (full := CategoryTheory.MonoidalCategory.whiskerLeft)}`whiskerLeft` and
{name (full := CategoryTheory.MonoidalCategory.whiskerRight)}`whiskerRight` when a factor is
zero. The formulas on homogeneous summands built from them are in
{module -checked}`TauCeti.Algebra.Homology.Monoidal.Summand`.

Since {name (full := CategoryTheory.MonoidalCategory.curriedTensor)}`MonoidalCategory.curriedTensor`
applied to {name}`HomologicalComplex` $`C` $`c` sends $`K` and $`L` to
{name}`HomologicalComplex.mapBifunctor` $`K` $`L`
({name (full := CategoryTheory.MonoidalCategory.curriedTensor)}`curriedTensor` $`C`) $`c` and acts
on morphisms by
{name}`HomologicalComplex.mapBifunctorMap`, it is definitionally equal to Mathlib's
{name (full := CategoryTheory.Functor.map₂HomologicalComplex)}`map₂HomologicalComplex` of
{name (full := CategoryTheory.MonoidalCategory.curriedTensor)}`curriedTensor` $`C` with the shapes
$`c`, $`c`, $`c` (for {forward_lean}`c = ComplexShape.up ℤ`, the abbreviation
{name (full := CategoryTheory.Functor.map₂CochainComplex)}`map₂CochainComplex` of
{name (full := CategoryTheory.MonoidalCategory.curriedTensor)}`curriedTensor` $`C`), so
{name (full := CategoryTheory.Iso.refl)}`Iso.refl` compares the two.

Mathlib's monoidal structure assumes that tensoring with an object on either side preserves the
empty colimit. When $`C` has a zero object and tensoring is additive in each variable, this follows
from {name}`CategoryTheory.Functor.preservesInitialObject_of_preservesZeroMorphisms`, which is made
a local instance here, so the statements below do not assume it.

## Main results

* {forward}`HomologicalComplex.tensorHom_eq_mapBifunctorMap`:
  {name (full := CategoryTheory.MonoidalCategory.tensorHom)}`tensorHom` of homological complexes is
  the totalization {name}`HomologicalComplex.mapBifunctorMap` of the two morphisms.
* {forward}`HomologicalComplex.tensorHom_comp_tensorHom`:
  {name (full := CategoryTheory.MonoidalCategory.tensorHom)}`tensorHom` is compatible with
  composition, stated without a {name}`CategoryTheory.MonoidalCategory` instance.
* {forward}`HomologicalComplex.whiskerLeft_eq_mapBifunctorMap` and
  {forward}`HomologicalComplex.whiskerRight_eq_mapBifunctorMap`: the same for the two whiskerings.
* {forward}`HomologicalComplex.zero_tensorHom` and {forward}`HomologicalComplex.tensorHom_zero`:
  {name (full := CategoryTheory.MonoidalCategory.tensorHom)}`tensorHom` vanishes when either factor
  does. The unbundled {name}`HomologicalComplex.tensorHom` is the abbreviation
  {name}`HomologicalComplex.mapBifunctorMap`, for which
  {name}`HomologicalComplex.mapBifunctorMap_zero_left` and
  {name}`HomologicalComplex.mapBifunctorMap_zero_right` state this.
* {forward}`HomologicalComplex.whiskerLeft_zero` and
  {forward}`HomologicalComplex.zero_whiskerRight`: whiskering the zero morphism gives zero.
  $`\operatorname{tensorLeft}(X)` and $`\operatorname{tensorRight}(X)` preserve zero morphisms.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace HomologicalComplex

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
  [(curriedTensor C).Additive] [∀ (X₁ : C), ((curriedTensor C).obj X₁).Additive]
  {I : Type*} [AddMonoid I] {c : ComplexShape I} [c.TensorSigns] [DecidableEq I]

attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable [HasZeroObject C] [∀ (X₁ X₂ : GradedObject I C), GradedObject.HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject I C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject I C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/-- In the monoidal category of homological complexes, $`\otimes` is the totalization of the two
morphisms. Mathlib defines {name}`HomologicalComplex.monoidalCategory` this way, but states no lemma
exposing it. -/
lemma tensorHom_eq_mapBifunctorMap {K₁ K₂ L₁ L₂ : HomologicalComplex C c} (f₁ : K₁ ⟶ L₁)
    (f₂ : K₂ ⟶ L₂) :
    f₁ ⊗ₘ f₂ = mapBifunctorMap f₁ f₂ (curriedTensor C) c :=
  rfl

/-- The tensor product of morphisms of homological complexes is compatible with composition in both
variables. Mathlib's {name}`CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom` needs a
{name}`MonoidalCategory` instance, which instance search does not always find for homological
complexes (for example for chain complexes over an abelian monoidal category with coproducts); this
lemma only uses the tensor product of morphisms of
{name}`HomologicalComplex.monoidalCategoryStruct`. -/
@[reassoc]
protected lemma tensorHom_comp_tensorHom {K₁ K₂ L₁ L₂ M₁ M₂ : HomologicalComplex C c}
    (f₁ : K₁ ⟶ L₁) (g₁ : L₁ ⟶ M₁) (f₂ : K₂ ⟶ L₂) (g₂ : L₂ ⟶ M₂) :
    (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂) :=
  (mapBifunctorMap_comp _ _ _ _ _ _).symm

/-- Left whiskering of homological complexes is the totalization of the identity and the given
morphism. Mathlib defines the monoidal structure on homological complexes through
{name}`HomologicalComplex.mapBifunctorMap`, but states no component lemma for
{name}`CategoryTheory.MonoidalCategory.whiskerLeft`. -/
lemma whiskerLeft_eq_mapBifunctorMap (X : HomologicalComplex C c) {Y Z : HomologicalComplex C c}
    (g : Y ⟶ Z) :
    X ◁ g = mapBifunctorMap (𝟙 X) g (curriedTensor C) c :=
  rfl

/-- Right whiskering of homological complexes is the totalization of the given
morphism and the identity; the counterpart of
{name}`HomologicalComplex.whiskerLeft_eq_mapBifunctorMap`. -/
lemma whiskerRight_eq_mapBifunctorMap {X Y : HomologicalComplex C c} (f : X ⟶ Y)
    (Z : HomologicalComplex C c) :
    f ▷ Z = mapBifunctorMap f (𝟙 Z) (curriedTensor C) c :=
  rfl

/-- In the monoidal category of homological complexes, the tensor product of the zero morphism with
any morphism is zero. Homological complexes carry no
{name (scope := "Mathlib.CategoryTheory.Monoidal.Preadditive")}`CategoryTheory.MonoidalPreadditive`
instance, so
{name (scope := "Mathlib.CategoryTheory.Monoidal.Preadditive")}`CategoryTheory.MonoidalPreadditive.zero_tensor`
does not apply. -/
@[simp]
lemma zero_tensorHom {K₁ K₂ L₁ L₂ : HomologicalComplex C c} (f₂ : K₂ ⟶ L₂) :
    (0 : K₁ ⟶ L₁) ⊗ₘ f₂ = 0 :=
  mapBifunctorMap_zero_left _ _ _ _ f₂

/-- In the monoidal category of homological complexes, the tensor product of any morphism with
the zero morphism is zero; the counterpart of {name}`HomologicalComplex.zero_tensorHom`. -/
@[simp]
lemma tensorHom_zero {K₁ K₂ L₁ L₂ : HomologicalComplex C c} (f₁ : K₁ ⟶ L₁) :
    f₁ ⊗ₘ (0 : K₂ ⟶ L₂) = 0 :=
  mapBifunctorMap_zero_right _ _ f₁ _ _

/-- Left whiskering of homological complexes by the zero morphism is zero. Homological complexes
carry no
{name (scope := "Mathlib.CategoryTheory.Monoidal.Preadditive")}`CategoryTheory.MonoidalPreadditive`
instance, so
{name (scope := "Mathlib.CategoryTheory.Monoidal.Preadditive")}`CategoryTheory.MonoidalPreadditive.whiskerLeft_zero`
does not apply. -/
@[simp]
lemma whiskerLeft_zero (X : HomologicalComplex C c) {Y Z : HomologicalComplex C c} :
    X ◁ (0 : Y ⟶ Z) = 0 :=
  tensorHom_zero (𝟙 X)

/-- Right whiskering of homological complexes by the zero morphism is zero; the counterpart of
{name}`HomologicalComplex.whiskerLeft_zero`. -/
@[simp]
lemma zero_whiskerRight {X Y : HomologicalComplex C c} (Z : HomologicalComplex C c) :
    (0 : X ⟶ Y) ▷ Z = 0 :=
  zero_tensorHom (𝟙 Z)

variable [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]

/-- Left tensoring with a homological complex preserves zero morphisms: it is the totalization
{lean}`(curriedTensor C).mapBifunctorLeft c c X` against the fixed left complex {name}`X`. -/
instance (X : HomologicalComplex C c) : (tensorLeft X).PreservesZeroMorphisms :=
  inferInstanceAs ((curriedTensor C).mapBifunctorLeft c c X).PreservesZeroMorphisms

/-- Right tensoring with a homological complex preserves zero morphisms: it is the totalized
bifunctor {lean}`(curriedTensor C).map₂HomologicalComplex c c c` with its right argument fixed to
{name}`X`. -/
instance (X : HomologicalComplex C c) : (tensorRight X).PreservesZeroMorphisms :=
  inferInstanceAs
    (((curriedTensor C).map₂HomologicalComplex c c c).flip.obj X).PreservesZeroMorphisms

end HomologicalComplex
