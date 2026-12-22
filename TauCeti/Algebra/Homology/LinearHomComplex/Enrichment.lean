/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Enriched.Basic
public import TauCeti.Algebra.Homology.LinearHomComplex.Composition
import scripts.DocRoles

set_option doc.verso true

/-!
# Cochain complexes enriched in their linear Hom complexes

Let $`C` be an $`R`-linear preadditive category. This file enriches
$`\operatorname{CochainComplex}(C, \mathbb{Z})` in
$`\operatorname{CochainComplex}(\operatorname{ModuleCat}(R), \mathbb{Z})`. The enriched Hom object
from $`F` to $`G` is $`\operatorname{linearHomComplex}(R, F, G)`, and the enriched identity is the
degree-zero cocycle associated to the identity morphism of $`F`.

Mathlib's enriched-category convention orders composition as

$`\operatorname{Hom}(F, G) \otimes \operatorname{Hom}(G, K) \longrightarrow \operatorname{Hom}(F, K)`.

The closed composition map {name}`TauCeti.linearHomComplexComp` has the opposite factor order,
dictated by the tensor differential and Keller's convention $`m_2(g, f) = g \circ f`. The enriched
composition therefore first applies the Koszul braiding. On homogeneous cochains of degrees $`p` and
$`q`, it sends $`f \otimes g` to $`(-1)^{p\cdot q} \cdot (g \circ f)`, exactly the bridge between
Mathlib's factor order and Keller's operation.

## Main definitions

* {forward}`TauCeti.linearHomComplexEnrichedComp`: composition in Mathlib's enriched-category factor
  order.
* {forward}`TauCeti.linearHomComplexEnrichedCategory`: the enrichment of cochain complexes in their
  $`R`-linear Hom complexes.

## Main results

* {forward}`TauCeti.ι_linearHomComplexEnrichedComp`: enriched composition on a bidegree summand.
* {forward}`TauCeti.cochainCompTensor_braiding_tmul`: the signed braided closed-composition
  expression on pure tensors.
* {forward}`TauCeti.linearHomComplexEnrichedCategory_hom`,
  {forward}`TauCeti.linearHomComplexEnrichedCategory_eId`, and
  {forward}`TauCeti.linearHomComplexEnrichedCategory_eComp`: the Hom, identity, and composition
  fields of the enrichment.

The enriched-category interface and totalized monoidal structure are supplied by Mathlib.
The closed composition map and Koszul braiding come from the imported Tau Ceti modules.

## References

* B. Keller, _Introduction to A-infinity algebras and modules_, Section 3.1.
* B. Keller, _Deriving DG categories_, Section 1.
* Kim Morrison's Mathlib {name}`CategoryTheory.EnrichedCategory` interface.
-/

public section

open CategoryTheory MonoidalCategory CochainComplex CochainComplex.HomComplex

namespace TauCeti

universe v u

variable (R : Type v) [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

/-- Composition of linear Hom complexes in Mathlib's enriched-category factor order.  It applies
the Koszul braiding and then composes cochains in Keller's order. -/
noncomputable def linearHomComplexEnrichedComp (F G K : CochainComplex C ℤ) :
    linearHomComplex R F G ⊗ linearHomComplex R G K ⟶ linearHomComplex R F K :=
  (β_ (linearHomComplex R F G) (linearHomComplex R G K)).hom ≫
    linearHomComplexComp R F G K

/-- The enriched-order composition is the closed composition map preceded by the Koszul
braiding. -/
lemma linearHomComplexEnrichedComp_def (F G K : CochainComplex C ℤ) :
    linearHomComplexEnrichedComp R F G K =
      (β_ (linearHomComplex R F G) (linearHomComplex R G K)).hom ≫
        linearHomComplexComp R F G K :=
  (rfl)

/-- On the bidegree-$`(p, q)` summand, enriched-order composition carries the Koszul sign
$`(-1)^{p\cdot q}`, swaps the two module factors, and composes the resulting cochains. -/
@[reassoc (attr := simp)]
lemma ι_linearHomComplexEnrichedComp (F G K : CochainComplex C ℤ) (p q j : ℤ)
    (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (p, q) = j) :
    HomologicalComplex.ιMapBifunctor (linearHomComplex R F G) (linearHomComplex R G K)
          (curriedTensor (ModuleCat.{v} R)) (ComplexShape.up ℤ) p q j h ≫
        (linearHomComplexEnrichedComp R F G K).f j =
      (p * q).negOnePow •
        ((β_ ((linearHomComplex R F G).X p) ((linearHomComplex R G K).X q)).hom ≫
          cochainCompTensor R F G K q p j (by dsimp at h ⊢; omega)) := by
  rw [linearHomComplexEnrichedComp_def, HomologicalComplex.comp_f, ← Category.assoc,
    braiding_eq_tensorBraiding, HomologicalComplex.ιTensorObj_tensorBraiding_hom_f,
    ComplexShape.σ_up_ℤ, Linear.units_smul_comp, Category.assoc,
    ι_linearHomComplexComp]

/-- On a pure tensor, the signed closed-composition expression after the module braiding is
Keller composition with the Koszul sign converting from Mathlib's factor order. -/
@[simp]
lemma cochainCompTensor_braiding_tmul (F G K : CochainComplex C ℤ) (p q j : ℤ)
    (h : p + q = j)
    (z₁ : ModuleCat.of R (Cochain F G p)) (z₂ : ModuleCat.of R (Cochain G K q)) :
    (dsimp% only [linearHomComplex_X]
      (p * q).negOnePow • ModuleCat.Hom.hom (cochainCompTensor R F G K q p j
        (by dsimp; omega))
        (ModuleCat.Hom.hom
          ((β_ (ModuleCat.of R (Cochain F G p)) (ModuleCat.of R (Cochain G K q))).hom)
          (z₁ ⊗ₜ z₂))) =
      ((p * q).negOnePow • z₁.comp z₂ h :
        ModuleCat.of R (Cochain F K j)) := by
  rw [ModuleCat.MonoidalCategory.braiding_hom_apply]
  -- `cochainCompTensor` is indexed by `.X`, while its element-level API is normalized to the
  -- advertised `ModuleCat.of` cochain modules; this aligns those definitionally equal wrappers.
  change (p * q).negOnePow •
      (ModuleCat.Hom.hom (cochainCompTensor R F G K q p j _) (z₂ ⊗ₜ z₁) :
        ModuleCat.of R (Cochain F K j)) =
    ((p * q).negOnePow • z₁.comp z₂ _ : ModuleCat.of R (Cochain F K j))
  rw [cochainCompTensor_tmul]

/-- Cochain complexes in an {lean}`R`-linear preadditive category are enriched in cochain complexes
of {lean}`R`-modules through their {lean}`R`-linear Hom complexes. -/
noncomputable instance linearHomComplexEnrichedCategory :
    EnrichedCategory (CochainComplex (ModuleCat.{v} R) ℤ) (CochainComplex C ℤ) where
  Hom := linearHomComplex R
  id := linearHomComplexUnit R
  comp := linearHomComplexEnrichedComp R
  id_comp F G := by
    simp [linearHomComplexEnrichedComp_def]
  comp_id F G := by
    simp [linearHomComplexEnrichedComp_def]
  assoc F G K L := by
    -- Reassociate the two closed compositions, then identify the remaining braiding
    -- rearrangement with Yang--Baxter.
    simp only [linearHomComplexEnrichedComp_def, comp_whiskerRight, Category.assoc,
      BraidedCategory.braiding_naturality_left_assoc,
      BraidedCategory.braiding_tensor_left_hom, whiskerLeft_comp,
      BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_tensor_right_hom, linearHomComplexComp_assoc,
      Iso.inv_hom_id_assoc]
    simpa only [Category.assoc] using
      BraidedCategory.yang_baxter_assoc (linearHomComplex R F G) (linearHomComplex R G K)
        (linearHomComplex R K L)
        ((linearHomComplex R K L ◁ linearHomComplexComp R F G K) ≫
          linearHomComplexComp R F K L)

/-- The enriched Hom object is the {lean}`R`-linear Hom complex. -/
@[simp]
lemma linearHomComplexEnrichedCategory_hom (F G : CochainComplex C ℤ) :
    (F ⟶[CochainComplex (ModuleCat.{v} R) ℤ] G) = linearHomComplex R F G :=
  (rfl)

/-- The enriched identity is the identity morphism regarded as a degree-zero cocycle. -/
@[simp]
lemma linearHomComplexEnrichedCategory_eId (F : CochainComplex C ℤ) :
    eId (CochainComplex (ModuleCat.{v} R) ℤ) F = linearHomComplexUnit R F :=
  (rfl)

/-- Enriched composition is composition in Mathlib's factor order. -/
@[simp]
lemma linearHomComplexEnrichedCategory_eComp (F G K : CochainComplex C ℤ) :
    eComp (CochainComplex (ModuleCat.{v} R) ℤ) F G K =
      linearHomComplexEnrichedComp R F G K :=
  (rfl)

end TauCeti
