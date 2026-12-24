/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import scripts.DocRoles

set_option doc.verso true

/-!
# Naturality of the evaluation of products and coproducts of functors

Mathlib's {name}`CategoryTheory.Limits.piObjIso` applied to $`F` and $`d` identifies the value at
$`d` of a product of functors $`F(j) : D \rightsquigarrow C` with the product of their values at
$`d`. This file records that the isomorphism is natural in $`d`: under it, the value of the product
on a morphism $`g : d \longrightarrow d'` is the product of the morphisms $`F(j)(g)`
({forward}`CategoryTheory.Limits.piObjIso_hom_naturality`). For presheaves this says that the
restriction maps of a product are the products of the restriction maps.

Dually, {forward}`CategoryTheory.Limits.sigmaObjIso_hom_naturality` says that under
$`\operatorname{sigmaObjIso}(F, d)` the value of a coproduct of functors on $`g` is the coproduct of
the morphisms $`F(j)(g)`. For persistence modules this says that the structure maps of a direct
sum are the direct sums of the structure maps.
-/

public section

universe w

namespace CategoryTheory.Limits

/-- Under {name}`piObjIso`, the value of a product of functors on a morphism is the product of their
values on it. -/
@[reassoc]
theorem piObjIso_hom_naturality {C D : Type*} [Category* C] [Category* D] {J : Type w}
    [HasLimitsOfShape (Discrete J) C] (F : J → D ⥤ C) {d d' : D} (g : d ⟶ d') :
    (∏ᶜ F).map g ≫ (piObjIso F d').hom =
      (piObjIso F d).hom ≫ Limits.Pi.map fun j ↦ (F j).map g := by
  ext j
  simp [piObjIso_hom_comp_π]

/-- Under {name}`sigmaObjIso`, the value of a coproduct of functors on a morphism is the coproduct
of their values on it. -/
@[reassoc]
theorem sigmaObjIso_hom_naturality {C D : Type*} [Category* C] [Category* D] {J : Type w}
    [HasColimitsOfShape (Discrete J) C] (F : J → D ⥤ C) {d d' : D} (g : d ⟶ d') :
    (∐ F).map g ≫ (sigmaObjIso F d').hom =
      (sigmaObjIso F d).hom ≫ Limits.Sigma.map fun j ↦ (F j).map g := by
  rw [← Iso.inv_comp_eq]
  ext j
  simp [← NatTrans.naturality_assoc]

end CategoryTheory.Limits
