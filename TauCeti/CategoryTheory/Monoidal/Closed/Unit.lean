/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluation characterization of
{name (full := CategoryTheory.MonoidalClosed.unitIsoSelf)}`MonoidalClosed.unitIsoSelf`

In a monoidal category $`C` where the monoidal unit $`𝟙_C` is closed, Mathlib defines
{name (full := CategoryTheory.MonoidalClosed.unitIsoSelf)}`MonoidalClosed.unitIsoSelf`,
an isomorphism $`(𝟙_C \longrightarrow[C] X) \cong X`, as the mate of the left unitor isomorphism
$`\operatorname{leftUnitorNatIso}(C)` under the adjunction
{name (full := CategoryTheory.ihom.adjunction)}`ihom.adjunction` of $`𝟙_C`. This file
expresses its forward and inverse morphisms directly in terms of evaluation and currying:

* {forward (full := CategoryTheory.MonoidalClosed.unitIsoSelf_hom)}`MonoidalClosed.unitIsoSelf_hom`:
  the forward morphism of {name}`CategoryTheory.MonoidalClosed.unitIsoSelf` at $`X` equals
  $`\lambda_{\operatorname{ihom}(\mathbb{1}_C)(X)}^{-1} \gg \operatorname{ev}_{\mathbb{1}_C}(X)`.
* {forward (full := CategoryTheory.MonoidalClosed.unitIsoSelf_inv)}`MonoidalClosed.unitIsoSelf_inv`:
  the inverse morphism of {name}`CategoryTheory.MonoidalClosed.unitIsoSelf` at $`X` equals
  $`\operatorname{curry}(\lambda_X)`.
-/

public section

namespace CategoryTheory.MonoidalClosed

open MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The forward morphism $`(𝟙_C \longrightarrow[C] X) \longrightarrow X` of
{name}`MonoidalClosed.unitIsoSelf` is evaluation on the monoidal unit. -/
theorem unitIsoSelf_hom (X : C) [Closed (𝟙_ C)] :
    (unitIsoSelf (X := X)).hom = (λ_ ((ihom (𝟙_ C)).obj X)).inv ≫ (ihom.ev (𝟙_ C)).app X := by
  rw [unitIsoSelf, Iso.symm_hom, Iso.app_inv, unitNatIso, conjugateIsoEquiv_apply_inv,
    conjugateEquiv_adjunction_id, leftUnitorNatIso_inv_app, ihom.ihom_adjunction_counit]

/-- The inverse morphism $`X \longrightarrow (𝟙_C \longrightarrow[C] X)` of
{name}`MonoidalClosed.unitIsoSelf` is the curry of the left unitor {lean}`λ_ X`. -/
theorem unitIsoSelf_inv (X : C) [Closed (𝟙_ C)] :
    (unitIsoSelf (X := X)).inv = curry (λ_ X).hom := by
  rw [unitIsoSelf, Iso.symm_inv, Iso.app_hom, unitNatIso, conjugateIsoEquiv_apply_hom, curry_eq]
  have h := unit_conjugateEquiv (Adjunction.id (C := C)) (ihom.adjunction (𝟙_ C))
    (leftUnitorNatIso C).hom X
  simpa only [Functor.id_obj, Functor.id_map, Adjunction.id_unit, NatTrans.id_app,
    Category.id_comp, ihom.ihom_adjunction_unit, leftUnitorNatIso_hom_app] using h

end CategoryTheory.MonoidalClosed
