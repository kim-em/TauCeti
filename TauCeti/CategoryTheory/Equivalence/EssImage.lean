/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Equivalence
import scripts.DocRoles

set_option doc.verso true

/-!
# Equivalences with a prescribed inverse, onto the essential image

A full and essentially surjective functor $`F \colon C \to D` that admits a retraction
$`G \colon D \to C`, in the sense of a natural isomorphism $`e \colon F \ggg G \cong \mathbb{1}_C`
(which makes $`F` faithful), is an equivalence, but the inverse of
{name}`CategoryTheory.Functor.asEquivalence` of $`F` is chosen. This file constructs the
equivalence $`C \simeq D` whose inverse is $`G` and whose unit is
{name}`CategoryTheory.Iso.symm` of $`e`. Its counit is determined by the triangle identities; on
objects $`F(X)` it is $`F(e_X)`, by {name}`CategoryTheory.Equivalence.counit_app_functor`.

In particular, a full functor $`L \colon C \to D` with a retraction $`R \colon D \to C`,
$`e \colon L \ggg R \cong \mathbb{1}_C`, is an equivalence from $`C` to
{name}`CategoryTheory.Functor.EssImageSubcategory` of $`L` onto its essential image whose inverse is
$`R` restricted to the essential image and whose unit is {name}`CategoryTheory.Iso.symm` of $`e`.

This is the shape of the equivalence between a category of coefficients and the free objects on
them, whose coefficients are recovered by a retraction: for instance, quasicoherent sheaves and
their graded symmetric algebras, with the degree-one component as retraction.

## Main declarations

* {forward}`CategoryTheory.Functor.equivOfCompIso`: the equivalence with functor $`F`, inverse $`G`
  and unit {name}`CategoryTheory.Iso.symm` of $`e`;
* {forward}`CategoryTheory.Functor.equivEssImageOfCompIso`: the equivalence onto the essential image
  with inverse the inclusion {name}`CategoryTheory.ObjectProperty.ι` of
  {name}`CategoryTheory.Functor.essImage` of $`L`, followed by $`R` and unit
  {name}`CategoryTheory.Iso.symm` of $`e`;
* {forward}`CategoryTheory.Functor.essImage_iff_nonempty_iso_of_compIso`: an object $`A` lies in the
  essential image of $`L` exactly when $`L(R(A)) \cong A`.
-/

public section

namespace CategoryTheory

namespace Functor

variable {C D : Type*} [Category* C] [Category* D]

section equivOfCompIso

variable (F : C ⥤ D) [F.Full] [F.EssSurj] {G : D ⥤ C} (e : F ⋙ G ≅ 𝟭 C)

/-- A full and essentially surjective functor {lean}`F` with a retraction {lean}`e : F ⋙ G ≅ 𝟭 C`,
which is then faithful, is an equivalence whose inverse is {lean}`G` and whose unit is
{lean}`e.symm`. -/
-- Exposed so that its functor, inverse and unit can be read off by unfolding it.
@[expose]
noncomputable def equivOfCompIso : C ≌ D :=
  haveI : F.IsEquivalence := { faithful := Faithful.of_comp_iso e }
  -- The chosen inverse of `F` is replaced by `G`, through the isomorphism
  -- `inverse ≅ inverse ⋙ 𝟭 C ≅ G` obtained from `e.symm : 𝟭 C ≅ F ⋙ G`.
  let E := F.asEquivalence.changeInverse
    ((rightUnitor _).symm ≪≫ Iso.inverseCompIso (G := F.asEquivalence) e.symm)
  -- `Equivalence.mk` keeps its counit `e` and adjusts its unit, so the unit of the symmetric
  -- equivalence is `e.symm`.
  (Equivalence.mk G F E.counitIso.symm e).symm

/-- The forward functor of {name}`equivOfCompIso` is {lean}`F`. -/
@[simp]
theorem equivOfCompIso_functor : (F.equivOfCompIso e).functor = F :=
  (rfl)

/-- The inverse functor of {name}`equivOfCompIso` is the retraction {lean}`G`. -/
@[simp]
theorem equivOfCompIso_inverse : (F.equivOfCompIso e).inverse = G :=
  (rfl)

/-- The unit of {name}`equivOfCompIso` is the inverse of the retraction isomorphism. -/
@[simp]
theorem equivOfCompIso_unitIso : (F.equivOfCompIso e).unitIso = e.symm :=
  (rfl)

end equivOfCompIso

variable (L : C ⥤ D) [L.Full] {R : D ⥤ C} (e : L ⋙ R ≅ 𝟭 C)

/-- A full functor {lean}`L` with a retraction {lean}`e : L ⋙ R ≅ 𝟭 C`, which is then fully
faithful, is an equivalence onto its essential image whose inverse is {lean}`R` restricted to the
essential image and whose unit is {lean}`e.symm`. -/
-- Exposed so that the unit `e.symm` can be stated as an isomorphism of the functors `L ⋙ R` and
-- `𝟭 C`, which are the composite and the identity of the equivalence only by unfolding it.
@[expose]
noncomputable def equivEssImageOfCompIso : C ≌ L.EssImageSubcategory :=
  -- `e` is taken as a retraction of `L.toEssImage`: the composite `L.toEssImage ⋙ L.essImage.ι ⋙ R`
  -- is `L ⋙ R` by unfolding, as `L.toEssImageCompι` is the identity isomorphism.
  L.toEssImage.equivOfCompIso (G := L.essImage.ι ⋙ R) e

/-- The forward functor of {name}`equivEssImageOfCompIso` is the corestriction of {lean}`L` to its
essential image. -/
@[simp]
theorem equivEssImageOfCompIso_functor : (L.equivEssImageOfCompIso e).functor = L.toEssImage :=
  (rfl)

/-- The inverse functor of {name}`equivEssImageOfCompIso` is the retraction {lean}`R` restricted to
the essential image. -/
@[simp]
theorem equivEssImageOfCompIso_inverse :
    (L.equivEssImageOfCompIso e).inverse = L.essImage.ι ⋙ R :=
  (rfl)

/-- The unit of {name}`equivEssImageOfCompIso` is the inverse of the retraction isomorphism. -/
@[simp]
theorem equivEssImageOfCompIso_unitIso : (L.equivEssImageOfCompIso e).unitIso = e.symm :=
  (rfl)

include e in
omit [L.Full] in
/-- An object lies in the essential image of a functor {lean}`L` with a retraction
{lean}`e : L ⋙ R ≅ 𝟭 C` exactly when it is isomorphic to {lean}`L` applied to its image under
{lean}`R`. -/
theorem essImage_iff_nonempty_iso_of_compIso (A : D) :
    L.essImage A ↔ Nonempty (L.obj (R.obj A) ≅ A) :=
  ⟨fun ⟨X, ⟨i⟩⟩ ↦ ⟨L.mapIso (R.mapIso i.symm ≪≫ e.app X) ≪≫ i⟩, fun ⟨i⟩ ↦ ⟨_, ⟨i⟩⟩⟩

end Functor

end CategoryTheory
