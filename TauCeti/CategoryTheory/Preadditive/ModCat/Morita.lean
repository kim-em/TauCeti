/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Adjunction.Additive
public import TauCeti.CategoryTheory.Linear.LinearFunctor
public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.Assoc
public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.EilenbergWatts
public import TauCeti.CategoryTheory.Preadditive.ModCat.Presentable
public import TauCeti.CategoryTheory.Preadditive.ModCat.Restriction
import Mathlib.Algebra.Category.Grp.Biproducts
import TauCeti.CategoryTheory.Idempotents.AdditiveFunctor
import TauCeti.CategoryTheory.Idempotents.Karoubi
import scripts.DocRoles

set_option doc.verso true

/-!
# Module categories and finitely generated projectives

Restriction of modules along the Yoneda embedding into finitely generated projectives is
an equivalence. Finitely generated projectives are obtained by
adjoining finite biproducts and splitting idempotents, and both completions leave the category
of additive functors to abelian groups invariant. The equivalence works in any module-value
universe, regardless of the size of the original category.

Consequently, Morita equivalence of preadditive categories is decided by finitely generated
projectives. Let $`C` and $`D` share the morphism universe $`v` and be essentially small in $`v`. An
equivalence $`e` of their module categories with values in the same universe $`v` restricts to their
finitely generated projectives ({forward}`CategoryTheory.Equivalence.congrProj`), as these are the
projective finitely presentable modules. Conversely, an equivalence of finitely generated
projectives induces one of module categories in every module universe, with no smallness assumption
and for arbitrary morphism universes ({forward}`CategoryTheory.Equivalence.modCatOfProj`). Hence,
for such $`C` and $`D`, an equivalence
$`\operatorname{ModCat}_v(C) \simeq \operatorname{ModCat}_v(D)` exists if and only if there is an
equivalence $`\operatorname{proj}(C) \simeq \operatorname{proj}(D)`, or equivalently one
$`\operatorname{Karoubi}(\operatorname{Mat\_}(C)) \simeq \operatorname{Karoubi}(\operatorname{Mat\_}(D))`;
such an equivalence then exists in every module universe.

Invertible bimodules also give Morita equivalences: if a $`(D, C)`-bimodule $`P` and a
$`(C, D)`-bimodule $`Q` satisfy $`Q \otimes_D P \cong C(-, -)` and $`P \otimes_C Q \cong D(-, -)`,
then tensoring with $`P` is an equivalence
$`\operatorname{ModCat}(C) \simeq \operatorname{ModCat}(D)` whose inverse is tensoring with $`Q`
({forward}`TauCeti.ModCat.Bimod.tensorLeftEquivalence`). Its unit and counit come from the
associativity and unit isomorphisms of
{module}`TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.Assoc`. Conversely, by the Eilenberg–Watts
theorem both functors of an equivalence $`e` are tensoring with bimodules, and these bimodules are
mutually inverse because a bimodule is determined up to isomorphism by tensoring with it. Together
this is the Morita theorem {forward}`TauCeti.ModCat.morita_tfae`.

Over a ring $`R`, the first three conditions have $`R`-linear forms. Modules over an $`R`-linear
category carry the $`R`-linear structure induced by the source ({name}`TauCeti.ModCat.linear`). Each
construction above is then $`R`-linear when its input is: restriction along Yoneda into finitely
generated projectives, the restriction
{forward (full := CategoryTheory.Equivalence.congrProj)}`congrProj` of an equivalence of module
categories, and the extension
{forward (full := CategoryTheory.Equivalence.modCatOfProj)}`modCatOfProj` of an equivalence of
finitely generated projectives. So $`R`-linear equivalences of module categories, of finitely
generated projectives, and of the idempotent completions
$`\operatorname{Karoubi}(\operatorname{Mat\_}(C))` exist together.

## Main results

* {forward}`TauCeti.ModCat.nonempty_equivalence_iff_nonempty_projEquivalence`: for $`C` and $`D`
  with common morphism universe $`v` and essentially small in $`v`,
  $`\operatorname{ModCat}_v(C) \simeq \operatorname{ModCat}_v(D)` if and only if
  $`\operatorname{proj}(C) \simeq \operatorname{proj}(D)`.
* {forward}`TauCeti.ModCat.nonempty_projEquivalence_iff_nonempty_karoubiMatEquivalence`:
  $`\operatorname{proj}(C) \simeq \operatorname{proj}(D)` if and only if
  $`\operatorname{Karoubi}(\operatorname{Mat\_}(C)) \simeq \operatorname{Karoubi}(\operatorname{Mat\_}(D))`.
* {forward}`TauCeti.ModCat.nonempty_equivalence_univ_of_nonempty_equivalence`: for such $`C` and
  $`D`, an equivalence of module categories in the morphism universe $`v` gives one in every module
  universe.
* {forward}`TauCeti.ModCat.Bimod.tensorLeftEquivalence`: invertible bimodules $`P`, $`Q` give the
  equivalence $`\operatorname{ModCat}(C) \simeq \operatorname{ModCat}(D)` tensoring with $`P`.
* {forward}`TauCeti.ModCat.nonempty_equivalence_iff_exists_invertible_bimod`:
  $`\operatorname{ModCat}_v(C) \simeq \operatorname{ModCat}_v(D)` if and only if there are
  invertible bimodules $`P \in \operatorname{Bimod}(D, C)` and $`Q \in \operatorname{Bimod}(C, D)`.
* {forward}`TauCeti.ModCat.morita_tfae`: the *Morita theorem*, equating these four conditions.
* {forward}`TauCeti.ModCat.exists_linear_equivalence_iff_exists_linear_projEquivalence` and
  {forward}`TauCeti.ModCat.exists_linear_projEquivalence_iff_exists_linear_karoubiMatEquivalence`:
  the $`R`-linear forms of the first two equivalences.

## References

* B. Mitchell, _Rings with several objects_, Adv. Math. 8 (1972), §1, pp. 10–12 and §3, p. 18
  (Freyd's version of Morita equivalence: for idempotent complete additive categories,
  equivalent additive functor categories force equivalent categories, since the finitely
  generated projectives are the representables).
* B. Mitchell, _Rings with several objects_, Adv. Math. 8 (1972), §6, Theorem 6.1 and its
  Remark 2, pp. 24–25 (colimit-preserving functors are determined by their values on the
  representables), and pp. 26–29 (the tensor product over $`C`, its unit isomorphism
  $`F \otimes_C C(-, p) \cong F(p)` and its associativity).
* D. Simson, _On pure global dimension of locally finitely presented Grothendieck categories_,
  Fund. Math. 96 (1977), proof of Theorem 5.6, p. 110.
-/

public section

open CategoryTheory Idempotents Limits

namespace TauCeti.ModCat

universe w v u

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- Restriction along Yoneda is an equivalence on contravariant additive functors to a
preadditive category with finite biproducts and split idempotents. -/
instance (E : Type*) [Category* E] [Preadditive E] [HasFiniteBiproducts E]
    [IsIdempotentComplete E] : ((projYoneda C).op.additiveWhiskeringLeft E).IsEquivalence := by
  let F := (karoubiMatEquivProj C).functor
  let J := Mat_.embedding C ⋙ toKaroubi (Mat_ C) ⋙ F
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  have : (J.op.additiveWhiskeringLeft E).IsEquivalence := by
    -- The opposite of a composite of functors is pointwise the composite of their opposites.
    change Functor.IsEquivalence
      (((Mat_.embedding C).op ⋙ (toKaroubi (Mat_ C)).op ⋙ F.op).additiveWhiskeringLeft E)
    rw [Functor.additiveWhiskeringLeft_comp, Functor.additiveWhiskeringLeft_comp]
    infer_instance
  exact Functor.isEquivalence_of_iso
    (NatIso.additiveWhiskeringLeft (E := E)
      (NatIso.op (embeddingCompKaroubiMatEquivProjIso C)).symm)

/-- Restriction of modules along {lean}`projYoneda C` is an equivalence in every value universe. -/
noncomputable def modCatProjEquiv : ModCat.{w} (proj C).FullSubcategory ≌ ModCat.{w} C :=
  ((projYoneda C).op.additiveWhiskeringLeft AddCommGrpCat.{w}).asEquivalence

/-- The forward functor of the equivalence is precomposition with the opposite of Yoneda. -/
@[simp]
theorem modCatProjEquiv_functor :
    (modCatProjEquiv.{w} C).functor = (projYoneda C).op.additiveWhiskeringLeft AddCommGrpCat.{w} :=
  (rfl)

open scoped TauCeti.ModCat in
/-- For an {lean}`R`-linear category {lean}`C`, restriction of modules along {lean}`projYoneda C` is
{lean}`R`-linear, for the structures on modules induced by {lean}`proj C` and by {lean}`C`
({name}`TauCeti.ModCat.linear`). -/
instance modCatProjEquiv_functor_linear (R : Type*) [Ring R] [Linear R C] :
    (modCatProjEquiv.{w} C).functor.Linear R :=
  inferInstanceAs (((projYoneda C).op.additiveWhiskeringLeft AddCommGrpCat.{w}).Linear R)

end TauCeti.ModCat

namespace CategoryTheory.Equivalence

open TauCeti.ModCat

universe v₁ v₂ u₁ u₂

section congrProj

variable {C : Type u₁} [Category.{v} C] [Preadditive C] {D : Type u₂} [Category.{v} D]
  [Preadditive D]

/-- An equivalence of module categories over preadditive categories with common morphism
universe $`v`, essentially small in $`v`, with module values in $`v`, restricts to an equivalence of
their finitely generated projectives. These are the projective finitely presentable modules, a
property preserved by every equivalence. -/
-- `@[expose]` is needed by `congrProj_functor_map_hom` and `congrProj_inverse_map_hom`: their
-- statements typecheck only because `congrProj_functor_obj_obj` and `congrProj_inverse_obj_obj`
-- hold by `rfl`, through the `ObjectProperty.lift` inside Mathlib's `congrFullSubcategory`.
@[expose] noncomputable def congrProj [EssentiallySmall.{v} C] [EssentiallySmall.{v} D]
    (e : TauCeti.ModCat.{v} C ≌ TauCeti.ModCat.{v} D) :
    (proj C).FullSubcategory ≌ (proj D).FullSubcategory :=
  e.congrFullSubcategory <| by
    ext F
    simp only [ObjectProperty.prop_inverseImage_iff, proj_iff_projective_and_isFinitelyPresentable,
      e.map_projective_iff, isCardinalPresentable_iff_of_isEquivalence]

/-- On objects, the restricted equivalence applies the module equivalence. -/
@[simp]
theorem congrProj_functor_obj_obj [EssentiallySmall.{v} C] [EssentiallySmall.{v} D]
    (e : TauCeti.ModCat.{v} C ≌ TauCeti.ModCat.{v} D) (P : (proj C).FullSubcategory) :
    (e.congrProj.functor.obj P).obj = e.functor.obj P.obj :=
  (rfl)

/-- On morphisms, the restricted equivalence applies the module equivalence. -/
@[simp]
theorem congrProj_functor_map_hom [EssentiallySmall.{v} C] [EssentiallySmall.{v} D]
    (e : TauCeti.ModCat.{v} C ≌ TauCeti.ModCat.{v} D) {P Q : (proj C).FullSubcategory}
    (f : P ⟶ Q) : (e.congrProj.functor.map f).hom = e.functor.map f.hom :=
  (rfl)

/-- On objects, the inverse of the restricted equivalence applies the inverse module
equivalence. -/
@[simp]
theorem congrProj_inverse_obj_obj [EssentiallySmall.{v} C] [EssentiallySmall.{v} D]
    (e : TauCeti.ModCat.{v} C ≌ TauCeti.ModCat.{v} D) (P : (proj D).FullSubcategory) :
    (e.congrProj.inverse.obj P).obj = e.inverse.obj P.obj :=
  (rfl)

/-- On morphisms, the inverse of the restricted equivalence applies the inverse module
equivalence. -/
@[simp]
theorem congrProj_inverse_map_hom [EssentiallySmall.{v} C] [EssentiallySmall.{v} D]
    (e : TauCeti.ModCat.{v} C ≌ TauCeti.ModCat.{v} D) {P Q : (proj D).FullSubcategory}
    (f : P ⟶ Q) : (e.congrProj.inverse.map f).hom = e.inverse.map f.hom :=
  (rfl)

open scoped TauCeti.ModCat in
/-- The restriction to finitely generated projectives of an {lean}`R`-linear equivalence of module
categories is {lean}`R`-linear. -/
instance congrProj_functor_linear (R : Type*) [Ring R] [Linear R C] [Linear R D]
    [EssentiallySmall.{v} C] [EssentiallySmall.{v} D]
    (e : TauCeti.ModCat.{v} C ≌ TauCeti.ModCat.{v} D) [e.functor.Linear R] :
    e.congrProj.functor.Linear R where
  map_smul f r := ObjectProperty.hom_ext _ (e.functor.map_smul r f.hom)

end congrProj

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] {D : Type u₂} [Category.{v₂} D]
  [Preadditive D]

/-- An equivalence between the finitely generated projectives of two preadditive categories
induces an equivalence of their module categories, in every module universe: both module
categories are equivalent to modules over the finitely generated projectives. -/
-- The functor `e.functor` is additive by `CategoryTheory.Functor.additive_of_isRightAdjoint`.
noncomputable def modCatOfProj (e : (proj C).FullSubcategory ≌ (proj D).FullSubcategory) :
    TauCeti.ModCat.{w} C ≌ TauCeti.ModCat.{w} D :=
  (modCatProjEquiv.{w} C).symm.trans (e.restrictModCat.symm.trans (modCatProjEquiv.{w} D))

/-- The induced functor on modules extends a module to the finitely generated projectives,
transports it along {lean}`e`, and restricts it to representables. -/
theorem modCatOfProj_functor (e : (proj C).FullSubcategory ≌ (proj D).FullSubcategory) :
    (e.modCatOfProj : TauCeti.ModCat.{w} C ≌ _).functor = (modCatProjEquiv.{w} C).inverse ⋙
      e.restrictModCat.inverse ⋙ (modCatProjEquiv.{w} D).functor :=
  (rfl)

/-- The inverse functor on modules extends a module to the finitely generated projectives,
restricts it along {lean}`e`, and restricts it to representables. -/
theorem modCatOfProj_inverse (e : (proj C).FullSubcategory ≌ (proj D).FullSubcategory) :
    (e.modCatOfProj : TauCeti.ModCat.{w} C ≌ _).inverse = (modCatProjEquiv.{w} D).inverse ⋙
      e.restrictModCat.functor ⋙ (modCatProjEquiv.{w} C).functor :=
  (rfl)

open scoped TauCeti.ModCat in
/-- An {lean}`R`-linear equivalence of finitely generated projectives induces an {lean}`R`-linear
equivalence of module categories, in every module universe. -/
instance modCatOfProj_functor_linear (R : Type*) [Ring R] [Linear R C] [Linear R D]
    (e : (proj C).FullSubcategory ≌ (proj D).FullSubcategory) [e.functor.Linear R] :
    (e.modCatOfProj : TauCeti.ModCat.{w} C ≌ _).functor.Linear R :=
  inferInstanceAs (((modCatProjEquiv.{w} C).inverse ⋙ e.restrictModCat.inverse ⋙
    (modCatProjEquiv.{w} D).functor).Linear R)

end CategoryTheory.Equivalence

namespace TauCeti.ModCat

universe v₁ v₂ u₁ u₂

section

variable {C : Type u₁} [Category.{v} C] [Preadditive C] {D : Type u₂} [Category.{v} D]
  [Preadditive D]

/-- *Morita equivalence of preadditive categories.* Two preadditive categories with common
morphism universe $`v`, essentially small in $`v`, have equivalent module categories with values in
$`v` if and only if their categories of finitely generated projective modules are equivalent. -/
theorem nonempty_equivalence_iff_nonempty_projEquivalence [EssentiallySmall.{v} C]
    [EssentiallySmall.{v} D] :
    Nonempty (ModCat.{v} C ≌ ModCat.{v} D) ↔
      Nonempty ((proj C).FullSubcategory ≌ (proj D).FullSubcategory) :=
  ⟨fun ⟨e⟩ ↦ ⟨e.congrProj⟩, fun ⟨e⟩ ↦ ⟨e.modCatOfProj⟩⟩

/-- Morita equivalence of essentially small preadditive categories transfers between module
universes: an equivalence of module categories in the morphism universe induces one in every
module universe. -/
theorem nonempty_equivalence_univ_of_nonempty_equivalence [EssentiallySmall.{v} C]
    [EssentiallySmall.{v} D] (h : Nonempty (ModCat.{v} C ≌ ModCat.{v} D)) :
    Nonempty (ModCat.{w} C ≌ ModCat.{w} D) :=
  let ⟨e⟩ := h
  ⟨e.congrProj.modCatOfProj⟩

open scoped TauCeti.ModCat in
/-- *{lean}`R`-linear Morita equivalence of preadditive categories.* Two {lean}`R`-linear categories
with common morphism universe $`v`, essentially small in $`v`, have {lean}`R`-linearly equivalent
module categories with values in $`v` if and only if their categories of finitely generated
projective modules are {lean}`R`-linearly equivalent. Modules carry the {lean}`R`-linear structure
induced by the source ({name}`TauCeti.ModCat.linear`). -/
theorem exists_linear_equivalence_iff_exists_linear_projEquivalence (R : Type*) [Ring R]
    [Linear R C] [Linear R D] [EssentiallySmall.{v} C] [EssentiallySmall.{v} D] :
    (∃ e : ModCat.{v} C ≌ ModCat.{v} D, e.functor.Linear R) ↔
      ∃ e : (proj C).FullSubcategory ≌ (proj D).FullSubcategory, e.functor.Linear R :=
  ⟨fun ⟨e, _⟩ ↦ ⟨e.congrProj, inferInstance⟩, fun ⟨e, _⟩ ↦ ⟨e.modCatOfProj, inferInstance⟩⟩

end

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] {D : Type u₂} [Category.{v₂} D]
  [Preadditive D]

/-- Two preadditive categories have equivalent categories of finitely generated projective
modules if and only if their idempotent completions of finite matrices are equivalent. -/
theorem nonempty_projEquivalence_iff_nonempty_karoubiMatEquivalence :
    Nonempty ((proj C).FullSubcategory ≌ (proj D).FullSubcategory) ↔
      Nonempty (Karoubi (Mat_ C) ≌ Karoubi (Mat_ D)) :=
  ⟨fun ⟨e⟩ ↦ ⟨(karoubiMatEquivProj C).trans (e.trans (karoubiMatEquivProj D).symm)⟩,
    fun ⟨e⟩ ↦ ⟨(karoubiMatEquivProj C).symm.trans (e.trans (karoubiMatEquivProj D))⟩⟩

open scoped TauCeti.ModCat in
/-- For {lean}`R`-linear categories, the categories of finitely generated projective modules are
{lean}`R`-linearly equivalent if and only if the idempotent completions of finite matrices are. -/
theorem exists_linear_projEquivalence_iff_exists_linear_karoubiMatEquivalence (R : Type*)
    [Ring R] [Linear R C] [Linear R D] :
    (∃ e : (proj C).FullSubcategory ≌ (proj D).FullSubcategory, e.functor.Linear R) ↔
      ∃ e : Karoubi (Mat_ C) ≌ Karoubi (Mat_ D), e.functor.Linear R :=
  ((karoubiMatEquivProj C).exists_linear_congr R (karoubiMatEquivProj D)).symm

section Invertible

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [EssentiallySmall.{v} C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [EssentiallySmall.{v} D]

/-- *Invertible bimodules give Morita equivalences.* If a $`(D, C)`-bimodule {lean}`P` and a
$`(C, D)`-bimodule {lean}`Q` satisfy $`Q \otimes_D P \cong C(-, -)` and
$`P \otimes_C Q \cong D(-, -)`, then tensoring with {lean}`P` is an equivalence of module categories
whose inverse is tensoring with {lean}`Q`. -/
noncomputable def Bimod.tensorLeftEquivalence (P : Bimod.{v} D C) (Q : Bimod.{v} C D)
    (eQP : (Bimod.tensor.obj Q).obj P ≅ regularBimod C)
    (ePQ : (Bimod.tensor.obj P).obj Q ≅ regularBimod D) : ModCat.{v} C ≌ ModCat.{v} D :=
  CategoryTheory.Equivalence.mk (Bimod.tensorLeft P) (Bimod.tensorLeft Q)
    ((Bimod.tensorLeftRegularIso C).symm ≪≫ (Bimod.tensorLeftMapIso eQP).symm ≪≫
      Bimod.tensorLeftTensorIso Q P)
    ((Bimod.tensorLeftTensorIso P Q).symm ≪≫ Bimod.tensorLeftMapIso ePQ ≪≫
      Bimod.tensorLeftRegularIso D)

/-- The forward functor of the equivalence tensors with {lean}`P`. -/
@[simp]
theorem Bimod.tensorLeftEquivalence_functor (P : Bimod.{v} D C) (Q : Bimod.{v} C D)
    (eQP : (Bimod.tensor.obj Q).obj P ≅ regularBimod C)
    (ePQ : (Bimod.tensor.obj P).obj Q ≅ regularBimod D) :
    (Bimod.tensorLeftEquivalence P Q eQP ePQ).functor = Bimod.tensorLeft P :=
  (rfl)

/-- The inverse functor of the equivalence tensors with {lean}`Q`. -/
@[simp]
theorem Bimod.tensorLeftEquivalence_inverse (P : Bimod.{v} D C) (Q : Bimod.{v} C D)
    (eQP : (Bimod.tensor.obj Q).obj P ≅ regularBimod C)
    (ePQ : (Bimod.tensor.obj P).obj Q ≅ regularBimod D) :
    (Bimod.tensorLeftEquivalence P Q eQP ePQ).inverse = Bimod.tensorLeft Q :=
  (rfl)

/-- *Morita equivalence via invertible bimodules.* The module categories of {lean}`C` and {lean}`D`
are equivalent if and only if there are bimodules $`P \in \operatorname{Bimod}(D, C)` and
$`Q \in \operatorname{Bimod}(C, D)` with $`Q \otimes_D P \cong C(-, -)` and
$`P \otimes_C Q \cong D(-, -)`. -/
theorem nonempty_equivalence_iff_exists_invertible_bimod :
    Nonempty (ModCat.{v} C ≌ ModCat.{v} D) ↔
      ∃ (P : Bimod.{v} D C) (Q : Bimod.{v} C D),
        Nonempty ((Bimod.tensor.obj Q).obj P ≅ regularBimod C) ∧
          Nonempty ((Bimod.tensor.obj P).obj Q ≅ regularBimod D) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨P, Q, ⟨eQP⟩, ⟨ePQ⟩⟩ ↦ ⟨Bimod.tensorLeftEquivalence P Q eQP ePQ⟩⟩
  -- Both functors of `e` are tensoring with their Eilenberg–Watts bimodules, and the
  -- composites of these bimodules are detected by tensoring.
  let eP := Bimod.tensorLeftEilenbergWattsIso e.functor
  let eQ := Bimod.tensorLeftEilenbergWattsIso e.inverse
  refine ⟨Bimod.eilenbergWatts e.functor, Bimod.eilenbergWatts e.inverse, ?_, ?_⟩
  · exact Bimod.nonempty_iso_iff_nonempty_tensorLeft_iso.2
      ⟨Bimod.tensorLeftTensorIso _ _ ≪≫ Functor.isoWhiskerRight eP _ ≪≫
        Functor.isoWhiskerLeft _ eQ ≪≫ e.unitIso.symm ≪≫ (Bimod.tensorLeftRegularIso C).symm⟩
  · exact Bimod.nonempty_iso_iff_nonempty_tensorLeft_iso.2
      ⟨Bimod.tensorLeftTensorIso _ _ ≪≫ Functor.isoWhiskerRight eQ _ ≪≫
        Functor.isoWhiskerLeft _ eP ≪≫ e.counitIso ≪≫ (Bimod.tensorLeftRegularIso D).symm⟩

end Invertible

/-- *The Morita theorem for preadditive categories.* For preadditive categories {lean}`C` and
{lean}`D` with common morphism universe $`v`, essentially small in $`v`, the following are
equivalent:
1. their module categories $`\operatorname{ModCat}_v(C)` and $`\operatorname{ModCat}_v(D)` are
   equivalent;
2. their categories of finitely generated projective modules are equivalent;
3. the idempotent completions {lean}`Karoubi (Mat_ C)` and {lean}`Karoubi (Mat_ D)` are equivalent;
4. there are bimodules $`P \in \operatorname{Bimod}(D, C)` and $`Q \in \operatorname{Bimod}(C, D)`
   with $`Q \otimes_D P \cong C(-, -)` and $`P \otimes_C Q \cong D(-, -)`. -/
theorem morita_tfae (C : Type u₁) [Category.{v} C] [Preadditive C] [EssentiallySmall.{v} C]
    (D : Type u₂) [Category.{v} D] [Preadditive D] [EssentiallySmall.{v} D] :
    List.TFAE
      [Nonempty (ModCat.{v} C ≌ ModCat.{v} D),
        Nonempty ((proj C).FullSubcategory ≌ (proj D).FullSubcategory),
        Nonempty (Karoubi (Mat_ C) ≌ Karoubi (Mat_ D)),
        ∃ (P : Bimod.{v} D C) (Q : Bimod.{v} C D),
          Nonempty ((Bimod.tensor.obj Q).obj P ≅ regularBimod C) ∧
            Nonempty ((Bimod.tensor.obj P).obj Q ≅ regularBimod D)] := by
  tfae_have 1 ↔ 2 := nonempty_equivalence_iff_nonempty_projEquivalence
  tfae_have 2 ↔ 3 := nonempty_projEquivalence_iff_nonempty_karoubiMatEquivalence
  tfae_have 1 ↔ 4 := nonempty_equivalence_iff_exists_invertible_bimod
  tfae_finish

end TauCeti.ModCat
