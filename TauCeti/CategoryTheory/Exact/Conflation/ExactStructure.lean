/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import TauCeti.CategoryTheory.Exact.Conflation
public import TauCeti.CategoryTheory.Exact.Product
public import TauCeti.CategoryTheory.Exact.ShortComplex
import TauCeti.CategoryTheory.Exact.ThreeByThree
import TauCeti.CategoryTheory.Preadditive.AdditiveFunctor.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The exact category of conflations

For an exact structure $`E` on an additive category $`C`, the category
{name (full := TauCeti.ExactStructure.ConflationCategory)}`ConflationCategory` of conflations of
$`E` carries the componentwise exact structure {forward}`TauCeti.ExactStructure.conflationCategory`
of $`E`. A short complex of conflations is a $`3 \times 3` diagram whose rows are conflations; it
is a conflation of {forward (full := TauCeti.ExactStructure.conflationCategory)}`conflationCategory`
exactly when each of its three columns is a conflation of $`E`. Quillen's additivity theorem is a
statement about this exact category.

The category of conflations is the full subcategory of $`\operatorname{ShortComplex}(C)` on the
conflations of $`E`. For the componentwise exact structure
{name}`TauCeti.ExactStructure.shortComplex` of $`E` on short complexes, this subcategory is closed
under extensions by the $`3 \times 3` lemma for the middle row, so it inherits an exact structure.
The $`3 \times 3` lemmas for the outer rows show that a morphism of conflations is an inflation, or
a deflation, exactly when its three components are.

The subobject, total object and quotient functors $`\pi_1`, $`\pi_2`, $`\pi_3` from conflations to
$`C` (often written $`s`, $`t`, $`q`) are exact. Conversely, by the $`3 \times 3` lemma for the
middle column, a functor to the category of conflations is exact as soon as its subobject and
quotient components are. A short complex $`F_1 \longrightarrow F_2 \longrightarrow F_3` of functors
which is a conflation at every object defines a functor to conflations with components $`F_1`,
$`F_2`, $`F_3`, which is therefore exact when $`F_1` and $`F_3` are. The split-sequence functor
$`(X, Z) \mapsto (X \longrightarrow X \boxplus Z \longrightarrow Z)` is exact, is a section of
$`(\pi_1, \pi_3)`, and its total object is the biproduct of $`X` and $`Z`. Unless every object of
$`C` is zero, the category of conflations is not balanced, so it is not abelian.

## Main definitions

* {forward}`TauCeti.ExactStructure.conflationCategory`: the exact structure on the category of
  conflations.
* {forward}`TauCeti.ExactStructure.ConflationCategory.idZero` and
  {forward}`TauCeti.ExactStructure.ConflationCategory.zeroId`: the split conflations
  $`X \longrightarrow X \longrightarrow 0` and $`0 \longrightarrow Z \longrightarrow Z`.
* {forward}`TauCeti.ExactStructure.ConflationCategory.biprodShortComplexFunctor`: the split-sequence
  functor from $`C \times C` to {name}`TauCeti.ExactStructure.ConflationCategory` of $`E`.

## Main results

* {forward}`TauCeti.ExactStructure.isExtensionClosed_conflation`: the conflations of $`E` form an
  extension-closed property of short complexes.
* {forward}`TauCeti.ExactStructure.conflationCategory_conflation_iff`,
  {forward}`TauCeti.ExactStructure.conflationCategory_isInflation_iff` and
  {forward}`TauCeti.ExactStructure.conflationCategory_isDeflation_iff`: conflations, inflations and
  deflations of conflations are detected componentwise.
* {forward}`TauCeti.ExactStructure.isConflationExact_π₁_conflationCategory` and its two siblings:
  the subobject, total object and quotient functors are exact.
* {forward}`TauCeti.ExactStructure.ConflationCategory.conflation_idZero_zeroId`: a conflation
  $`X \longrightarrow Y \longrightarrow Z` is an extension of
  $`0 \longrightarrow Z \longrightarrow Z` by $`X \longrightarrow X \longrightarrow 0` in the exact
  category of conflations.
* {forward}`TauCeti.ExactStructure.isConflationExact_ι_conflationCategory` and
  {forward}`TauCeti.ExactStructure.reflectsConflations_ι_conflationCategory`: the inclusion into
  short complexes preserves and reflects conflations.
* {forward}`TauCeti.ExactStructure.isConflationExact_conflationCategory_iff`: a functor to
  conflations is exact exactly when its subobject and quotient components are, with
  {forward}`TauCeti.ExactStructure.ConflationCategory.isConflationExact_lift` for the functor
  {name}`TauCeti.ConflationClass.ConflationCategory.lift` given by a short complex of functors.
* {forward}`TauCeti.ExactStructure.ConflationCategory.isConflationExact_biprodShortComplexFunctor`,
  {forward}`TauCeti.ExactStructure.ConflationCategory.biprodShortComplexFunctor_comp_prod'` and
  {forward}`TauCeti.ExactStructure.ConflationCategory.biprodShortComplexFunctorCompπ₂Iso`: the
  split-sequence functor is exact, is a section of $`(\pi_1, \pi_3)`, and composed with $`\pi_2` it
  is the biproduct of the two projections $`C \times C \to C`.
* {forward}`TauCeti.ExactStructure.not_balanced_conflationCategory` and
  {forward}`TauCeti.ExactStructure.isEmpty_abelian_conflationCategory`: if $`C` has a nonzero
  object, the category of conflations is not balanced, and carries no abelian structure.

## Implementation notes

{forward (full := TauCeti.ExactStructure.ConflationCategory.biprodShortComplexFunctor)}`biprodShortComplexFunctor`
is {attr}`@[expose]`d, like {name}`TauCeti.ConflationClass.ConflationCategory.lift`, so that the
conflation it assigns to an object is definitionally the expected short complex. Without that, the
components of its values on morphisms could not be stated with the expected types. For the same
reason the split conflations
{forward (full := TauCeti.ExactStructure.ConflationCategory.idZero)}`idZero` and
{forward (full := TauCeti.ExactStructure.ConflationCategory.zeroId)}`zeroId` are abbreviations, like
{name}`TauCeti.biprodShortComplex`.

## References

* Theo Bühler, _Exact categories_, Expositiones Mathematicae *28* (2010), 1--69,
  {url}`https://arxiv.org/abs/0811.1480`, Corollary 3.6 (the $`3 \times 3` lemma), Exercise 3.9
  (Heller) and Remark 3.10.
* Charles A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Chapter II,
  Section 9.3 (extension categories), and Chapter V, Example 1.1.1.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits ConflationClass.ConflationCategory

universe v v' u u'

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace ExactStructure

variable [HasZeroObject C] [HasBinaryBiproducts C] (E : ExactStructure C)

/-- *The $`3 \times 3` lemma as extension closure.* For the componentwise exact structure on short
complexes, the conflations of {lean}`E` are closed under extensions: in a $`3 \times 3` diagram with
conflation columns and outer rows, the middle row is a conflation. -/
theorem isExtensionClosed_conflation : E.shortComplex.IsExtensionClosed E.Conflation where
  prop_X₂ hD h₁ h₃ := by
    obtain ⟨c₁, c₂, c₃⟩ := (E.shortComplex_conflation_iff _).1 hD
    exact E.conflation_X₂_of_conflation_X₁_of_conflation_X₃ c₁ c₂ c₃ h₁ h₃

/-- *The exact category of conflations.* The category of conflations of {lean}`E`, as an
extension-closed full subcategory of {lean}`ShortComplex C` with the componentwise exact structure.
A short complex of conflations is a conflation when each of its three sequences of components is a
conflation of {lean}`E` ({forward}`TauCeti.ExactStructure.conflationCategory_conflation_iff`). -/
noncomputable def conflationCategory : ExactStructure E.ConflationCategory :=
  E.shortComplex.fullSubcategory E.Conflation E.isExtensionClosed_conflation

/-- The exact structure on conflations is induced by the componentwise exact structure on short
complexes, as on any extension-closed full subcategory. -/
theorem conflationCategory_def :
    E.conflationCategory =
      E.shortComplex.fullSubcategory E.Conflation E.isExtensionClosed_conflation :=
  (rfl)

variable {E}

/-- A short complex of conflations is a conflation of the exact category of conflations exactly
when its three sequences of components are conflations of {lean}`E`. -/
@[simp]
theorem conflationCategory_conflation_iff (D : ShortComplex E.ConflationCategory) :
    E.conflationCategory.Conflation D ↔ E.Conflation (D.map (π₁ E.toConflationClass)) ∧
      E.Conflation (D.map (π₂ E.toConflationClass)) ∧
        E.Conflation (D.map (π₃ E.toConflationClass)) :=
  (fullSubcategory_conflation_iff _ D).trans (E.shortComplex_conflation_iff _)

/-- A morphism of conflations is an inflation of the exact category of conflations exactly when
its three components are inflations of {lean}`E`. -/
@[simp]
theorem conflationCategory_isInflation_iff {S T : E.ConflationCategory} (φ : S ⟶ T) :
    E.conflationCategory.IsInflation φ ↔
      E.IsInflation φ.hom.τ₁ ∧ E.IsInflation φ.hom.τ₂ ∧ E.IsInflation φ.hom.τ₃ := by
  refine ((ConflationClass.isInflation_iff _ φ).trans ?_).trans
    ((ConflationClass.isInflation_iff _ φ.hom).symm.trans (E.shortComplex_isInflation_iff φ.hom))
  constructor
  · rintro ⟨Z, p, zero, hD⟩
    exact ⟨Z.obj, p.hom, by simpa using (ι E.toConflationClass).congr_map zero,
      (fullSubcategory_conflation_iff _ _).1 hD⟩
  · rintro ⟨Z, p, zero, hD⟩
    -- The componentwise cokernel `Z` of `φ` is a conflation by the `3 × 3` lemma for the bottom
    -- row.
    obtain ⟨c₁, c₂, c₃⟩ := (E.shortComplex_conflation_iff _).1 hD
    have hZ : E.Conflation Z := E.conflation_X₃_of_conflation_X₁ c₁ c₂ c₃ S.property T.property
    exact ⟨⟨Z, hZ⟩, ObjectProperty.homMk p, ObjectProperty.hom_ext _ (by simpa using zero),
      (fullSubcategory_conflation_iff _ _).2 hD⟩

/-- A morphism of conflations is a deflation of the exact category of conflations exactly when
its three components are deflations of {lean}`E`. -/
@[simp]
theorem conflationCategory_isDeflation_iff {S T : E.ConflationCategory} (φ : S ⟶ T) :
    E.conflationCategory.IsDeflation φ ↔
      E.IsDeflation φ.hom.τ₁ ∧ E.IsDeflation φ.hom.τ₂ ∧ E.IsDeflation φ.hom.τ₃ := by
  refine ((ConflationClass.isDeflation_iff _ φ).trans ?_).trans
    ((ConflationClass.isDeflation_iff _ φ.hom).symm.trans (E.shortComplex_isDeflation_iff φ.hom))
  constructor
  · rintro ⟨X, i, zero, hD⟩
    exact ⟨X.obj, i.hom, by simpa using (ι E.toConflationClass).congr_map zero,
      (fullSubcategory_conflation_iff _ _).1 hD⟩
  · rintro ⟨X, i, zero, hD⟩
    -- The componentwise kernel `X` of `φ` is a conflation by the `3 × 3` lemma for the top row.
    obtain ⟨c₁, c₂, c₃⟩ := (E.shortComplex_conflation_iff _).1 hD
    have hX : E.Conflation X := E.conflation_X₁_of_conflation_X₃ c₁ c₂ c₃ T.property S.property
    exact ⟨⟨X, hX⟩, ObjectProperty.homMk i, ObjectProperty.hom_ext _ (by simpa using zero),
      (fullSubcategory_conflation_iff _ _).2 hD⟩

variable (E)

/-- The subobject functor from conflations is exact. -/
theorem isConflationExact_π₁_conflationCategory :
    E.conflationCategory.IsConflationExact E (π₁ E.toConflationClass) :=
  ⟨fun hD => ((conflationCategory_conflation_iff _).1 hD).1⟩

/-- The total object functor from conflations is exact. -/
theorem isConflationExact_π₂_conflationCategory :
    E.conflationCategory.IsConflationExact E (π₂ E.toConflationClass) :=
  ⟨fun hD => ((conflationCategory_conflation_iff _).1 hD).2.1⟩

/-- The quotient functor from conflations is exact. -/
theorem isConflationExact_π₃_conflationCategory :
    E.conflationCategory.IsConflationExact E (π₃ E.toConflationClass) :=
  ⟨fun hD => ((conflationCategory_conflation_iff _).1 hD).2.2⟩

/-- The inclusion of conflations into short complexes is exact for the componentwise exact
structure. -/
theorem isConflationExact_ι_conflationCategory :
    E.conflationCategory.IsConflationExact E.shortComplex (ι E.toConflationClass) :=
  isConflationExact_ι E.isExtensionClosed_conflation

/-- The inclusion of conflations into short complexes reflects conflations. -/
theorem reflectsConflations_ι_conflationCategory :
    E.conflationCategory.ReflectsConflations E.shortComplex (ι E.toConflationClass) :=
  reflectsConflations_ι E.isExtensionClosed_conflation

variable {E} {B : Type u'} [Category.{v'} B] [Preadditive B] [HasZeroObject B]
  [HasBinaryBiproducts B] {E' : ExactStructure B}

/-- *Exact functors to conflations.* A functor to the category of conflations is exact exactly
when its subobject and quotient components are exact. Its total object component is then exact
too, by {name}`TauCeti.ExactStructure.isConflationExact_π₂_conflationCategory`. -/
theorem isConflationExact_conflationCategory_iff (F : B ⥤ E.ConflationCategory) [F.Additive] :
    E'.IsConflationExact E.conflationCategory F ↔
      E'.IsConflationExact E (F ⋙ π₁ E.toConflationClass) ∧
        E'.IsConflationExact E (F ⋙ π₃ E.toConflationClass) := by
  refine ⟨fun hF => ⟨hF.comp (isConflationExact_π₁_conflationCategory E),
    hF.comp (isConflationExact_π₃_conflationCategory E)⟩, fun ⟨h₁, h₃⟩ => ⟨fun {D} hD => ?_⟩⟩
  have c₁ := h₁.map_conflation hD
  have c₃ := h₃.map_conflation hD
  -- The rows of the `3 × 3` diagram `(D.map F).map ι` are the conflations `F.obj D.Xᵢ`, and its
  -- columns are the images of `D` under the three component functors of `F`. Its outer columns
  -- are conflations, so its middle column is one by the `3 × 3` lemma for the middle column.
  exact (conflationCategory_conflation_iff _).2 ⟨c₁,
    E.conflation_map_π₂_of_conflation_map_π₁_of_conflation_map_π₃
      (D := (D.map F).map (ι E.toConflationClass)) (F.obj D.X₁).property
      (F.obj D.X₂).property (F.obj D.X₃).property c₁ c₃, c₃⟩

namespace ConflationCategory

/-- *Conflations of exact functors.* A short complex $`F_1 \longrightarrow F_2 \longrightarrow F_3`
of additive functors which is a conflation at every object lifts to an exact functor to the category
of conflations as soon as $`F_1` and $`F_3` are exact. -/
theorem isConflationExact_lift (S : ShortComplex (B ⥤ C))
    (hS : ∀ X, E.Conflation (S.map ((evaluation B C).obj X))) [S.X₁.Additive] [S.X₂.Additive]
    [S.X₃.Additive] (h₁ : E'.IsConflationExact E S.X₁) (h₃ : E'.IsConflationExact E S.X₃) :
    E'.IsConflationExact E.conflationCategory (lift S hS) :=
  -- The subobject and quotient components of `lift S hS` are `S.X₁` and `S.X₃` by definition
  -- (`lift_comp_π₁`, `lift_comp_π₃`).
  (isConflationExact_conflationCategory_iff _).2 ⟨h₁, h₃⟩

variable (E)

section Split

open ZeroObject

/-- The conflation $`X \longrightarrow X \longrightarrow 0`, as an object of the category of
conflations. -/
noncomputable abbrev idZero (X : C) : E.ConflationCategory :=
  ⟨.mk (𝟙 X) (0 : X ⟶ 0) (by simp), E.conflation_id_zero X⟩

/-- The conflation $`0 \longrightarrow Z \longrightarrow Z`, as an object of the category of
conflations. -/
noncomputable abbrev zeroId (Z : C) : E.ConflationCategory :=
  ⟨.mk (0 : 0 ⟶ Z) (𝟙 Z) (by simp), E.conflation_zero_id Z⟩

/-- *A conflation is an extension of its outer terms.* In the exact category of conflations, a
conflation $`X \longrightarrow Y \longrightarrow Z` is an extension of the conflation
$`0 \longrightarrow Z \longrightarrow Z` by the conflation $`X \longrightarrow X \longrightarrow 0`.
-/
theorem conflation_idZero_zeroId (S : E.ConflationCategory) :
    E.conflationCategory.Conflation
      (ShortComplex.mk (homMk (𝟙 _) S.obj.f 0 : idZero E S.obj.X₁ ⟶ S)
        (homMk 0 S.obj.g (𝟙 _) : S ⟶ zeroId E S.obj.X₃) (by ext; simp)) :=
  (conflationCategory_conflation_iff _).2
    ⟨E.conflation_mk_of_eq (E.conflation_id_zero _) (by simp) (by simp),
      E.conflation_mk_of_eq S.property (by simp) (by simp),
      E.conflation_mk_of_eq (E.conflation_zero_id _) (by simp) (by simp)⟩

end Split

/-- The split-sequence functor $`(X, Z) \mapsto (X \longrightarrow X \boxplus Z \longrightarrow Z)`
from pairs of objects to conflations, the lift of the split short complex
$`\operatorname{fst} \longrightarrow \operatorname{fst} \boxplus \operatorname{snd} \longrightarrow \operatorname{snd}`
of functors {lean}`C × C ⥤ C` whose middle term is the pointwise biproduct. -/
@[expose] noncomputable def biprodShortComplexFunctor : C × C ⥤ E.ConflationCategory :=
  lift (.mk _ _ (pointwiseBinaryBicone (CategoryTheory.Prod.fst C C)
    (CategoryTheory.Prod.snd C C)).inl_snd) fun X ↦ E.conflation_biprodShortComplex X.1 X.2

@[simp]
theorem biprodShortComplexFunctor_obj_obj (X : C × C) :
    ((biprodShortComplexFunctor E).obj X).obj = biprodShortComplex X.1 X.2 :=
  (rfl)

@[simp]
theorem biprodShortComplexFunctor_map_hom_τ₁ {X Y : C × C} (φ : X ⟶ Y) :
    ((biprodShortComplexFunctor E).map φ).hom.τ₁ = φ.1 :=
  (rfl)

@[simp]
theorem biprodShortComplexFunctor_map_hom_τ₂ {X Y : C × C} (φ : X ⟶ Y) :
    ((biprodShortComplexFunctor E).map φ).hom.τ₂ = biprod.map φ.1 φ.2 :=
  (rfl)

@[simp]
theorem biprodShortComplexFunctor_map_hom_τ₃ {X Y : C × C} (φ : X ⟶ Y) :
    ((biprodShortComplexFunctor E).map φ).hom.τ₃ = φ.2 :=
  (rfl)

/-- The split-sequence functor is additive. -/
instance : (biprodShortComplexFunctor E).Additive :=
  -- The pointwise biproduct of the two projections is additive, being a binary product of
  -- additive functors.
  have : (pointwiseBinaryBicone (CategoryTheory.Prod.fst C C)
      (CategoryTheory.Prod.snd C C)).pt.Additive :=
    (additiveFunctor (C × C) C).prop_of_isLimit (pointwiseBinaryBicone.isBilimit _ _).isLimit
      (by rintro ⟨_ | _⟩ <;> dsimp [additiveFunctor] <;> infer_instance)
  lift_additive _ _

/-- The split-sequence functor is exact: on a pair of conflations, its subobject and quotient
components are the two conflations. -/
theorem isConflationExact_biprodShortComplexFunctor :
    (E.prod E).IsConflationExact E.conflationCategory (biprodShortComplexFunctor E) :=
  -- The subobject and quotient components of the split-sequence functor are the two projections
  -- `C × C ⥤ C` by definition (`lift_comp_π₁`, `lift_comp_π₃`).
  (isConflationExact_conflationCategory_iff _).2
    ⟨isConflationExact_fst_prod E E, isConflationExact_snd_prod E E⟩

/-- The split-sequence functor is a section of the pair $`(\pi_1, \pi_3)` of the subobject and
quotient functors. -/
theorem biprodShortComplexFunctor_comp_prod' :
    biprodShortComplexFunctor E ⋙ (π₁ E.toConflationClass).prod' (π₃ E.toConflationClass) =
      𝟭 (C × C) :=
  (rfl)

/-- The total object of the split sequence is the biproduct: the composite of the split-sequence
functor with the total object functor, which is the pointwise biproduct of the two projections
{lean}`C × C ⥤ C` ({name}`lift_comp_π₂`), is isomorphic to their biproduct in the functor category.
-/
noncomputable def biprodShortComplexFunctorCompπ₂Iso :
    biprodShortComplexFunctor E ⋙ π₂ E.toConflationClass ≅
      CategoryTheory.Prod.fst C C ⊞ CategoryTheory.Prod.snd C C :=
  biprod.uniqueUpToIso _ _
    (pointwiseBinaryBicone.isBilimit (CategoryTheory.Prod.fst C C) (CategoryTheory.Prod.snd C C))

@[simp]
theorem biprodShortComplexFunctorCompπ₂Iso_hom :
    (biprodShortComplexFunctorCompπ₂Iso E).hom =
      biprod.lift (pointwiseBinaryBicone (CategoryTheory.Prod.fst C C)
        (CategoryTheory.Prod.snd C C)).fst (pointwiseBinaryBicone _ _).snd :=
  (rfl)

@[simp]
theorem biprodShortComplexFunctorCompπ₂Iso_inv :
    (biprodShortComplexFunctorCompπ₂Iso E).inv =
      biprod.desc (pointwiseBinaryBicone (CategoryTheory.Prod.fst C C)
        (CategoryTheory.Prod.snd C C)).inl (pointwiseBinaryBicone _ _).inr :=
  (rfl)

end ConflationCategory

section NotAbelian

open ZeroObject

variable (E)

/-- *The category of conflations is not balanced.* If {lean}`C` has a nonzero object {lean}`X`, the
morphism
$`(0 \longrightarrow X \longrightarrow X) \longrightarrow (X \longrightarrow X \longrightarrow 0)`
of conflations given by the identity of {lean}`X` in the middle is a monomorphism and an
epimorphism, but not an isomorphism. -/
theorem not_balanced_conflationCategory {X : C} (hX : ¬ IsZero X) :
    ¬ Balanced E.ConflationCategory := by
  intro _
  let φ : ConflationCategory.zeroId E X ⟶ ConflationCategory.idZero E X := homMk 0 (𝟙 X) 0
  -- A morphism `ψ` with `ψ ≫ φ = 0` vanishes in the middle, hence on the quotient, whose map from
  -- the middle is an epimorphism; dually for `φ ≫ χ = 0`.
  have : Mono φ := Preadditive.mono_of_cancel_zero _ fun {U} ψ hψ => by
    have h₂ : ψ.hom.τ₂ = 0 := by simpa [φ] using congr((($hψ).hom).τ₂)
    refine ObjectProperty.hom_ext _ (ShortComplex.hom_ext _ _ ((isZero_zero C).eq_of_tgt _ _)
      (by simpa using h₂) ?_)
    rw [← cancel_epi U.obj.g]
    simpa [h₂] using ψ.hom.comm₂₃.symm
  have : Epi φ := Preadditive.epi_of_cancel_zero _ fun {V} χ hχ => by
    have h₂ : χ.hom.τ₂ = 0 := by simpa [φ] using congr((($hχ).hom).τ₂)
    refine ObjectProperty.hom_ext _ (ShortComplex.hom_ext _ _ ?_ (by simpa using h₂)
      ((isZero_zero C).eq_of_src _ _))
    rw [← cancel_mono V.obj.f]
    simpa [h₂] using χ.hom.comm₁₂
  have : IsIso φ := isIso_of_mono_of_epi φ
  exact hX ((isZero_zero C).of_iso (asIso φ.hom.τ₁).symm)

/-- *The category of conflations is not abelian.* If {lean}`C` has a nonzero object, the category of
conflations carries no abelian structure, since an abelian category is balanced. In particular the
exact structure {lean}`E.conflationCategory` is not the exact structure of an abelian category. -/
theorem isEmpty_abelian_conflationCategory {X : C} (hX : ¬ IsZero X) :
    IsEmpty (Abelian E.ConflationCategory) := by
  -- An abelian structure makes a category balanced, whatever the preadditive structure it carries.
  have h {D : Type _} [Category D] [Abelian D] : Balanced D := inferInstance
  exact ⟨fun _ => E.not_balanced_conflationCategory hX h⟩

end NotAbelian

end ExactStructure

end TauCeti
