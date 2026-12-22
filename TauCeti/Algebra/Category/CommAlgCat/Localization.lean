/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.Algebra.Category.CommAlgCat.BaseChange
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.Algebra.Category.CommAlgCat.FilteredColimits
import scripts.DocRoles

set_option doc.verso true

/-!
# Localization of bundled commutative algebras

For a submonoid $`M` of a commutative ring $`R`, invert the product of each finite subset of
$`M`. Inclusion of finite subsets gives a filtered diagram of principal localizations, whose
colimit is any localization of $`R` at $`M`. This presentation lets properties stable under
filtered colimits pass from principal localizations to arbitrary localizations. Since the
forgetful functor to commutative rings preserves filtered colimits, the same presentation holds for
the underlying rings ({forward}`Submonoid.localizationAwayRingCoconeIsColimit`).

The construction uses the universal property of localization, through Mathlib's
{name}`IsLocalization.liftAlgHom` and {name}`IsLocalization.algHom_subsingleton`.

In addition, every commutative $`R`-algebra $`A` localizes at {name}`Algebra.algebraMapSubmonoid` of
$`A` and $`M` to a commutative {name}`Localization` $`M`-algebra {name}`Localization` at
{name}`Algebra.algebraMapSubmonoid` of $`A` and $`M` via Mathlib's {name}`localizationAlgebra`. On
$`R`-algebra homomorphisms $`f` from $`A` to $`B`, {name}`IsLocalization.map` induces a
{name}`Localization` $`M`-algebra homomorphism acting as $`f` on canonical numerators, assembling
into {forward}`CommAlgCat.localizationFunctor` $`M` from {name}`CommAlgCat` $`R` to
{name}`CommAlgCat` of {name}`Localization` $`M` and agreeing as an $`R`-linear map with the
localized module map of $`f` ({forward}`CommAlgCat.localizationFunctor_map_toLinearMap`). On
objects, {forward}`CommAlgCat.localizationFunctor` $`M` is identified with
$`\operatorname{Localization}(\operatorname{algebraMapSubmonoid}(A, M))`
({forward}`CommAlgCat.localizationFunctorEquiv`), and as a functor it is naturally isomorphic to
{name}`CommAlgCat.extendScalars` $`R` to {name}`Localization` $`M`
({forward}`CommAlgCat.localizationFunctorIsoExtendScalars`).
-/

public section

open CategoryTheory Limits

universe u v

namespace Submonoid

open CommAlgCat

variable {R : Type u} [CommRing R] (M : Submonoid R)

/-- Morphisms from a localization are unique as morphisms of algebras over the base ring. -/
theorem isLocalization_hom_ext {A B : CommAlgCat.{u} R} [IsLocalization M A]
    (f g : A ⟶ B) : f = g :=
  hom_ext ((IsLocalization.algHom_subsingleton (S := A) (P := B) M).elim _ _)

/-- The diagram which inverts the product of a finite set of denominators. -/
noncomputable def localizationAwayDiagram : Finset M ⥤ CommAlgCat.{u} R where
  obj s := .of R (Localization.Away (∏ x ∈ s, (x : R)))
  map {s t} h := ofHom <| IsLocalization.Away.liftAlgHom (∏ x ∈ s, (x : R))
    (f := Algebra.ofId R (Localization.Away (∏ x ∈ t, (x : R))))
    (IsLocalization.Away.isUnit_of_dvd _
      (Finset.prod_dvd_prod_of_subset s t (fun x : M ↦ (x : R)) (leOfHom h)))
  map_id s := (Submonoid.powers (∏ x ∈ s, (x : R))).isLocalization_hom_ext _ _
  map_comp {s _ _} _ _ := (Submonoid.powers (∏ x ∈ s, (x : R))).isLocalization_hom_ext _ _

/-- Each stage of the principal-localization diagram is the expected localization algebra. -/
@[simp]
theorem localizationAwayDiagram_obj (s : Finset M) :
    (localizationAwayDiagram M).obj s = .of R (Localization.Away (∏ x ∈ s, (x : R))) := (rfl)

/-- A transition map lifts the base map to the larger principal localization. -/
@[simp]
theorem localizationAwayDiagram_map {s t : Finset M} (h : s ⟶ t) :
    eqToHom (localizationAwayDiagram_obj M s).symm ≫
        (localizationAwayDiagram M).map h ≫ eqToHom (localizationAwayDiagram_obj M t) = ofHom
      (IsLocalization.Away.liftAlgHom (∏ x ∈ s, (x : R))
        (f := Algebra.ofId R (Localization.Away (∏ x ∈ t, (x : R))))
        (IsLocalization.Away.isUnit_of_dvd _
          (Finset.prod_dvd_prod_of_subset s t (fun x : M ↦ (x : R)) (leOfHom h)))) := by
  unfold localizationAwayDiagram
  simp

variable (S : Type u) [CommRing S] [Algebra R S] [IsLocalization M S]

/-- The canonical cocone from principal localizations to a localization at all denominators. -/
noncomputable def localizationAwayCocone : Cocone (localizationAwayDiagram M) where
  pt := .of R S
  ι :=
    { app := fun s ↦ ofHom <| IsLocalization.Away.liftAlgHom (∏ x ∈ s, (x : R))
        (f := Algebra.ofId R S)
        (by
          rw [Algebra.ofId_apply, map_prod]
          exact IsUnit.prod_iff.mpr fun x _ ↦ IsLocalization.map_units S x)
      naturality := fun s t h ↦
        (Submonoid.powers (∏ x ∈ s, (x : R))).isLocalization_hom_ext
          (A := .of R (Localization.Away (∏ x ∈ s, (x : R)))) _ _ }

/-- The localization cocone has the specified localization algebra as its apex. -/
@[simp]
theorem localizationAwayCocone_pt : (localizationAwayCocone M S).pt = .of R S := (rfl)

/-- A leg of the localization cocone is the canonical lift to the full localization. -/
@[simp]
theorem localizationAwayCocone_ι_app (s : Finset M) :
    eqToHom (localizationAwayDiagram_obj M s).symm ≫
        (localizationAwayCocone M S).ι.app s ≫ eqToHom (localizationAwayCocone_pt M S) = ofHom
      (IsLocalization.Away.liftAlgHom (∏ x ∈ s, (x : R)) (f := Algebra.ofId R S)
        (by
          rw [Algebra.ofId_apply, map_prod]
          exact IsUnit.prod_iff.mpr fun x _ ↦ IsLocalization.map_units S x)) := by
  unfold localizationAwayCocone localizationAwayDiagram
  simp

/-- Every localization is the filtered colimit of principal localizations indexed by finite
sets of denominators. No finite generation, domain or Noetherian hypothesis is required. -/
noncomputable def localizationAwayCoconeIsColimit : IsColimit (localizationAwayCocone M S) := by
  classical
  refine
    { desc := fun c ↦ ofHom <| IsLocalization.liftAlgHom (M := M)
        (f := Algebra.ofId R c.pt) (fun x ↦ ?_)
      fac := fun c s ↦ ?_
      uniq := fun c m _ ↦ ?_ }
  · have hx : IsUnit (algebraMap R (Localization.Away (∏ y ∈ ({x} : Finset M), (y : R))) x) := by
      simpa using IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (∏ y ∈ ({x} : Finset M), (y : R)))
        (∏ y ∈ ({x} : Finset M), (y : R))
    let f : Localization.Away (∏ y ∈ ({x} : Finset M), (y : R)) →ₐ[R] c.pt :=
      (c.ι.app {x}).hom
    simpa only [Algebra.ofId_apply, AlgHom.commutes] using hx.map f
  · exact (Submonoid.powers (∏ x ∈ s, (x : R))).isLocalization_hom_ext
      (A := .of R (Localization.Away (∏ x ∈ s, (x : R)))) _ _
  · exact M.isLocalization_hom_ext (A := .of R S) _ _

/-- The principal localizations $`R[1/\prod s]` as commutative rings, with the canonical maps to the
localization {lean}`S` of {lean}`R` at {lean}`M`, which is the apex. -/
noncomputable abbrev localizationAwayRingCocone :
    Cocone (localizationAwayDiagram M ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u}) :=
  (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).mapCocone
    ((localizationAwayCocone M S).extend (eqToHom (localizationAwayCocone_pt M S)))

/-- The apex of {name}`Submonoid.localizationAwayRingCocone` is the localization {lean}`S`. -/
theorem localizationAwayRingCocone_pt : (localizationAwayRingCocone M S).pt = CommRingCat.of S :=
  rfl

/-- A leg of {name}`Submonoid.localizationAwayRingCocone` is the underlying ring map of the
corresponding leg of the {lean}`R`-algebra cocone {name}`Submonoid.localizationAwayCocone`. -/
theorem localizationAwayRingCocone_ι_app_hom (s : Finset M) :
    ((localizationAwayRingCocone M S).ι.app s).hom =
      ((localizationAwayCocone M S).ι.app s ≫
        eqToHom (localizationAwayCocone_pt M S)).hom.toRingHom :=
  rfl

/-- The legs of {name}`Submonoid.localizationAwayRingCocone` are {lean}`R`-algebra maps. -/
theorem localizationAwayRingCocone_ι_app_comp_algebraMap (s : Finset M) :
    ((localizationAwayRingCocone M S).ι.app s).hom.comp
        (algebraMap R ((localizationAwayDiagram M).obj s)) = algebraMap R S :=
  RingHom.ext fun x ↦
    (((localizationAwayCocone M S).extend (eqToHom (localizationAwayCocone_pt M S))).ι.app
      s).hom.commutes x

/-- As a commutative ring, every localization is the filtered colimit of the principal
localizations indexed by finite sets of denominators. -/
noncomputable def localizationAwayRingCoconeIsColimit :
    IsColimit (localizationAwayRingCocone M S) := by
  let U := forget₂ (CommAlgCat.{u} R) CommRingCat.{u}
  -- Forgetting the algebra structure preserves this filtered colimit: the forgetful functor
  -- to types preserves it, and the forgetful functor from rings to types reflects it.
  have : PreservesColimitsOfShape (Finset M) (U ⋙ forget CommRingCat) :=
    preservesColimitsOfShape_of_natIso (eqToIso HasForget₂.forget_comp).symm
  have : ReflectsColimit (localizationAwayDiagram M ⋙ U) (forget CommRingCat) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  have : PreservesColimit (localizationAwayDiagram M) U :=
    preservesColimit_of_reflects_of_preserves U (forget CommRingCat)
  exact isColimitOfPreserves U (IsColimit.extendIso _ (localizationAwayCoconeIsColimit M S))

end Submonoid

namespace CommAlgCat

variable {R : Type u} [CommRing R]

/-- The bundled {lean}`Localization M`-algebra
{lean}`Localization (Algebra.algebraMapSubmonoid A M)` associated with a commutative
{lean}`R`-algebra {lean}`A`. -/
noncomputable abbrev localizationObj (M : Submonoid R) (A : CommAlgCat.{v} R) :
    CommAlgCat.{v} (Localization M) :=
  CommAlgCat.of (Localization M) (Localization (Algebra.algebraMapSubmonoid A M))

private theorem algebraMapSubmonoid_le_comap (M : Submonoid R) {A B : CommAlgCat.{v} R}
    (f : A ⟶ B) :
    Algebra.algebraMapSubmonoid A M ≤
      (Algebra.algebraMapSubmonoid B M).comap f.hom.toRingHom := by
  rintro _ ⟨m, hm, rfl⟩
  exact ⟨m, hm, by simp⟩

/-- Two morphisms out of {lean}`localizationObj M A` in {lean}`CommAlgCat (Localization M)` agree
once they agree on canonical numerators from {lean}`A`. -/
theorem localizationObj_hom_ext {M : Submonoid R} {A : CommAlgCat.{v} R}
    {B : CommAlgCat.{v} (Localization M)} {f g : localizationObj M A ⟶ B}
    (h : ∀ a : A, f.hom (algebraMap A (Localization (Algebra.algebraMapSubmonoid A M)) a) =
      g.hom (algebraMap A (Localization (Algebra.algebraMapSubmonoid A M)) a)) :
    f = g := by
  apply hom_ext
  apply AlgHom.toRingHom_injective
  exact IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid A M) (RingHom.ext h)

/-- The {lean}`Localization M`-algebra homomorphism induced by $`f : A \longrightarrow B` in
{lean}`CommAlgCat R`. -/
noncomputable def localizationMap (M : Submonoid R) {A B : CommAlgCat.{v} R} (f : A ⟶ B) :
    localizationObj M A ⟶ localizationObj M B :=
  CommAlgCat.ofHom
    { toRingHom := IsLocalization.map (S := Localization (Algebra.algebraMapSubmonoid A M))
        (Localization (Algebra.algebraMapSubmonoid B M)) f.hom.toRingHom
        (algebraMapSubmonoid_le_comap M f)
      commutes' := by
        have h : (IsLocalization.map (S := Localization (Algebra.algebraMapSubmonoid A M))
            (Localization (Algebra.algebraMapSubmonoid B M)) f.hom.toRingHom
            (algebraMapSubmonoid_le_comap M f)).comp
              (algebraMap (Localization M) (Localization (Algebra.algebraMapSubmonoid A M))) =
            algebraMap (Localization M) (Localization (Algebra.algebraMapSubmonoid B M)) := by
          apply IsLocalization.ringHom_ext M
          ext x
          simp only [RingHom.comp_apply,
            ← IsScalarTower.algebraMap_apply R (Localization M)
                (Localization (Algebra.algebraMapSubmonoid A M)),
            ← IsScalarTower.algebraMap_apply R (Localization M)
                (Localization (Algebra.algebraMapSubmonoid B M)),
            IsScalarTower.algebraMap_apply R A (Localization (Algebra.algebraMapSubmonoid A M)),
            IsScalarTower.algebraMap_apply R B (Localization (Algebra.algebraMapSubmonoid B M))]
          rw [IsLocalization.map_eq]
          exact congrArg (algebraMap B (Localization (Algebra.algebraMapSubmonoid B M)))
            (f.hom.commutes x)
        exact fun z ↦ congr($h z) }

/-- {lean}`localizationMap M f` acts via {lean}`f` on canonical numerators
{lean}`algebraMap A (Localization (Algebra.algebraMapSubmonoid A M)) a`. -/
@[simp]
theorem localizationMap_hom_algebraMap (M : Submonoid R) {A B : CommAlgCat.{v} R}
    (f : A ⟶ B) (a : A) :
    (localizationMap M f).hom (algebraMap A (Localization (Algebra.algebraMapSubmonoid A M)) a) =
      algebraMap B (Localization (Algebra.algebraMapSubmonoid B M)) (f.hom a) :=
  IsLocalization.map_eq (algebraMapSubmonoid_le_comap M f) a

private theorem localizationMap_hom_mk' (M : Submonoid R) {A B : CommAlgCat.{v} R}
    (f : A ⟶ B) (a : A) (m : M) :
    (localizationMap M f).hom
        (IsLocalization.mk' (Localization (Algebra.algebraMapSubmonoid A M)) a
          ⟨algebraMap R A m, Algebra.mem_algebraMapSubmonoid_of_mem m⟩) =
      IsLocalization.mk' (Localization (Algebra.algebraMapSubmonoid B M)) (f.hom a)
        ⟨algebraMap R B m, Algebra.mem_algebraMapSubmonoid_of_mem m⟩ := by
  refine (IsLocalization.map_mk' (S := Localization (Algebra.algebraMapSubmonoid A M))
    (algebraMapSubmonoid_le_comap M f) a
    ⟨algebraMap R A m, Algebra.mem_algebraMapSubmonoid_of_mem m⟩).trans ?_
  congr 1
  ext
  exact f.hom.commutes m

/-- The functor {lean}`CommAlgCat R ⥤ CommAlgCat (Localization M)` sending a commutative
{lean}`R`-algebra $`A` to {name}`Localization` at {name}`Algebra.algebraMapSubmonoid` of $`A` and
$`M`. -/
noncomputable def localizationFunctor (M : Submonoid R) :
    CommAlgCat.{v} R ⥤ CommAlgCat.{v} (Localization M) where
  obj := localizationObj M
  map := localizationMap M
  map_id A := localizationObj_hom_ext fun a ↦ by
    rw [localizationMap_hom_algebraMap]
    rfl
  map_comp f g := localizationObj_hom_ext fun a ↦ by
    -- Morphism composition in `CommAlgCat` evaluates as composition of underlying `AlgHom`s.
    change (localizationMap M (f ≫ g)).hom _ =
      (localizationMap M g).hom ((localizationMap M f).hom _)
    rw [localizationMap_hom_algebraMap, localizationMap_hom_algebraMap,
      localizationMap_hom_algebraMap]
    rfl

/-- Object value of {lean}`localizationFunctor M` on {lean}`A`. -/
@[simp]
theorem localizationFunctor_obj (M : Submonoid R) (A : CommAlgCat.{v} R) :
    (localizationFunctor M).obj A = localizationObj M A :=
  (rfl)

/-- {lean}`R`-algebra structure on {lean}`(localizationFunctor M).obj A`. -/
noncomputable instance (M : Submonoid R) (A : CommAlgCat.{v} R) :
    Algebra R ((localizationFunctor M).obj A) :=
  inferInstanceAs (Algebra R (Localization (Algebra.algebraMapSubmonoid A M)))

/-- {lean}`A`-algebra structure on {lean}`(localizationFunctor M).obj A`. -/
noncomputable instance (M : Submonoid R) (A : CommAlgCat.{v} R) :
    Algebra A ((localizationFunctor M).obj A) :=
  inferInstanceAs (Algebra A (Localization (Algebra.algebraMapSubmonoid A M)))

/-- Compatibility of the {lean}`R`- and {lean}`A`-algebra structures on
{lean}`(localizationFunctor M).obj A`. -/
instance (M : Submonoid R) (A : CommAlgCat.{v} R) :
    IsScalarTower R A ((localizationFunctor M).obj A) :=
  inferInstanceAs (IsScalarTower R A (Localization (Algebra.algebraMapSubmonoid A M)))

/-- Compatibility of the {lean}`R`- and {lean}`Localization M`-algebra structures on
{lean}`(localizationFunctor M).obj A`. -/
instance (M : Submonoid R) (A : CommAlgCat.{v} R) :
    IsScalarTower R (Localization M) ((localizationFunctor M).obj A) :=
  inferInstanceAs
    (IsScalarTower R (Localization M) (Localization (Algebra.algebraMapSubmonoid A M)))

/-- {lean}`(localizationFunctor M).obj A` is a localization of {lean}`A` at
{lean}`Algebra.algebraMapSubmonoid A M`. -/
instance (M : Submonoid R) (A : CommAlgCat.{v} R) :
    IsLocalization (Algebra.algebraMapSubmonoid A M) ((localizationFunctor M).obj A) :=
  inferInstanceAs
    (IsLocalization (Algebra.algebraMapSubmonoid A M)
      (Localization (Algebra.algebraMapSubmonoid A M)))

/-- On canonical numerators {lean}`algebraMap A ((localizationFunctor M).obj A) a`,
{lean}`(localizationFunctor M).map f` acts through {lean}`f`. -/
@[simp]
theorem localizationFunctor_map_hom_algebraMap (M : Submonoid R) {A B : CommAlgCat.{v} R}
    (f : A ⟶ B) (a : A) :
    ((localizationFunctor M).map f).hom
        (algebraMap A ((localizationFunctor M).obj A) a) =
      algebraMap B ((localizationFunctor M).obj B) (f.hom a) :=
  localizationMap_hom_algebraMap M f a

/-- On fractions $`a / m`, {lean}`(localizationFunctor M).map f` applies {lean}`f` to the numerator.
-/
@[simp]
theorem localizationFunctor_map_hom_mk' (M : Submonoid R) {A B : CommAlgCat.{v} R}
    (f : A ⟶ B) (a : A) (m : M) :
    ((localizationFunctor M).map f).hom
        (IsLocalization.mk' ((localizationFunctor M).obj A) a
          ⟨algebraMap R A m, Algebra.mem_algebraMapSubmonoid_of_mem m⟩) =
      IsLocalization.mk' ((localizationFunctor M).obj B) (f.hom a)
        ⟨algebraMap R B m, Algebra.mem_algebraMapSubmonoid_of_mem m⟩ :=
  localizationMap_hom_mk' M f a m

/-- Viewed as an {lean}`R`-linear map, {lean}`(localizationFunctor M).map f` agrees with the
localized module map of {lean}`f.hom.toLinearMap` at {lean}`M`. -/
theorem localizationFunctor_map_toLinearMap (M : Submonoid R) {A B : CommAlgCat.{v} R}
    (f : A ⟶ B) :
    ((localizationFunctor M).map f).hom.toLinearMap.restrictScalars R =
      IsLocalizedModule.map M
        (IsScalarTower.toAlgHom R A ((localizationFunctor M).obj A)).toLinearMap
        (IsScalarTower.toAlgHom R B ((localizationFunctor M).obj B)).toLinearMap
        f.hom.toLinearMap := by
  refine IsLocalizedModule.ext M
    (IsScalarTower.toAlgHom R A ((localizationFunctor M).obj A)).toLinearMap
    (IsLocalizedModule.map_units
      (IsScalarTower.toAlgHom R B ((localizationFunctor M).obj B)).toLinearMap)
    ?_
  ext a
  exact (localizationFunctor_map_hom_algebraMap M f a).trans
    (IsLocalizedModule.map_apply M
      (IsScalarTower.toAlgHom R A ((localizationFunctor M).obj A)).toLinearMap
      (IsScalarTower.toAlgHom R B ((localizationFunctor M).obj B)).toLinearMap
      f.hom.toLinearMap a).symm

/-- If some $`m \in M` annihilates $`1 : A` (equivalently {lean}`A`), then
{lean}`(localizationFunctor M).obj A` is the zero algebra. -/
theorem subsingleton_localizationFunctor_obj_of_smul_one_eq_zero {M : Submonoid R}
    {A : CommAlgCat.{v} R} {m : R} (hm : m ∈ M) (h : m • (1 : A) = 0) :
    Subsingleton ((localizationFunctor M).obj A) :=
  IsLocalization.subsingleton (M := Algebra.algebraMapSubmonoid A M)
    (S := (localizationFunctor M).obj A)
    ⟨m, hm, by simpa [Algebra.smul_def] using h⟩

/-- When every element of {lean}`M` maps to a unit in {lean}`A`,
{lean}`A ≃ₐ[R] (localizationFunctor M).obj A`. -/
noncomputable def localizationFunctorObjAlgEquivOfIsUnit {M : Submonoid R} (A : CommAlgCat.{v} R)
    (hM : ∀ m ∈ M, IsUnit (algebraMap R A m)) :
    A ≃ₐ[R] (localizationFunctor M).obj A :=
  (IsLocalization.atUnits A (Algebra.algebraMapSubmonoid A M)
    (S := (localizationFunctor M).obj A)
    (by rintro _ ⟨m, hm, rfl⟩; exact hM m hm)).restrictScalars R

/-- {name}`localizationFunctorObjAlgEquivOfIsUnit` acts as
{lean}`algebraMap A ((localizationFunctor M).obj A)`. -/
@[simp]
theorem localizationFunctorObjAlgEquivOfIsUnit_apply {M : Submonoid R} (A : CommAlgCat.{v} R)
    (hM : ∀ m ∈ M, IsUnit (algebraMap R A m)) (a : A) :
    localizationFunctorObjAlgEquivOfIsUnit A hM a =
      algebraMap A ((localizationFunctor M).obj A) a :=
  (rfl)

section BaseChange

open scoped TensorProduct

universe w

/-- For a commutative {lean}`R`-algebra {lean}`A`, {lean}`(localizationFunctor M).obj A` is
canonically isomorphic as a {lean}`Localization M`-algebra to
{lean}`Localization (Algebra.algebraMapSubmonoid A M)`. -/
noncomputable def localizationFunctorEquiv (M : Submonoid R) (A : CommAlgCat.{v} R) :
    ((localizationFunctor.{u, v} M).obj A) ≃ₐ[Localization M]
      Localization (Algebra.algebraMapSubmonoid A M) :=
  let e₁ : ((localizationFunctor.{u, v} M).obj A) ≃ₐ[A]
      Localization (Algebra.algebraMapSubmonoid A M) :=
    IsLocalization.algEquiv (Algebra.algebraMapSubmonoid A M) _ _
  (e₁.restrictScalars R).extendScalarsOfIsLocalization (Localization M) M

/-- {name}`localizationFunctorEquiv` commutes with {name}`algebraMap` from {lean}`A`. -/
@[simp]
theorem localizationFunctorEquiv_algebraMap (M : Submonoid R) (A : CommAlgCat.{v} R) (a : A) :
    localizationFunctorEquiv M A (algebraMap A ((localizationFunctor M).obj A) a) =
      algebraMap A (Localization (Algebra.algebraMapSubmonoid A M)) a :=
  (IsLocalization.algEquiv (Algebra.algebraMapSubmonoid A M) _ _).commutes a

/-- The inverse of {name}`localizationFunctorEquiv` commutes with {name}`algebraMap` from {lean}`A`.
-/
@[simp]
theorem localizationFunctorEquiv_symm_algebraMap (M : Submonoid R) (A : CommAlgCat.{v} R) (a : A) :
    (localizationFunctorEquiv M A).symm
        (algebraMap A (Localization (Algebra.algebraMapSubmonoid A M)) a) =
      algebraMap A ((localizationFunctor M).obj A) a :=
  (IsLocalization.algEquiv (Algebra.algebraMapSubmonoid A M) _ _).symm.commutes a

private noncomputable def localizationFunctorAlgEquiv (M : Submonoid R)
    (A : CommAlgCat.{max u w} R) :
    ((localizationFunctor.{u, max u w} M).obj A) ≃ₐ[Localization M]
      (Localization M ⊗[R] A) :=
  (localizationFunctorEquiv M A).trans (Localization.tensorRightAlgEquiv M A).symm

private theorem localizationFunctorAlgEquiv_algebraMap (M : Submonoid R)
    (A : CommAlgCat.{max u w} R) (a : A) :
    localizationFunctorAlgEquiv M A
        (algebraMap A ((localizationFunctor.{u, max u w} M).obj A) a) =
      (1 : Localization M) ⊗ₜ[R] a := by
  dsimp [localizationFunctorAlgEquiv]
  rw [localizationFunctorEquiv_algebraMap, AlgEquiv.symm_apply_eq,
    Localization.tensorRightAlgEquiv_apply_one_tmul]

private noncomputable def localizationFunctorObjIso (M : Submonoid R)
    (A : CommAlgCat.{max u w} R) :
    (localizationFunctor.{u, max u w} M).obj A ≅
      (extendScalars.{u, u, max u w} R (Localization M)).obj A :=
  isoMk (localizationFunctorAlgEquiv M A)

private theorem localizationFunctorObjIso_hom_algebraMap (M : Submonoid R)
    (A : CommAlgCat.{max u w} R) (a : A) :
    (localizationFunctorObjIso M A).hom.hom
        (algebraMap A ((localizationFunctor.{u, max u w} M).obj A) a) =
      (1 : Localization M) ⊗ₜ[R] a :=
  localizationFunctorAlgEquiv_algebraMap M A a

/-- Algebra localization at {lean}`M` is naturally isomorphic to extension of scalars along
{lean}`R → Localization M`. -/
noncomputable def localizationFunctorIsoExtendScalars (M : Submonoid R) :
    localizationFunctor.{u, max u w} M ≅ extendScalars.{u, u, max u w} R (Localization M) :=
  NatIso.ofComponents (localizationFunctorObjIso M) fun {A B} f ↦ by
    apply hom_ext
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid A M)
    ext a
    simp only [hom_comp, AlgHom.coe_toRingHom, RingHom.coe_comp, AlgHom.coe_comp,
      Function.comp_apply, localizationFunctor_map_hom_algebraMap, hom_ofHom]
    rw [localizationFunctorObjIso_hom_algebraMap, localizationFunctorObjIso_hom_algebraMap,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

/-- The forward component of {name}`localizationFunctorIsoExtendScalars` sends
{lean}`algebraMap A ((localizationFunctor M).obj A) a` to {lean}`(1 : Localization M) ⊗ₜ[R] a`. -/
@[simp]
theorem localizationFunctorIsoExtendScalars_hom_app_algebraMap (M : Submonoid R)
    (A : CommAlgCat.{max u w} R) (a : A) :
    (localizationFunctorIsoExtendScalars M).hom.app A
        (algebraMap A ((localizationFunctor M).obj A) a) =
      (1 : Localization M) ⊗ₜ[R] a :=
  localizationFunctorAlgEquiv_algebraMap M A a

/-- The inverse component of {name}`localizationFunctorIsoExtendScalars` sends
{lean}`(1 : Localization M) ⊗ₜ[R] a` to
{lean}`algebraMap A ((localizationFunctor M).obj A) a`. -/
@[simp]
theorem localizationFunctorIsoExtendScalars_inv_app_one_tmul (M : Submonoid R)
    (A : CommAlgCat.{max u w} R) (a : A) :
    (localizationFunctorIsoExtendScalars M).inv.app A ((1 : Localization M) ⊗ₜ[R] a) =
      algebraMap A ((localizationFunctor M).obj A) a :=
  (congrArg ((localizationFunctorIsoExtendScalars M).inv.app A)
    (localizationFunctorIsoExtendScalars_hom_app_algebraMap M A a).symm).trans
    (ConcreteCategory.congr_hom ((localizationFunctorIsoExtendScalars M).hom_inv_id_app A) _)

end BaseChange

end CommAlgCat
