/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Topology.LocallyConstant.Algebra
public import TauCeti.Algebra.Category.CommAlgCat.FilteredColimits
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.Algebra.Category.Ring.LocallyConstant
public import TauCeti.Algebra.Category.Ring.TestRing

import Mathlib.Algebra.Category.CommAlgCat.Monoidal
import scripts.DocRoles

set_option doc.verso true

/-!
# The category of test algebras over a commutative ring

For a commutative ring $`A`, {forward}`TauCeti.TestRingOver` of $`A` is the full subcategory of
$`\operatorname{CommAlgCat}(A)` whose objects are test rings ({name}`TauCeti.IsTestRing`), defined
as the inverse image of {name}`CommRingCat.isTestRing` along the forgetful functor
{name}`CategoryTheory.forget₂` from $`\operatorname{CommAlgCat}(A)` to {name}`CommRingCat`. Since
{name}`CategoryTheory.forget₂` preserves filtered colimits and {name}`CommRingCat.isTestRing` is
closed under isomorphisms and filtered colimits,
{forward (full := TauCeti.TestRingOver)}`TestRingOver` of $`A` inherits closure under isomorphisms
and filtered colimits and has filtered colimits computed in $`\operatorname{CommAlgCat}(A)`.

## Main definitions and results

* {forward}`CommAlgCat.isTestRing` of $`A`, {forward}`CommAlgCat.isTestRing_iff`, and
  {forward}`TauCeti.TestRingOver` of $`A`: the object property and category of test $`A`-algebras,
  with {name}`CategoryTheory.Limits.HasFilteredColimits` and
  {forward (full := TauCeti.TestRingOver.toTestRingCat)}`TestRingOver.toTestRingCat`
  ({forward (full := TauCeti.TestRingOver.toTestRingCat_obj_obj)}`toTestRingCat_obj_obj`,
  {forward (full := TauCeti.TestRingOver.toTestRingCat_comp_ι)}`toTestRingCat_comp_ι`).
* {forward}`TauCeti.TestRingOver.restrictScalars`: restriction of scalars a functor from
  $`\operatorname{TestRingOver}(B)` to $`\operatorname{TestRingOver}(A)` along a ring homomorphism
  $`f` from $`A` to $`B`
  ({forward (full := TauCeti.TestRingOver.restrictScalars_obj_obj)}`restrictScalars_obj_obj`,
  {forward (full := TauCeti.TestRingOver.restrictScalars_map_hom)}`restrictScalars_map_hom`,
  {forward (full := TauCeti.TestRingOver.restrictScalars_comp_ι)}`restrictScalars_comp_ι`).
* {forward}`TauCeti.TestRingOver.ofAlg` and {forward}`TauCeti.TestRingOver.isInitialOfSelf`: a test
  ring $`A` is initial in {forward (full := TauCeti.TestRingOver)}`TestRingOver` of $`A`.
* {forward}`TauCeti.TestRingOver.structureHom`, {forward}`TauCeti.TestRingOver.structureHom_comp`,
  {forward}`TauCeti.TestRingOver.ofHom`, {forward}`TauCeti.TestRingOver.algebraMap_ofHom`,
  {forward}`TauCeti.TestRingOver.isoRestrictScalars`,
  {forward}`TauCeti.TestRingOver.hom_comp_isoRestrictScalars_hom`,
  {forward}`TauCeti.TestRingOver.liftRestrictScalars`,
  {forward}`TauCeti.TestRingOver.isoRestrictScalars_hom_comp_map_liftRestrictScalars`,
  {forward}`TauCeti.TestRingOver.liftRestrictScalars_unique`, and
  {forward}`TauCeti.TestRingOver.existsUnique_factor_restrictScalars`: the canonical $`B`-algebra
  structure and universal factorization property for restriction of scalars along {name}`algebraMap`
  from $`A` to $`B`.
* {forward}`TauCeti.TestRingOver.residueField`, {forward}`TauCeti.TestRingOver.toResidueField`: the
  residue field $`\kappa(P)` at a prime $`P`, as a test $`A`-algebra, and the map
  $`c \longrightarrow \kappa(P)`.
* {forward}`TauCeti.TestRingOver.locallyConstant`: the functor
  $`c \mapsto \operatorname{LocallyConstant}(\operatorname{Spec}(c), \Lambda)`, that is
  {name}`CommRingCat.locallyConstantSpec` at $`\Lambda` on the underlying test rings, with
  {forward (full := TauCeti.TestRingOver.locallyConstant_map_apply)}`locallyConstant_map_apply` and
  {forward (full := TauCeti.TestRingOver.locallyConstant_map_toResidueField)}`locallyConstant_map_toResidueField`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC), the file src/Lib/Cohomology/ProjectiveLine/ConstantLineFormula.lean (the source's restriction
of scalars for test objects, the source's structure point, the source's lemma that the structure
point has universal points, the source's test object of a ring over itself, the source's lemma that
the point map of that object is bijective).
-/

public section

open CategoryTheory Limits

universe v u w

namespace CommAlgCat

variable (A : Type u) [CommRing A]

/-- The property of a commutative {lean}`A`-algebra of being a test ring. -/
abbrev isTestRing : ObjectProperty (CommAlgCat.{v} A) :=
  CommRingCat.isTestRing.{v}.inverseImage (forget₂ (CommAlgCat.{v} A) CommRingCat.{v})

/-- A commutative {lean}`A`-algebra satisfies {lean}`CommAlgCat.isTestRing A` iff it is a test ring.
-/
theorem isTestRing_iff (B : CommAlgCat.{v} A) : isTestRing.{v} A B ↔ TauCeti.IsTestRing B :=
  CommRingCat.isTestRing_iff _

end CommAlgCat

namespace TauCeti

/-- The category of test {lean}`A`-algebras: the full subcategory of {lean}`CommAlgCat A` on test
rings. -/
abbrev TestRingOver (A : Type u) [CommRing A] : Type (max u (v + 1)) :=
  (CommAlgCat.isTestRing.{v} A).FullSubcategory

namespace TestRingOver
variable {A : Type u} [CommRing A]

/-- The underlying ring of an object of {lean}`TestRingOver A` is a test ring. -/
instance (B : TestRingOver.{v} A) : IsTestRing B.obj :=
  (CommAlgCat.isTestRing_iff A B.obj).mp B.property

/-- The category {lean}`TestRingOver A` has filtered colimits, computed in {lean}`CommAlgCat A`. -/
noncomputable instance : HasFilteredColimits (TestRingOver.{v} A) where
  HasColimitsOfShape _ _ _ := inferInstance

/-- The forgetful functor {lean}`TestRingOver A ⥤ TestRingCat`, forgetting the {lean}`A`-algebra
structure. -/
def toTestRingCat (A : Type u) [CommRing A] : TestRingOver.{v} A ⥤ TestRingCat.{v} :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ forget₂ (CommAlgCat.{v} A) CommRingCat.{v})
    fun B ↦ (CommRingCat.isTestRing_iff _).mpr ((CommAlgCat.isTestRing_iff A B.obj).mp B.property)

/-- The underlying commutative ring of {lean}`(toTestRingCat A).obj B` is {lean}`B.obj` with its
{lean}`A`-algebra structure forgotten. -/
@[simp]
theorem toTestRingCat_obj_obj (B : TestRingOver.{v} A) :
    ((toTestRingCat A).obj B).obj = (forget₂ (CommAlgCat.{v} A) CommRingCat.{v}).obj B.obj := by
  rfl

/-- Composing {lean}`toTestRingCat A` with the inclusion {lean}`TestRingCat ⥤ CommRingCat` agrees
with forgetting the {lean}`A`-algebra structure along {name}`forget₂`. -/
@[simp]
theorem toTestRingCat_comp_ι :
    toTestRingCat.{v} A ⋙ ObjectProperty.ι _ =
      ObjectProperty.ι _ ⋙ forget₂ (CommAlgCat.{v} A) CommRingCat.{v} := by
  rfl

/-- Restriction of scalars {lean}`TestRingOver B ⥤ TestRingOver A` along {lean}`f : A →+* B`. -/
-- Exposed so that `((restrictScalars f).obj C).obj` is definitionally
-- `CommAlgCat.restrictScalarsObj f C.obj` in public theorem statements (`restrictScalars_map_hom`,
-- `structureHom_hom_hom_apply`, `isoRestrictScalars_hom_hom_apply`,
-- `liftRestrictScalars_hom_hom_apply`).
@[expose] noncomputable def restrictScalars {B : Type w} [CommRing B] (f : A →+* B) :
    TestRingOver.{v} B ⥤ TestRingOver.{v} A :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ CommAlgCat.restrictScalars.{v} f)
    fun C ↦ (CommAlgCat.isTestRing_iff A _).mpr ((CommAlgCat.isTestRing_iff B C.obj).mp C.property)

/-- The underlying {lean}`A`-algebra of {lean}`(restrictScalars f).obj C` is
{lean}`CommAlgCat.restrictScalarsObj f C.obj`. -/
@[simp]
theorem restrictScalars_obj_obj {B : Type w} [CommRing B] (f : A →+* B) (C : TestRingOver.{v} B) :
    ((restrictScalars f).obj C).obj = CommAlgCat.restrictScalarsObj f C.obj :=
  (rfl)

/-- The underlying {lean}`A`-algebra morphism of {lean}`(restrictScalars f).map g` is
{lean}`CommAlgCat.restrictScalarsMap f g.hom`. -/
@[simp]
theorem restrictScalars_map_hom {B : Type w} [CommRing B] (f : A →+* B)
    {C D : TestRingOver.{v} B} (g : C ⟶ D) :
    ((restrictScalars f).map g).hom = CommAlgCat.restrictScalarsMap f g.hom :=
  (rfl)

/-- Composing {lean}`restrictScalars f` with the inclusion {lean}`TestRingOver A ⥤ CommAlgCat A`
agrees with {lean}`CommAlgCat.restrictScalars f`. -/
@[simp]
theorem restrictScalars_comp_ι {B : Type w} [CommRing B] (f : A →+* B) :
    restrictScalars.{v} f ⋙ ObjectProperty.ι _ =
      ObjectProperty.ι _ ⋙ CommAlgCat.restrictScalars.{v} f :=
  (rfl)

/-- A test {lean}`A`-algebra {lean}`B` viewed as an object of {lean}`TestRingOver A`. -/
abbrev ofAlg (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] [IsTestRing B] :
    TestRingOver.{v} A :=
  ⟨CommAlgCat.of A B, (CommAlgCat.isTestRing_iff A _).mpr inferInstance⟩

/-- A test ring {lean}`A` is initial in {lean}`TestRingOver A`: every test {lean}`A`-algebra admits
a unique morphism from {lean}`ofAlg A A`, given by its structure map. -/
noncomputable def isInitialOfSelf (A : Type u) [CommRing A] [IsTestRing A] :
    IsInitial (ofAlg A A) :=
  IsInitial.isInitialOfObj (ObjectProperty.ι _) _ (CommAlgCat.isInitialSelf (R := A))

/-- For a test {lean}`A`-algebra {lean}`B` and a test {lean}`B`-algebra {lean}`D`, the canonical
morphism {lean}`ofAlg A B ⟶ (restrictScalars (algebraMap A B)).obj D` given by
{lean}`algebraMap B D.obj`. -/
noncomputable def structureHom (A : Type u) (B : Type v) [CommRing A] [CommRing B]
    [Algebra A B] [IsTestRing B] (D : TestRingOver.{v} B) :
    ofAlg A B ⟶ (restrictScalars (algebraMap A B)).obj D :=
  ObjectProperty.homMk <| CommAlgCat.ofHom
    (X := CommAlgCat.of A B) (Y := CommAlgCat.restrictScalarsObj (algebraMap A B) D.obj)
    { toRingHom := algebraMap B D.obj
      commutes' := fun r ↦
        (CommAlgCat.algebraMap_restrictScalarsObj (algebraMap A B) D.obj r).symm }

/-- Applying {lean}`structureHom A B D` to $`b : B` yields {lean}`algebraMap B D.obj b`. -/
@[simp]
theorem structureHom_hom_hom_apply {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    (D : TestRingOver.{v} B) (b : B) :
    (structureHom A B D).hom.hom b = algebraMap B D.obj b :=
  (rfl)

/-- {name}`structureHom` is natural in {lean}`D : TestRingOver B`. -/
@[reassoc (attr := simp)]
theorem structureHom_comp {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    {D D' : TestRingOver.{v} B} (g : D ⟶ D') :
    structureHom A B D ≫ (restrictScalars (algebraMap A B)).map g = structureHom A B D' := by
  ext x
  simp only [ObjectProperty.FullSubcategory.comp_hom, CommAlgCat.hom_comp, AlgHom.comp_apply]
  exact g.hom.hom.commutes x

/-- Given a morphism {lean}`y : ofAlg A B ⟶ C` in {lean}`TestRingOver A`, equip {lean}`C` with the
{lean}`B`-algebra structure induced by {lean}`y` to obtain an object of {lean}`TestRingOver B`. -/
@[expose] noncomputable def ofHom {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    (C : TestRingOver.{v} A) (y : ofAlg A B ⟶ C) : TestRingOver.{v} B :=
  let _ : Algebra B C.obj := y.hom.hom.toRingHom.toAlgebra
  ⟨CommAlgCat.of B C.obj,
    (CommAlgCat.isTestRing_iff B _).mpr ((CommAlgCat.isTestRing_iff A C.obj).mp C.property)⟩

/-- The {lean}`B`-algebra structure map of {lean}`ofHom C y` is {lean}`y.hom.hom`. -/
@[simp]
theorem algebraMap_ofHom {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    (C : TestRingOver.{v} A) (y : ofAlg A B ⟶ C) (b : B) :
    algebraMap B (ofHom C y).obj b = y.hom.hom b :=
  rfl

/-- The canonical isomorphism {lean}`C ≅ (restrictScalars (algebraMap A B)).obj (ofHom C y)` in
{lean}`TestRingOver A` whose underlying map is the identity on {lean}`C`. -/
noncomputable def isoRestrictScalars {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    (C : TestRingOver.{v} A) (y : ofAlg A B ⟶ C) :
    C ≅ (restrictScalars (algebraMap A B)).obj (ofHom C y) :=
  ObjectProperty.isoMk _ <|
    CommAlgCat.isoRestrictScalarsObjOfHom (algebraMap A B) C.obj y.hom.hom.toRingHom
      (RingHom.ext fun r ↦ y.hom.hom.commutes r)

@[simp]
theorem isoRestrictScalars_hom_hom_apply {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    (C : TestRingOver.{v} A) (y : ofAlg A B ⟶ C) (c : C.obj) :
    (isoRestrictScalars C y).hom.hom.hom c = c :=
  CommAlgCat.isoRestrictScalarsObjOfHom_hom_hom_apply (algebraMap A B) C.obj
    y.hom.hom.toRingHom (RingHom.ext fun r ↦ y.hom.hom.commutes r) c

@[simp]
theorem isoRestrictScalars_inv_hom_apply {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    (C : TestRingOver.{v} A) (y : ofAlg A B ⟶ C) (c : C.obj) :
    (isoRestrictScalars C y).inv.hom.hom c = c :=
  CommAlgCat.isoRestrictScalarsObjOfHom_inv_hom_apply (algebraMap A B) C.obj
    y.hom.hom.toRingHom (RingHom.ext fun r ↦ y.hom.hom.commutes r) c

/-- Under {lean}`isoRestrictScalars C y`, the morphism {lean}`y : ofAlg A B ⟶ C` corresponds to
{lean}`structureHom A B (ofHom C y)`. -/
@[reassoc (attr := simp)]
theorem hom_comp_isoRestrictScalars_hom {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    (C : TestRingOver.{v} A) (y : ofAlg A B ⟶ C) :
    y ≫ (isoRestrictScalars C y).hom = structureHom A B (ofHom C y) := by
  ext b
  simp only [ObjectProperty.FullSubcategory.comp_hom, CommAlgCat.hom_comp, AlgHom.comp_apply,
    isoRestrictScalars_hom_hom_apply]
  rw [structureHom_hom_hom_apply]
  exact (RingHom.congr_fun (RingHom.algebraMap_toAlgebra y.hom.hom.toRingHom) b).symm

/-- The canonical factoring morphism {lean}`ofHom C y ⟶ D` induced by a morphism
{lean}`g : C ⟶ (restrictScalars (algebraMap A B)).obj D` with {lean}`y ≫ g = structureHom A B D`. -/
noncomputable def liftRestrictScalars {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    (C : TestRingOver.{v} A) (y : ofAlg A B ⟶ C) (D : TestRingOver.{v} B)
    (g : C ⟶ (restrictScalars (algebraMap A B)).obj D) (hg : y ≫ g = structureHom A B D) :
    ofHom C y ⟶ D :=
  let _ : Algebra B C.obj := y.hom.hom.toRingHom.toAlgebra
  ObjectProperty.homMk <| CommAlgCat.ofHom
    { toRingHom := g.hom.hom.toRingHom
      commutes' := fun b ↦ by
        have hb := congrArg (fun φ ↦ φ.hom.hom b) hg
        rw [ObjectProperty.FullSubcategory.comp_hom, CommAlgCat.hom_comp, AlgHom.comp_apply,
          structureHom_hom_hom_apply] at hb
        rw [RingHom.algebraMap_toAlgebra]
        exact hb }

/-- Evaluating {name}`liftRestrictScalars` on an element {lean}`x` agrees with {lean}`g`. -/
@[simp]
theorem liftRestrictScalars_hom_hom_apply {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    (C : TestRingOver.{v} A) (y : ofAlg A B ⟶ C) (D : TestRingOver.{v} B)
    (g : C ⟶ (restrictScalars (algebraMap A B)).obj D) (hg : y ≫ g = structureHom A B D)
    (x : C.obj) :
    (liftRestrictScalars C y D g hg).hom.hom x = g.hom.hom x :=
  (rfl)

/-- {name}`liftRestrictScalars` factors {lean}`g` through {lean}`(isoRestrictScalars C y).hom`. -/
@[reassoc (attr := simp)]
theorem isoRestrictScalars_hom_comp_map_liftRestrictScalars
    {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    (C : TestRingOver.{v} A) (y : ofAlg A B ⟶ C) (D : TestRingOver.{v} B)
    (g : C ⟶ (restrictScalars (algebraMap A B)).obj D) (hg : y ≫ g = structureHom A B D) :
    (isoRestrictScalars C y).hom ≫
        (restrictScalars (algebraMap A B)).map (liftRestrictScalars C y D g hg) = g := by
  ext x
  rw [ObjectProperty.FullSubcategory.comp_hom, CommAlgCat.hom_comp, AlgHom.comp_apply,
    isoRestrictScalars_hom_hom_apply]
  exact CommAlgCat.restrictScalarsMap_hom_apply (algebraMap A B)
    (liftRestrictScalars C y D g hg).hom x

/-- Uniqueness of the factoring morphism through {lean}`(isoRestrictScalars C y).hom`. -/
theorem liftRestrictScalars_unique {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    (C : TestRingOver.{v} A) (y : ofAlg A B ⟶ C) (D : TestRingOver.{v} B)
    (g : C ⟶ (restrictScalars (algebraMap A B)).obj D) (hg : y ≫ g = structureHom A B D)
    (g' : ofHom C y ⟶ D)
    (hg' : (isoRestrictScalars C y).hom ≫ (restrictScalars (algebraMap A B)).map g' = g) :
    g' = liftRestrictScalars C y D g hg := by
  ext x
  let x' : C.obj := x
  have hx := congrArg (fun φ ↦ φ.hom.hom x') hg'
  rw [ObjectProperty.FullSubcategory.comp_hom, CommAlgCat.hom_comp, AlgHom.comp_apply,
    isoRestrictScalars_hom_hom_apply] at hx
  exact (CommAlgCat.restrictScalarsMap_hom_apply (algebraMap A B) g'.hom x).symm.trans hx

/-- Universal property of restriction of scalars at {lean}`y : ofAlg A B ⟶ C` in
{lean}`TestRingOver A`: any morphism {lean}`g : C ⟶ (restrictScalars (algebraMap A B)).obj D` with
{lean}`y ≫ g = structureHom A B D` factors uniquely through {lean}`(isoRestrictScalars C y).hom` via
a morphism {lean}`ofHom C y ⟶ D`. -/
theorem existsUnique_factor_restrictScalars {B : Type v} [CommRing B] [Algebra A B] [IsTestRing B]
    (C : TestRingOver.{v} A) (y : ofAlg A B ⟶ C) (D : TestRingOver.{v} B)
    (g : C ⟶ (restrictScalars (algebraMap A B)).obj D) (hg : y ≫ g = structureHom A B D) :
    ∃! g' : ofHom C y ⟶ D,
      (isoRestrictScalars C y).hom ≫ (restrictScalars (algebraMap A B)).map g' = g :=
  ⟨liftRestrictScalars C y D g hg, isoRestrictScalars_hom_comp_map_liftRestrictScalars C y D g hg,
    fun g' hg' ↦ liftRestrictScalars_unique C y D g hg g' hg'⟩

/-- The residue field $`\kappa(P)` of a prime {lean}`P` of a test {lean}`A`-algebra {lean}`c`, as a
test {lean}`A`-algebra: it is algebraically closed. -/
noncomputable abbrev residueField (c : TestRingOver.{v} A) (P : PrimeSpectrum c.obj) :
    TestRingOver.{v} A :=
  ofAlg A P.asIdeal.ResidueField

/-- The map $`c \longrightarrow \kappa(P)` from a test {lean}`A`-algebra to the residue field at a
prime {lean}`P`. -/
noncomputable def toResidueField (c : TestRingOver.{v} A) (P : PrimeSpectrum c.obj) :
    c ⟶ residueField c P :=
  ObjectProperty.homMk (CommAlgCat.ofHom (IsScalarTower.toAlgHom A c.obj P.asIdeal.ResidueField))

/-- The underlying ring map of {lean}`toResidueField c P` is
$`\operatorname{algebraMap}(c, \kappa(P))`. -/
theorem toResidueField_hom_toRingHom (c : TestRingOver.{v} A) (P : PrimeSpectrum c.obj) :
    (toResidueField c P).hom.hom.toRingHom = algebraMap c.obj P.asIdeal.ResidueField :=
  (rfl)

/-- The functor $`c \mapsto \operatorname{LocallyConstant}(\operatorname{Spec}(c), \Lambda)` on test
{lean}`A`-algebras, acting on maps by pull-back along the induced map of prime spectra:
{lean}`CommRingCat.locallyConstantSpec Λ` on the underlying test rings. -/
-- Reducible so that its values are seen as `LocallyConstant (PrimeSpectrum c.obj) Λ`.
abbrev locallyConstant (Λ : Type v) [AddCommGroup Λ] : TestRingOver.{v} A ⥤ AddCommGrpCat.{v} :=
  ObjectProperty.ι _ ⋙ forget₂ (CommAlgCat.{v} A) CommRingCat.{v} ⋙
    CommRingCat.locallyConstantSpec Λ

/-- The value of {lean}`(locallyConstant Λ).map f s` at a prime {lean}`P` is the value of {lean}`s`
at the pull-back of {lean}`P`. -/
theorem locallyConstant_map_apply (Λ : Type v) [AddCommGroup Λ] {c d : TestRingOver.{v} A}
    (f : c ⟶ d) (s : LocallyConstant (PrimeSpectrum c.obj) Λ) (P : PrimeSpectrum d.obj) :
    DFunLike.coe (F := LocallyConstant (PrimeSpectrum d.obj) Λ) ((locallyConstant Λ).map f s) P =
      s (PrimeSpectrum.comap f.hom.hom.toRingHom P) :=
  rfl

/-- Restricting a locally constant function on $`\operatorname{Spec} c` to $`\kappa(P)` gives the
constant function with its value at {lean}`P`. -/
theorem locallyConstant_map_toResidueField (Λ : Type v) [AddCommGroup Λ]
    (c : TestRingOver.{v} A) (P : PrimeSpectrum c.obj)
    (s : LocallyConstant (PrimeSpectrum c.obj) Λ) :
    ((locallyConstant Λ).map (toResidueField c P) s :
      LocallyConstant (PrimeSpectrum P.asIdeal.ResidueField) Λ) =
        LocallyConstant.const _ (s P) := by
  refine LocallyConstant.ext fun Q ↦ ?_
  rw [locallyConstant_map_apply, toResidueField_hom_toRingHom, LocallyConstant.coe_const]
  exact congrArg s ((PrimeSpectrum.residueField_comap P).subset ⟨Q, rfl⟩)

end TestRingOver

end TauCeti
