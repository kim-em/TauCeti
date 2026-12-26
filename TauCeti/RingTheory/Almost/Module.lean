/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Images
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Localization.Linear
public import TauCeti.RingTheory.Almost.Firm
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Almost modules over a basic setup

Let $`S = (V, m)` be a basic setup. The category {forward}`TauCeti.Almost.Module` $`S` of almost
$`V`-modules is the Serre quotient of {name}`ModuleCat` $`V` by the almost zero modules, that is,
its localization at the almost isomorphisms {name}`CategoryTheory.ObjectProperty.isoModSerre` of
{name}`TauCeti.Almost.BasicSetup.almostZero` $`S`, the morphisms with almost zero kernel and
cokernel. It is realised as the localized category
{name (full := CategoryTheory.MorphismProperty.Localization')}`MorphismProperty.Localization'` fixed
by the instance {name}`TauCeti.Almost.BasicSetup.hasLocalization`, so its Hom-types live in the
universe of the $`V`-modules. The localization functor $`M \mapsto M^a` is
{forward}`TauCeti.Almost.Module.toAlmost` $`S`.

The general theory of Serre quotients then applies: the category of almost modules is abelian, the
functor {forward (full := TauCeti.Almost.Module.toAlmost)}`toAlmost` $`S` is exact and essentially
surjective, it sends $`M` to a zero object exactly when $`M` is almost zero, and it sends $`f` to an
isomorphism exactly when $`f` is an almost isomorphism. An exact functor out of {name}`ModuleCat`
$`V` that kills almost zero modules factors, uniquely up to isomorphism, through an exact functor
out of {forward_lean}`Module S` ({forward}`TauCeti.Almost.Module.lift`). A functor $`G` out of
{forward_lean}`Module S` is exact iff the composite of
{forward (full := TauCeti.Almost.Module.toAlmost)}`toAlmost` $`S` with $`G` is
({name}`CategoryTheory.ObjectProperty.SerreClassLocalization.exactFunctor_comp_iff`). For the
classical setup $`(V, V)` nothing is inverted beyond the isomorphisms, and
{forward (full := TauCeti.Almost.Module.toAlmost)}`toAlmost` is an equivalence
({forward}`TauCeti.Almost.Module.classicalEquiv`).

All almost vanishing statements about almost modules, such as the almost acyclicity of
$`O^+` on perfectoid spaces, are statements in this category.

## Main definitions

* {forward}`TauCeti.Almost.Module`: the category of almost $`V`-modules for a basic setup $`S`.
* {forward}`TauCeti.Almost.Module.toAlmost`: the localization functor $`M \mapsto M^a`.
* {forward}`TauCeti.Almost.Module.lift`: the factorisation through
  {forward (full := TauCeti.Almost.Module.toAlmost)}`toAlmost` $`S` of an exact functor killing
  almost zero modules.
* {forward}`TauCeti.Almost.Module.classicalEquiv`: for the classical setup, an equivalence of
  categories between {name}`ModuleCat` $`V` and {forward}`TauCeti.Almost.Module` $`S`.
* {forward}`TauCeti.Almost.Module.toAlmostBaseChangeEquiv`: when $`mW = W` (in particular after
  inverting an element $`\varpi \in m`), almostification identifies $`W`-modules with almost
  $`W`-modules.
* {forward}`TauCeti.Almost.Module.firmEquiv`: the equivalence {forward}`TauCeti.Almost.Module` $`S`
  equivalent to {name}`TauCeti.Almost.BasicSetup.Firm` $`S`, with comparison
  {forward}`TauCeti.Almost.Module.toAlmostCompFirmIso` on almostifications.

## Main results

* {forward}`TauCeti.Almost.Module.isLocalization_toAlmost`:
  {forward (full := TauCeti.Almost.Module.toAlmost)}`toAlmost` $`S` is a localization functor for
  the almost isomorphisms.
* {forward}`TauCeti.Almost.Module.instAbelian`: the category of almost modules is abelian.
* {forward}`TauCeti.Almost.Module.isZero_toAlmost_obj_iff`: $`M^a` is zero iff $`M` is almost zero.
* {forward}`TauCeti.Almost.Module.isIso_toAlmost_map_iff`: $`f^a` is an isomorphism iff $`f` is an
  almost isomorphism;
  {forward (full := TauCeti.Almost.Module.mono_toAlmost_map_iff)}`mono_toAlmost_map_iff` and
  {forward (full := TauCeti.Almost.Module.epi_toAlmost_map_iff)}`epi_toAlmost_map_iff` treat
  monomorphisms and epimorphisms, and
  {forward (full := TauCeti.Almost.Module.toAlmost_map_eq_zero_iff)}`toAlmost_map_eq_zero_iff` zero
  morphisms.
* {forward}`TauCeti.Almost.Module.exact_map_toAlmost_iff`,
  {forward}`TauCeti.Almost.Module.exactAt_mapHomologicalComplex_toAlmost_iff`, and
  {forward}`TauCeti.Almost.Module.acyclic_mapHomologicalComplex_toAlmost_iff`: a short complex or
  homological complex of $`V`-modules becomes exact (or acyclic) in {forward}`TauCeti.Almost.Module`
  $`S` iff its homology is almost zero.
* {forward}`TauCeti.Almost.Module.isZero_of_ideal_eq_bot`: for the zero setup $`(V, 0)` every almost
  module is zero.

## References

* O. Gabber, L. Ramero, _Almost ring theory_, Lecture Notes in Mathematics 1800, §2.2, (2.2.2).
* P. Scholze, _Perfectoid spaces_, Publ. Math. IHÉS 116 (2012), §4, Definition 4.3.
* B. Bhatt, _Lecture notes for a class on perfectoid spaces_, §4.1, Construction 4.1.5 and
  Proposition 4.1.7.
-/

public section

universe u

open CategoryTheory Limits TensorProduct

namespace TauCeti.Almost

variable {V : Type u} [CommRing V] (S : BasicSetup V)

/-- The category of *almost {lean}`V`-modules* for a basic setup $`S = (V, m)` (Gabber–Ramero
(2.2.2), Scholze, _Perfectoid spaces_, Definition 4.3): the Serre quotient of {lean}`ModuleCat V` by
the almost zero modules, i.e. the localization of {lean}`ModuleCat V` at the almost isomorphisms.
Its Hom-types live in the universe of the {lean}`V`-modules. -/
def Module : Type (u + 1) :=
  (S.almostZero : ObjectProperty (ModuleCat.{u} V)).isoModSerre.Localization'

namespace Module

noncomputable instance : Category.{u} (Module S) :=
  inferInstanceAs
    (Category (S.almostZero : ObjectProperty (ModuleCat.{u} V)).isoModSerre.Localization')

/-- The *almostification* functor $`M \mapsto M^a`, the localization functor from {lean}`V`-modules
to almost {lean}`V`-modules. -/
noncomputable def toAlmost : ModuleCat.{u} V ⥤ Module S :=
  (S.almostZero : ObjectProperty (ModuleCat.{u} V)).isoModSerre.Q'

instance isLocalization_toAlmost : (toAlmost S).IsLocalization S.almostZero.isoModSerre :=
  inferInstanceAs
    ((S.almostZero : ObjectProperty (ModuleCat.{u} V)).isoModSerre.Q'.IsLocalization _)

/-- The preadditive structure on almost modules, for which {name}`toAlmost` is additive. -/
noncomputable instance : Preadditive (Module S) :=
  Localization.preadditive (toAlmost S) S.almostZero.isoModSerre

instance : (toAlmost S).Additive :=
  Localization.functor_additive (toAlmost S) S.almostZero.isoModSerre

/-- *Almost modules form an abelian category.* -/
noncomputable instance instAbelian : Abelian (Module S) :=
  ObjectProperty.SerreClassLocalization.abelian (toAlmost S) S.almostZero

/-- The {lean}`V`-linear structure on almost modules, for which {name}`toAlmost` is
{lean}`V`-linear. In particular the Hom-types of {lean}`Module S` are {lean}`V`-modules. -/
noncomputable instance : Linear V (Module S) :=
  Localization.linear V (toAlmost S) S.almostZero.isoModSerre

instance : (toAlmost S).Linear V :=
  Localization.functor_linear V (toAlmost S) S.almostZero.isoModSerre

instance : PreservesFiniteLimits (toAlmost S) :=
  ObjectProperty.SerreClassLocalization.preservesFiniteLimits (toAlmost S) S.almostZero

instance : PreservesFiniteColimits (toAlmost S) :=
  ObjectProperty.SerreClassLocalization.preservesFiniteColimits (toAlmost S) S.almostZero

instance : (toAlmost S).EssSurj :=
  Localization.essSurj (toAlmost S) S.almostZero.isoModSerre

/-- *$`M^a` is zero iff {lean}`M` is almost zero.* -/
@[simp]
theorem isZero_toAlmost_obj_iff (M : ModuleCat.{u} V) :
    IsZero ((toAlmost S).obj M) ↔ S.IsAlmostZero M :=
  (ObjectProperty.SerreClassLocalization.isZero_obj_iff (toAlmost S) S.almostZero M).trans
    (S.almostZero_iff M)

/-- *$`f^a` is an isomorphism iff {lean}`f` is an almost isomorphism.* -/
@[simp]
theorem isIso_toAlmost_map_iff {M N : ModuleCat.{u} V} (f : M ⟶ N) :
    IsIso ((toAlmost S).map f) ↔ S.IsAlmostIso f.hom := by
  rw [ObjectProperty.SerreClassLocalization.isIso_map_iff (toAlmost S) S.almostZero,
    S.isAlmostIso_iff_isoModSerre]

/-- $`f^a` is a monomorphism iff the kernel of {lean}`f` is almost zero. -/
@[simp]
theorem mono_toAlmost_map_iff {M N : ModuleCat.{u} V} (f : M ⟶ N) :
    Mono ((toAlmost S).map f) ↔ S.IsAlmostZero (LinearMap.ker f.hom) := by
  rw [ObjectProperty.SerreClassLocalization.mono_map_iff (toAlmost S) S.almostZero,
    ObjectProperty.monoModSerre_iff, S.almostZero.prop_iff_of_iso (ModuleCat.kernelIsoKer f),
    S.almostZero_iff]

/-- $`f^a` is an epimorphism iff the cokernel of {lean}`f` is almost zero. -/
@[simp]
theorem epi_toAlmost_map_iff {M N : ModuleCat.{u} V} (f : M ⟶ N) :
    Epi ((toAlmost S).map f) ↔ S.IsAlmostZero (N ⧸ LinearMap.range f.hom) := by
  rw [ObjectProperty.SerreClassLocalization.epi_map_iff (toAlmost S) S.almostZero,
    ObjectProperty.epiModSerre_iff,
    S.almostZero.prop_iff_of_iso (ModuleCat.cokernelIsoRangeQuotient f), S.almostZero_iff]

/-- $`f^a` is zero iff the range of {lean}`f` is almost zero. -/
@[simp]
theorem toAlmost_map_eq_zero_iff {M N : ModuleCat.{u} V} (f : M ⟶ N) :
    (toAlmost S).map f = 0 ↔ S.IsAlmostZero (LinearMap.range f.hom) := by
  rw [ObjectProperty.SerreClassLocalization.map_eq_zero_iff (toAlmost S) S.almostZero,
    S.almostZero.prop_iff_of_iso (Abelian.imageIsoImage f ≪≫ ModuleCat.imageIsoRange f),
    S.almostZero_iff]

/-- A short complex of {lean}`V`-modules becomes exact in {lean}`Almost.Module S` if and only if its
homology is almost zero. -/
@[simp]
theorem exact_map_toAlmost_iff (C : ShortComplex (ModuleCat.{u} V)) :
    (C.map (toAlmost S)).Exact ↔ S.IsAlmostZero C.homology := by
  rw [ShortComplex.exact_iff_isZero_homology,
    (C.mapHomologyIso (toAlmost S)).isZero_iff, isZero_toAlmost_obj_iff]

/-- A homological complex {lean}`K` of {lean}`V`-modules becomes exact at {lean}`i` in
{lean}`Almost.Module S` if and only if {lean}`K.homology i` is almost zero. -/
@[simp]
theorem exactAt_mapHomologicalComplex_toAlmost_iff {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{u} V) c) (i : ι) :
    (((toAlmost S).mapHomologicalComplex c).obj K).ExactAt i ↔
      S.IsAlmostZero (K.homology i) := by
  rw [Functor.mapHomologicalComplex_obj_exactAt_iff, exact_map_toAlmost_iff]
  rfl

/-- A complex {lean}`K` of {lean}`V`-modules becomes acyclic after almostification iff all of its
homology modules are almost zero. -/
theorem acyclic_mapHomologicalComplex_toAlmost_iff {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{u} V) c) :
    (((toAlmost S).mapHomologicalComplex c).obj K).Acyclic ↔
      ∀ i : ι, S.IsAlmostZero (K.homology i) := by
  simp_rw [HomologicalComplex.acyclic_iff, exactAt_mapHomologicalComplex_toAlmost_iff]

/-- The inclusion $`m \subseteq V` becomes an isomorphism of almost modules. -/
instance isIso_toAlmost_map_subtype :
    IsIso ((toAlmost S).map (ModuleCat.ofHom S.ideal.subtype)) :=
  (isIso_toAlmost_map_iff S _).mpr S.isAlmostIso_subtype

/-- The action map is inverted by almostification. -/
instance isIso_toAlmost_map_tildeAct (M : ModuleCat.{u} V) :
    IsIso ((toAlmost S).map (ModuleCat.ofHom (S.tildeAct M) :
      ModuleCat.of V (S.tilde ⊗[V] M) ⟶ M)) :=
  (isIso_toAlmost_map_iff S _).mpr (S.isAlmostIso_tildeAct M)

/-- For the zero setup $`(V, 0)`, every almost module is zero. -/
theorem isZero_of_ideal_eq_bot (hS : S.ideal = ⊥) (X : Module S) : IsZero X := by
  refine ((isZero_toAlmost_obj_iff S _).mpr ?_).of_iso ((toAlmost S).objObjPreimageIso X).symm
  rw [BasicSetup.isAlmostZero_iff, hS]
  simp

/-! ### The universal property -/

section lift

variable {D : Type*} [Category* D] [Abelian D] (F : ModuleCat.{u} V ⥤ D)
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The factorisation {lean}`Module S ⥤ D` of an exact functor {lean}`F : ModuleCat V ⥤ D` to an
abelian category that kills almost zero modules. -/
noncomputable def lift (hF : ∀ M : ModuleCat.{u} V, S.IsAlmostZero M → IsZero (F.obj M)) :
    Module S ⥤ D :=
  Localization.lift F ((S.isoModSerre_isInvertedBy_iff F).mpr hF) (toAlmost S)

variable (hF : ∀ M : ModuleCat.{u} V, S.IsAlmostZero M → IsZero (F.obj M))

/-- The factorisation {name}`lift` of {lean}`F` satisfies {lean}`toAlmost S ⋙ lift S F hF ≅ F`. -/
noncomputable def fac : toAlmost S ⋙ lift S F hF ≅ F :=
  Localization.fac F ((S.isoModSerre_isInvertedBy_iff F).mpr hF) (toAlmost S)

/-- {lean}`lift S F hF` is a lifting of {lean}`F` along {lean}`toAlmost S`, with comparison
isomorphism {name}`fac`. Through this instance Mathlib's {name}`Localization.liftNatTrans` and
{name}`Localization.liftNatIso` lift natural transformations between such functors, and
{name}`Localization.natTrans_ext` shows they are determined by their components at the objects
$`M^a`. -/
noncomputable instance :
    Localization.Lifting (toAlmost S) S.almostZero.isoModSerre F (lift S F hF) :=
  ⟨fac S F hF⟩

instance : PreservesFiniteLimits (lift S F hF) :=
  (ObjectProperty.SerreClassLocalization.preservesFiniteLimits_comp_iff (toAlmost S)
    S.almostZero _).mp (preservesFiniteLimits_of_natIso (fac S F hF).symm)

instance : PreservesFiniteColimits (lift S F hF) :=
  (ObjectProperty.SerreClassLocalization.preservesFiniteColimits_comp_iff (toAlmost S)
    S.almostZero _).mp (preservesFiniteColimits_of_natIso (fac S F hF).symm)

/-- Uniqueness of the factorisation: every functor {lean}`G` with {lean}`toAlmost S ⋙ G ≅ F` is
isomorphic to {lean}`lift S F hF`. -/
noncomputable def liftUniq (G : Module S ⥤ D) (e : toAlmost S ⋙ G ≅ F) : G ≅ lift S F hF :=
  letI : Localization.Lifting (toAlmost S) S.almostZero.isoModSerre F G := ⟨e⟩
  Localization.liftNatIso (toAlmost S) S.almostZero.isoModSerre F F G _ (Iso.refl F)

end lift

/-! ### The firm-module model -/

/-- The equivalence between the Serre quotient of modules and the firm-module model. -/
noncomputable def firmEquiv : Module S ≌ S.Firm :=
  Localization.uniq (toAlmost S) S.firm S.almostZero.isoModSerre

/-- The firm representative of an almostification is its firmification. -/
noncomputable def toAlmostCompFirmIso : toAlmost S ⋙ (firmEquiv S).functor ≅ S.firm :=
  Localization.compUniqFunctor (toAlmost S) S.firm S.almostZero.isoModSerre

noncomputable instance :
    Localization.Lifting (toAlmost S) S.almostZero.isoModSerre S.firm (firmEquiv S).functor :=
  ⟨toAlmostCompFirmIso S⟩

instance : (firmEquiv S).functor.Linear V :=
  (Localization.functor_linear_iff (toAlmost S) S.almostZero.isoModSerre V S.firm
    (firmEquiv S).functor).mp inferInstance

instance : (firmEquiv S).functor.Additive :=
  Functor.additive_of_preserves_binary_products _

/-! ### The classical setup -/

instance isEquivalence_toAlmost_classical : (toAlmost (BasicSetup.classical V)).IsEquivalence := by
  have : (𝟭 (ModuleCat.{u} V)).IsLocalization (BasicSetup.classical V).almostZero.isoModSerre :=
    Functor.IsLocalization.for_id _ (BasicSetup.isoModSerre_classical (V := V)).le
  exact Functor.isEquivalence_of_iso ((Functor.leftUnitor _).symm ≪≫
    Localization.compUniqFunctor (𝟭 _) (toAlmost _) (BasicSetup.classical V).almostZero.isoModSerre)

/-- For the classical setup $`(V, V)`, almostification is an equivalence between {lean}`V`-modules
and almost {lean}`V`-modules. -/
noncomputable def classicalEquiv : ModuleCat.{u} V ≌ Module (BasicSetup.classical V) :=
  (toAlmost (BasicSetup.classical V)).asEquivalence

@[simp]
theorem classicalEquiv_functor :
    (classicalEquiv (V := V)).functor = toAlmost (BasicSetup.classical V) :=
  (rfl)

/-- If {lean}`S.ideal` generates the unit ideal in a {lean}`V`-algebra {lean}`W`, then
{lean}`S.baseChange W` is classical, so almostification
{lean}`ModuleCat W ⥤ Module (S.baseChange W)` is an equivalence of categories. -/
theorem isEquivalence_toAlmost_baseChange (W : Type u) [CommRing W] [_root_.Algebra V W]
    (hW : S.ideal.map (algebraMap V W) = ⊤) :
    (toAlmost (S.baseChange W)).IsEquivalence := by
  rw [S.baseChange_eq_classical_of_map_eq_top W hW]
  infer_instance

/-- If {lean}`S.ideal` generates the unit ideal in a {lean}`V`-algebra {lean}`W`, almostification
identifies honest {lean}`W`-modules with almost {lean}`W`-modules over {lean}`S.baseChange W`. -/
noncomputable def toAlmostBaseChangeEquiv (W : Type u) [CommRing W] [_root_.Algebra V W]
    (hW : S.ideal.map (algebraMap V W) = ⊤) :
    ModuleCat.{u} W ≌ Module (S.baseChange W) :=
  have := isEquivalence_toAlmost_baseChange S W hW
  (toAlmost (S.baseChange W)).asEquivalence

/-- The forward functor of {name}`toAlmostBaseChangeEquiv` is almostification over
{lean}`S.baseChange W`. -/
@[simp]
theorem toAlmostBaseChangeEquiv_functor (W : Type u) [CommRing W] [_root_.Algebra V W]
    (hW : S.ideal.map (algebraMap V W) = ⊤) :
    (toAlmostBaseChangeEquiv S W hW).functor = toAlmost (S.baseChange W) :=
  (rfl)

end Module

end TauCeti.Almost
