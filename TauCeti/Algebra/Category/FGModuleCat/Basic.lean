/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.RingTheory.Finiteness.Prod
public import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts

import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Finitely generated modules

This file provides general results about Mathlib's category of finitely generated modules.
Additivity of finite-free rank on biproducts makes dimension a split-additive invariant, which
feeds the Grothendieck-group computation for finite-dimensional vector spaces.

## Main results

* {forward}`FGModuleCat.hom_hom_ofHom`: the linear map underlying {name}`FGModuleCat.ofHom` $`f` is
  $`f`, the analogue of Mathlib's {name}`ModuleCat.hom_ofHom`.
* {forward}`FGModuleCat.forget₂_obj`, {forward}`FGModuleCat.forget₂_map`: the forgetful functor to
  {name}`ModuleCat` over $`R` takes underlying modules and morphisms.
* {forward}`FGModuleCat.forget₂_additive`: the forgetful functor to {name}`ModuleCat` over $`R` is
  additive, over any ring.
* {forward}`FGModuleCat.finite_comp_forget₂_obj`: the values of a functor to {name}`FGModuleCat`
  over $`R`, composed with the forgetful functor, are finitely generated modules.
* {forward}`FGModuleCat.finite_forget₂_obj`: the values of the forgetful functor to
  {name}`ModuleCat` over $`R` are finitely generated modules.
* {forward}`FGModuleCat.forget₂Braided`: over a commutative ring, the forgetful functor to
  {name}`ModuleCat` over $`R` is braided.
* {forward}`FGModuleCat.hom_hom_add`, {forward}`FGModuleCat.hom_hom_smul`: morphisms of finitely
  generated modules add and scale pointwise, the companions of Mathlib's
  {name}`FGModuleCat.hom_hom_comp` and {name}`FGModuleCat.hom_hom_id`.
* {forward}`FGModuleCat.braiding_hom_hom_hom`: the braiding of finitely generated modules is the
  swap {name}`TensorProduct.comm` of the tensor product.
* {forward}`FGModuleCat.whiskerRight_hom_hom`: right whiskering of finitely generated modules is
  {name}`LinearMap.rTensor`.
* {forward}`FGModuleCat.biprodIsoProd`: the biproduct of two finitely generated modules is their
  product, the analogue of Mathlib's {name}`ModuleCat.biprodIsoProd`, with its projection lemmas
  {forward}`FGModuleCat.biprodIsoProd_inv_comp_fst` and
  {forward}`FGModuleCat.biprodIsoProd_inv_comp_snd`.
* {forward}`FGModuleCat.finrank_biprod`: rank is additive on biproducts of finite free modules.
* The finitely generated modules are closed under finite products and direct summands, and
  {name}`FGModuleCat` over $`R` has finite biproducts.
* {forward}`FGModuleCat.preservesMonomorphisms_ι`: a monomorphism of {name}`FGModuleCat` over $`R`
  is injective.
* {forward}`ModuleCat.isFG_isClosedUnderSubobjects`: over a left Noetherian ring, finitely generated
  modules are closed under subobjects.
* {forward}`ModuleCat.isFG_isClosedUnderQuotients`: finitely generated modules are closed under
  quotients.
* {forward}`TauCeti.FGModuleCat.homLinearEquivOfIsScalarTower`: for an algebra $`R` over a field
  $`k`, morphisms into {name}`FGModuleCat.of` $`R` $`M` are the $`R`-linear maps into $`M`,
  $`k`-linearly for the original $`k`-action on $`M` rather than the category's restricted scalar
  action.
* {forward}`FGModuleCat.tensorUnitHomLinearEquiv`: morphisms from the tensor unit of
  {name}`FGModuleCat` over $`R` to $`W` identify $`R`-linearly with $`W` by evaluation at $`1`.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe u v w

/-- The linear map underlying {lean}`FGModuleCat.ofHom f` is {lean}`f`. -/
@[simp]
theorem _root_.FGModuleCat.hom_hom_ofHom {R : Type u} [Ring R] {V W : Type v} [AddCommGroup V]
    [Module R V] [Module.Finite R V] [AddCommGroup W] [Module R W] [Module.Finite R W]
    (f : V →ₗ[R] W) : (FGModuleCat.ofHom f).hom.hom = f :=
  (rfl)

/-- The forgetful functor from finitely generated modules sends an object to its underlying
module: it is the inclusion of a full subcategory. -/
@[simp]
theorem _root_.FGModuleCat.forget₂_obj {R : Type u} [Ring R] (X : FGModuleCat.{v} R) :
    (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).obj X = X.obj :=
  rfl

/-- The forgetful functor from finitely generated modules sends a morphism to its underlying
morphism of modules. -/
@[simp]
theorem _root_.FGModuleCat.forget₂_map {R : Type u} [Ring R] {X Y : FGModuleCat.{v} R}
    (f : X ⟶ Y) : (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).map f = f.hom :=
  rfl

/-- The inclusion of finitely generated modules into all modules is additive, over any ring.
Mathlib provides this only over a commutative ring. -/
instance _root_.FGModuleCat.forget₂_additive (R : Type u) [Ring R] :
    (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).Additive :=
  -- The full-subcategory `HasForget₂` instance defines `forget₂` as the inclusion `P.ι`, so the
  -- instance of `(ModuleCat.isFG R).ι` transfers by `inferInstanceAs`.
  inferInstanceAs ((ModuleCat.isFG.{v} R).ι.Additive)

/-- The values of a functor to finitely generated modules, regarded as modules, are finitely
generated. This lets results stated for functors {lean}`F : D ⥤ ModuleCat R` with finitely generated
values, such as
{name (scope := "TauCeti.CategoryTheory.Tannaka.Reconstruction.Equivalence")}`CategoryTheory.Functor.reconstructionEquivalence`,
apply to a functor $`w` : {lean}`D ⥤ FGModuleCat R` through $`w` composed with
{lean}`forget₂ (FGModuleCat R) (ModuleCat R)`. -/
instance _root_.FGModuleCat.finite_comp_forget₂_obj {R : Type u} [Ring R] {D : Type*}
    [Category D] (F : D ⥤ FGModuleCat.{v} R) (X : D) :
    Module.Finite R ((F ⋙ forget₂ (FGModuleCat R) (ModuleCat R)).obj X) :=
  (F.obj X).property

/-- The values of the forgetful functor from finitely generated modules are finitely generated
modules. -/
instance _root_.FGModuleCat.finite_forget₂_obj {R : Type u} [Ring R] (X : FGModuleCat.{v} R) :
    Module.Finite R ((forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).obj X) :=
  X.property

/-- The forgetful functor from finitely generated modules is braided: it is the inclusion of a
full braided monoidal subcategory. -/
noncomputable instance _root_.FGModuleCat.forget₂Braided (R : Type u) [CommRing R] :
    (forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)).Braided :=
  -- The full-subcategory `HasForget₂` instance defines `forget₂` as the inclusion `P.ι`.
  inferInstanceAs (ModuleCat.isFG.{u} R).ι.Braided

/-- The linear map underlying a sum of morphisms of finitely generated modules is the sum of the
linear maps underlying them: addition of morphisms in a full subcategory of {lean}`ModuleCat R` is
the addition of the underlying linear maps. -/
@[simp]
theorem _root_.FGModuleCat.hom_hom_add {R : Type u} [Ring R] {V W : FGModuleCat.{v} R}
    (f g : V ⟶ W) : (f + g).hom.hom = f.hom.hom + g.hom.hom :=
  (rfl)

/-- The linear map underlying a scalar multiple of a morphism of finitely generated modules over a
commutative ring is the scalar multiple of the underlying linear map. -/
@[simp]
theorem _root_.FGModuleCat.hom_hom_smul {R : Type u} [CommRing R] {V W : FGModuleCat.{v} R}
    (r : R) (f : V ⟶ W) : (r • f).hom.hom = r • f.hom.hom :=
  (rfl)

open MonoidalCategory in
/-- The linear map underlying the braiding of finitely generated modules over a commutative ring
is the swap of the factors of the tensor product. -/
@[simp]
theorem _root_.FGModuleCat.braiding_hom_hom_hom {R : Type u} [CommRing R]
    (V W : FGModuleCat.{u} R) :
    (β_ V W).hom.hom.hom = (TensorProduct.comm R V W).toLinearMap :=
  (rfl)

open MonoidalCategory in
/-- The linear map underlying the right whiskering {lean}`f ▷ U` of finitely generated modules over
a commutative ring is {lean}`LinearMap.rTensor U f.hom.hom`. Not a simp lemma: simp first unfolds
{lean}`f ▷ U` to the whiskering in {name}`ModuleCat` via {name}`ObjectProperty.whiskerRight_def`,
and Mathlib's {name}`ModuleCat.hom_whiskerRight` is likewise not a simp lemma. -/
theorem _root_.FGModuleCat.whiskerRight_hom_hom {R : Type u} [CommRing R]
    {V W : FGModuleCat.{u} R} (f : V ⟶ W) (U : FGModuleCat.{u} R) :
    (f ▷ U).hom.hom = f.hom.hom.rTensor U :=
  (rfl)

attribute [local instance] HasBinaryBiproducts.of_hasBinaryCoproducts

/-- The biproduct of two finitely generated modules is their product, the analogue of Mathlib's
{name}`ModuleCat.biprodIsoProd`. -/
noncomputable def _root_.FGModuleCat.biprodIsoProd {R : Type u} [Ring R]
    (X Y : FGModuleCat.{v} R) : (X ⊞ Y : FGModuleCat.{v} R) ≅ FGModuleCat.of R (X × Y) :=
  letI F := forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)
  letI : PreservesBinaryBiproduct X Y F := preservesBinaryBiproduct_of_preservesBinaryCoproduct F
  F.preimageIso (F.mapBiprod X Y ≪≫ ModuleCat.biprodIsoProd X.obj Y.obj)

/-- The inverse of {name}`FGModuleCat.biprodIsoProd` followed by the first biproduct projection is
the first product projection. -/
@[simp, elementwise]
theorem _root_.FGModuleCat.biprodIsoProd_inv_comp_fst {R : Type u} [Ring R]
    (X Y : FGModuleCat.{v} R) :
    (FGModuleCat.biprodIsoProd X Y).inv ≫ biprod.fst = FGModuleCat.ofHom (LinearMap.fst R X Y) := by
  have : PreservesBinaryBiproduct X Y (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)) :=
    preservesBinaryBiproduct_of_preservesBinaryCoproduct _
  apply (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).map_injective
  rw [Functor.map_comp, FGModuleCat.biprodIsoProd, Functor.preimageIso_inv, Functor.map_preimage,
    Iso.trans_inv, Category.assoc, Functor.mapBiprod_inv_map_fst]
  -- The forgetful functor sends `X` to `X.obj` and `FGModuleCat.ofHom f` to `ModuleCat.ofHom f`
  -- definitionally, so Mathlib's projection lemma closes the goal up to that unfolding.
  exact ModuleCat.biprodIsoProd_inv_comp_fst _ _

/-- The inverse of {name}`FGModuleCat.biprodIsoProd` followed by the second biproduct projection is
the second product projection. -/
@[simp, elementwise]
theorem _root_.FGModuleCat.biprodIsoProd_inv_comp_snd {R : Type u} [Ring R]
    (X Y : FGModuleCat.{v} R) :
    (FGModuleCat.biprodIsoProd X Y).inv ≫ biprod.snd = FGModuleCat.ofHom (LinearMap.snd R X Y) := by
  have : PreservesBinaryBiproduct X Y (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)) :=
    preservesBinaryBiproduct_of_preservesBinaryCoproduct _
  apply (forget₂ (FGModuleCat.{v} R) (ModuleCat.{v} R)).map_injective
  rw [Functor.map_comp, FGModuleCat.biprodIsoProd, Functor.preimageIso_inv, Functor.map_preimage,
    Iso.trans_inv, Category.assoc, Functor.mapBiprod_inv_map_snd]
  -- As for `biprodIsoProd_inv_comp_fst`.
  exact ModuleCat.biprodIsoProd_inv_comp_snd _ _

/-- The rank of a biproduct of finite free modules is the sum of their ranks. -/
@[simp]
theorem _root_.FGModuleCat.finrank_biprod (R : Type u) [Ring R] [StrongRankCondition R]
    (X Y : FGModuleCat.{v} R) [Module.Free R X] [Module.Free R Y] :
    Module.finrank R ((X ⊞ Y : FGModuleCat.{v} R) : Type v) =
      Module.finrank R X + Module.finrank R Y :=
  (FGModuleCat.isoToLinearEquiv (FGModuleCat.biprodIsoProd X Y)).finrank_eq.trans
    Module.finrank_prod


namespace FGModuleCat

variable (k : Type w) [Field k] {R : Type u} [Ring R] [Algebra k R] {M : Type v}
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]

/-- Category morphisms into {lean}`M` identify with linear maps into {lean}`M`, respecting its
original {lean}`k`-action rather than the category's restricted scalar action. -/
noncomputable def homLinearEquivOfIsScalarTower (N : FGModuleCat.{v} R) :
    (N ⟶ FGModuleCat.of R M) ≃ₗ[k] (N →ₗ[R] M) where
  toFun f := f.hom.hom
  invFun f := FGModuleCat.ofHom f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c f := by
    apply LinearMap.ext
    intro x
    -- `ModuleCat.linearOverField` acts on morphisms through `ModuleCat.moduleOfAlgebraModule`,
    -- so `(c • f) x` unfolds by definition to `algebraMap k R c • f x`.
    exact algebraMap_smul R c (f.hom.hom x)

/-- The comparison preserves the underlying linear map. -/
@[simp]
theorem homLinearEquivOfIsScalarTower_apply (N : FGModuleCat.{v} R)
    (f : N ⟶ FGModuleCat.of R M) :
    homLinearEquivOfIsScalarTower k N f = f.hom.hom := (rfl)

/-- The inverse comparison bundles a linear map as a category morphism. -/
@[simp]
theorem homLinearEquivOfIsScalarTower_symm_apply (N : FGModuleCat.{v} R)
    (f : N →ₗ[R] M) :
    (homLinearEquivOfIsScalarTower k N).symm f = FGModuleCat.ofHom f := (rfl)

end FGModuleCat

/-! ### Closure properties of {name}`ModuleCat.isFG` -/

variable (R : Type u) [Ring R]

instance : (ModuleCat.isFG.{v} R).IsClosedUnderIsomorphisms where
  of_iso {M N} e h := by
    have : Module.Finite R M := (ModuleCat.isFG_iff M).mp h
    exact (ModuleCat.isFG_iff N).mpr (Module.Finite.equiv e.toLinearEquiv)

instance : (ModuleCat.isFG.{v} R).ContainsZero where
  exists_zero := ⟨ModuleCat.of R PUnit, ModuleCat.isZero_of_subsingleton _,
    (ModuleCat.isFG_iff _).mpr inferInstance⟩

instance : (ModuleCat.isFG.{v} R).IsClosedUnderBinaryProducts :=
  ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun M N hM hN ↦ by
    have : Module.Finite R M := (ModuleCat.isFG_iff M).mp hM
    have : Module.Finite R N := (ModuleCat.isFG_iff N).mp hN
    exact (ModuleCat.isFG_iff _).mpr
      (Module.Finite.equiv (ModuleCat.biprodIsoProd M N).toLinearEquiv.symm)

instance : (ModuleCat.isFG.{v} R).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- A direct summand of a finitely generated module is finitely generated, as a quotient of it. -/
instance : (ModuleCat.isFG.{v} R).IsStableUnderRetracts where
  of_retract {M N} h hN := by
    have : Module.Finite R N := (ModuleCat.isFG_iff N).mp hN
    exact (ModuleCat.isFG_iff M).mpr h.moduleFinite

variable {R} in
/-- *Testing on a cyclic submodule*: a morphism out of {lean}`X` composes to zero with the inclusion
of the cyclic submodule $`R \cdot x` exactly when it kills {lean}`x`. -/
@[simp]
theorem _root_.FGModuleCat.span_singleton_subtype_comp_eq_zero_iff (X : FGModuleCat.{v} R)
    {Y : FGModuleCat.{v} R} (x : X.obj) (f : X ⟶ Y) :
    (ObjectProperty.homMk (ModuleCat.ofHom (R ∙ x).subtype) : FGModuleCat.of R (R ∙ x) ⟶ X) ≫ f =
      0 ↔ f.hom.hom x = 0 := by
  -- The inclusion into `ModuleCat R` is faithful, which reduces this to linear maps.
  rw [← Functor.map_injective_iff (ObjectProperty.ι _), Functor.map_comp, Functor.map_zero,
    ModuleCat.hom_ext_iff]
  simp only [ObjectProperty.ι_map, ObjectProperty.homMk_hom, ModuleCat.hom_comp,
    ModuleCat.hom_ofHom, ModuleCat.hom_zero]
  rw [← LinearMap.le_ker_iff_comp_subtype_eq_zero, Submodule.span_singleton_le_iff_mem,
    LinearMap.mem_ker]

variable {R} in
/-- The inclusion of the cyclic submodule $`R \cdot x` into {lean}`X` is zero exactly when {lean}`x`
is. -/
@[simp]
theorem _root_.FGModuleCat.span_singleton_subtype_eq_zero_iff (X : FGModuleCat.{v} R)
    (x : X.obj) :
    (ObjectProperty.homMk (ModuleCat.ofHom (R ∙ x).subtype) : FGModuleCat.of R (R ∙ x) ⟶ X) =
      0 ↔ x = 0 := by
  simpa using X.span_singleton_subtype_comp_eq_zero_iff x (𝟙 X)

variable {R} in
/-- *A monomorphism of finitely generated modules is an injective linear map*: an element killed
by the monomorphism generates a cyclic submodule whose inclusion it kills. -/
theorem _root_.FGModuleCat.injective_of_mono {X Y : FGModuleCat.{v} R} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.hom.hom :=
  (injective_iff_map_eq_zero _).2 fun x hx ↦ (X.span_singleton_subtype_eq_zero_iff x).1 <|
    (cancel_mono f).1 (((X.span_singleton_subtype_comp_eq_zero_iff x f).2 hx).trans
      zero_comp.symm)

/-- *A monomorphism of finitely generated modules is injective*: the inclusion
{lean}`FGModuleCat R ⥤ ModuleCat R` preserves monomorphisms, over any ring {lean}`R`. -/
instance _root_.FGModuleCat.preservesMonomorphisms_ι :
    (ModuleCat.isFG.{v} R).ι.PreservesMonomorphisms where
  preserves f _ := (ModuleCat.mono_iff_injective _).2 (FGModuleCat.injective_of_mono f)

/-- *Finitely generated modules form a balanced category*: a morphism of finitely
generated modules that is both a monomorphism and an epimorphism is an isomorphism,
over any ring. -/
instance : Balanced (FGModuleCat.{v} R) :=
  -- Definitional crossing: `(ModuleCat.isFG R).ι` agrees definitionally with
  -- `forget₂ (FGModuleCat R) (ModuleCat R)`, so the mono-preservation instance
  -- for `ι` supplies mono-preservation for `forget₂`.
  letI : (forget₂ (FGModuleCat R) (ModuleCat R)).PreservesMonomorphisms :=
    FGModuleCat.preservesMonomorphisms_ι (R := R)
  (forget₂ (FGModuleCat R) (ModuleCat R)).balanced_of_preserves

/-- *Over a left Noetherian ring, finitely generated modules are closed under subobjects*: a
submodule of a finitely generated module is finitely generated. -/
instance _root_.ModuleCat.isFG_isClosedUnderSubobjects [IsNoetherianRing R] :
    (ModuleCat.isFG.{v} R).IsClosedUnderSubobjects where
  prop_of_mono f _ hY := by
    rw [ModuleCat.isFG_iff] at hY ⊢
    exact Module.Finite.of_injective f.hom ((ModuleCat.mono_iff_injective f).1 inferInstance)

/-- *Finitely generated modules are closed under quotients*: a quotient of a finitely generated
module is finitely generated. -/
instance _root_.ModuleCat.isFG_isClosedUnderQuotients :
    (ModuleCat.isFG.{v} R).IsClosedUnderQuotients where
  prop_of_epi f _ hX := by
    rw [ModuleCat.isFG_iff] at hX ⊢
    exact Module.Finite.of_surjective f.hom ((ModuleCat.epi_iff_surjective f).1 inferInstance)

instance : HasFiniteBiproducts (FGModuleCat.{v} R) :=
  .of_hasFiniteProducts

instance : HasBinaryBiproducts (FGModuleCat.{v} R) :=
  hasBinaryBiproducts_of_finite_biproducts _

end TauCeti

namespace FGModuleCat

open CategoryTheory MonoidalCategory

universe u

variable {R : Type u} [CommRing R]

/-- Morphisms out of the monoidal unit {lean}`𝟙_ (FGModuleCat R)` identify {lean}`R`-linearly with
the elements of the target module by evaluation at $`1 : R`. -/
def tensorUnitHomLinearEquiv (W : FGModuleCat.{u} R) :
    (𝟙_ (FGModuleCat.{u} R) ⟶ W) ≃ₗ[R] W :=
  InducedCategory.homLinearEquiv ≪≫ₗ ModuleCat.homLinearEquiv ≪≫ₗ
    LinearMap.ringLmapEquivSelf R R W

/-- {name}`tensorUnitHomLinearEquiv` evaluates a morphism out of {lean}`𝟙_ (FGModuleCat R)` at
$`1 : R`. -/
@[simp]
theorem tensorUnitHomLinearEquiv_apply (W : FGModuleCat.{u} R) (f : 𝟙_ (FGModuleCat.{u} R) ⟶ W) :
    tensorUnitHomLinearEquiv W f = f.hom.hom (1 : R) :=
  (rfl)

/-- The inverse of {name}`tensorUnitHomLinearEquiv` sends $`w : W` to
{lean}`LinearMap.toSpanSingleton R W w`. -/
@[simp]
theorem tensorUnitHomLinearEquiv_symm_apply_hom_hom (W : FGModuleCat.{u} R) (w : W) :
    ((tensorUnitHomLinearEquiv W).symm w).hom.hom = LinearMap.toSpanSingleton R W w :=
  (rfl)

/-- Postcomposition on {lean}`𝟙_ (FGModuleCat R) ⟶ W` corresponds under
{name}`tensorUnitHomLinearEquiv` to the underlying linear map. -/
theorem conj_tensorUnitHomLinearEquiv_rightComp {W : FGModuleCat.{u} R} (f : W ⟶ W) :
    (tensorUnitHomLinearEquiv W).conj (Linear.rightComp R (𝟙_ (FGModuleCat.{u} R)) f) =
      f.hom.hom := by
  ext w
  simp only [LinearEquiv.conj_apply_apply, Linear.rightComp_apply,
    tensorUnitHomLinearEquiv_apply, hom_hom_comp, LinearMap.comp_apply,
    tensorUnitHomLinearEquiv_symm_apply_hom_hom]
  exact congrArg f.hom.hom (LinearMap.toSpanSingleton_apply_one R W w)

end FGModuleCat
