/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Generator.StrongGenerator
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.CategoryTheory.FinitelyPresentedFunctor.Basic

import TauCeti.CategoryTheory.Functor.LocallySmall
import scripts.DocRoles

set_option doc.verso true

/-!
# Modules over a preadditive category

Let $`C` be a preadditive category. A $`C`-module is a contravariant additive functor
$`C^{\mathrm{op}} \longrightarrow \operatorname{AddCommGrpCat}`, and {forward}`TauCeti.ModCat` $`C`,
defined as {forward_lean (ns := CategoryTheory)}`Cᵒᵖ ⥤+ AddCommGrpCat.{w}`, is the category of
$`C`-modules, the full subcategory of additive functors in
$`C^{\mathrm{op}} \longrightarrow \operatorname{AddCommGrpCat}_{w}`. Covariant additive functors
$`C \longrightarrow \operatorname{AddCommGrpCat}` are the objects of
$`\operatorname{ModCat}(C^{\mathrm{op}})`. For a ring $`A`, the category
$`\operatorname{ModCat}(\operatorname{SingleObj}(A^{\mathrm{mop}}))` is the category of left
$`A`-modules.

The additive functors contain zero and are closed under kernels, cokernels, and the limits and
colimits of the target ({module}`TauCeti.CategoryTheory.Preadditive.AdditiveFunctor.Basic`).
Mathlib's {module}`Mathlib.CategoryTheory.Abelian.Subcategory` then makes
$`\operatorname{ModCat}(C)` abelian, and it has every shape of colimit that
{forward_lean}`AddCommGrpCat.{w}` has.

The representable functors $`\operatorname{Hom}(-, X)` form the Yoneda embedding
{forward}`TauCeti.ModCat.yoneda`, a functor from $`C` to $`\operatorname{ModCat}(C)`, and they are
projective by the Yoneda lemma. When $`D` is linear over a ring $`R`, so is the category
$`D \longrightarrow A` of additive functors into any preadditive $`A`
({name}`CategoryTheory.AdditiveFunctor.sourceLinear`); in particular $`\operatorname{ModCat}(D)` is
$`R`-linear (\[Mitchell, §11\]). This structure is a scoped instance, not a global instance, since
at $`R = \mathbb{Z}` it agrees with the canonical action of the abelian groups
$`F \longrightarrow G` only propositionally. Finally, finitely presented functors are additive, so
$`\operatorname{mod}(C)` is a full subcategory of $`\operatorname{ModCat}(C)`.

## Main definitions

* {forward}`TauCeti.ModCat` $`C`: the category
  {forward_lean (ns := CategoryTheory)}`Cᵒᵖ ⥤+ AddCommGrpCat.{w}` of $`C`-modules.
* {forward}`TauCeti.ModCat.yoneda` $`C`, a functor from $`C` to $`\operatorname{ModCat}(C)`: the
  Yoneda embedding $`X \mapsto \operatorname{Hom}(-, X)`.
* {forward}`TauCeti.ModCat.yonedaHomEquiv`: the Yoneda lemma
  $`(\operatorname{Hom}(-, X) \longrightarrow M) \simeq_{+} M(X)` for modules.
* {forward}`TauCeti.ModCat.ofFinitelyPresented` $`C`: the fully faithful inclusion
  $`\operatorname{mod}(C) \longrightarrow \operatorname{ModCat}(C)`.

## Main results

* {name}`CategoryTheory.Abelian` for $`\operatorname{ModCat}(C)` and
  {forward_lean (ns := TauCeti)}`CategoryTheory.Limits.HasColimitsOfShape J (ModCat C)`, found by
  instance inference from the closure instances for additive functors and Mathlib's
  full-subcategory instances.
* {forward (full := TauCeti.ModCat.isSeparating_yoneda)}`ModCat.isSeparating_yoneda`: representable
  modules separate morphisms in $`\operatorname{ModCat}_{v}(C)`, where $`v` is the universe of the
  morphisms of $`C`, by the Yoneda equivalence
  {forward (full := TauCeti.ModCat.yonedaHomEquiv)}`ModCat.yonedaHomEquiv`.
* $`\operatorname{Projective}(\operatorname{yoneda}(C)(X))`: representable modules are projective.
* {forward (full := TauCeti.ModCat.preservesColimitsOfSize_of_evaluation)}`ModCat.preservesColimitsOfSize_of_evaluation`
  and
  {forward (full := TauCeti.ModCat.preservesColimitsOfShape_of_evaluation)}`ModCat.preservesColimitsOfShape_of_evaluation`:
  a functor into modules preserves colimits (of a given shape) if each of its evaluations does.
* {forward (full := TauCeti.ModCat.exists_retract_coproduct_yoneda)}`ModCat.exists_retract_coproduct_yoneda`
  shows that over an essentially small preadditive category, every projective module is a retract of
  a small coproduct of representable modules.
* {forward}`TauCeti.ModCat.linear`: the scoped instance {name}`CategoryTheory.Linear` $`R` on the
  additive functors from $`D` to $`\operatorname{AddCommGrpCat}` for an $`R`-linear preadditive
  category $`D`; after {lit}`open scoped TauCeti.ModCat`, specializing $`D` to an opposite
  category gives {name}`CategoryTheory.Linear` $`R` on $`\operatorname{ModCat}(D)`.
* {forward}`TauCeti.ModCat.yoneda_linear`, the instance {name}`CategoryTheory.Functor.Linear` $`R`
  on {forward}`TauCeti.ModCat.yoneda` $`C`: for this structure, the Yoneda embedding of an
  $`R`-linear category is $`R`-linear.

## References

* B. Mitchell, _Rings with several objects_, Adv. Math. 8 (1972), 1–161, §§3, 11.
-/

public section

universe w v u w₁ w₂

open CategoryTheory Limits Opposite

namespace TauCeti

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- The category {lean}`Mod C` of {lean}`C`-modules: the contravariant additive functors
{lean}`Cᵒᵖ ⥤+ AddCommGrpCat.{w}`. Covariant additive functors on {lean}`C` are the objects of
{lean}`ModCat Cᵒᵖ`. -/
abbrev ModCat := Cᵒᵖ ⥤+ AddCommGrpCat.{w}

/-- `Mod C` is abelian: instance inference finds this from the closure instances for
additive functors. -/
noncomputable example : Abelian (ModCat.{w} C) := inferInstance

/-- `Mod C` has every shape of colimit that `AddCommGrpCat.{w}` has, again by inference. -/
example {J : Type*} [Category J] [HasColimitsOfShape J AddCommGrpCat.{w}] :
    HasColimitsOfShape J (ModCat.{w} C) :=
  inferInstance

namespace ModCat

/-- Finite products in the abelian category of additive modules are biproducts. -/
instance hasFiniteBiproducts : HasFiniteBiproducts (ModCat.{w} C) :=
  HasFiniteBiproducts.of_hasFiniteProducts

variable {C} in
/-- A functor into modules preserves colimits of shape {lean}`J` if each of its evaluations does:
colimits of additive functors are created by the inclusion into all functors, where they are
computed objectwise. -/
theorem preservesColimitsOfShape_of_evaluation {X : Type*} [Category* X] (G : X ⥤ ModCat.{w} C)
    (J : Type*) [Category* J]
    (h : ∀ c : C, PreservesColimitsOfShape J
      (G ⋙ (additiveFunctor Cᵒᵖ AddCommGrpCat.{w}).ι ⋙ (evaluation _ _).obj (op c))) :
    PreservesColimitsOfShape J G :=
  have := Limits.preservesColimitsOfShape_of_evaluation
    (G ⋙ (additiveFunctor Cᵒᵖ AddCommGrpCat.{w}).ι) J fun c ↦ h c.unop
  preservesColimitsOfShape_of_reflects_of_preserves G (additiveFunctor Cᵒᵖ AddCommGrpCat.{w}).ι

variable {C} in
/-- A functor into modules preserves colimits if each of its evaluations does, by
{name}`ModCat.preservesColimitsOfShape_of_evaluation` at each shape. -/
theorem preservesColimitsOfSize_of_evaluation {X : Type*} [Category* X] (G : X ⥤ ModCat.{w} C)
    (h : ∀ c : C, PreservesColimitsOfSize.{w₁, w₂}
      (G ⋙ (additiveFunctor Cᵒᵖ AddCommGrpCat.{w}).ι ⋙ (evaluation _ _).obj (op c))) :
    PreservesColimitsOfSize.{w₁, w₂} G where
  preservesColimitsOfShape {J} _ :=
    preservesColimitsOfShape_of_evaluation G J fun c ↦ (h c).preservesColimitsOfShape

/-- The Yoneda embedding $`X \mapsto \operatorname{Hom}(-, X)` of {lean}`C` into {lean}`Mod C`: the
lift of {name}`preadditiveYoneda` through the full subcategory of additive functors. It is fully
faithful by the {name}`ObjectProperty.lift` instances, and {name}`ObjectProperty.liftCompιIso`
recovers {name}`preadditiveYoneda`. -/
abbrev yoneda : C ⥤ ModCat.{v} C :=
  ObjectProperty.lift _ preadditiveYoneda fun _ ↦ (additiveFunctor_iff _).2 inferInstance

variable {C}

/-- A nonzero module has a nonzero element at some object. -/
theorem exists_ne_zero_of_not_isZero (M : ModCat.{w} C) (hM : ¬ IsZero M) :
    ∃ (X : Cᵒᵖ) (x : M.obj.obj X), x ≠ 0 := by
  by_contra! hzero
  apply hM
  rw [IsZero.iff_id_eq_zero]
  ext X x
  simp [hzero X x]

/-- *The Yoneda lemma for modules.* Evaluation at {lean}`𝟙 X` identifies the morphisms from the
representable module $`\operatorname{Hom}(-, X)` to a module {lean}`M` with the elements of
{lean}`M` at {lean}`X`. -/
def yonedaHomEquiv {X : C} {M : ModCat.{v} C} :
    ((yoneda C).obj X ⟶ M) ≃+ M.obj.obj (op X) :=
  InducedCategory.homAddEquiv.trans preadditiveYonedaHomEquiv

/-- The Yoneda equivalence for modules evaluates a morphism at the representing identity. -/
theorem yonedaHomEquiv_apply {X : C} {M : ModCat.{v} C} (f : (yoneda C).obj X ⟶ M) :
    yonedaHomEquiv f = f.hom.app (op X) (𝟙 X) :=
  preadditiveYonedaHomEquiv_apply f.hom

/-- The inverse Yoneda equivalence for modules sends an arrow to its action on the given
element. -/
@[simp]
theorem yonedaHomEquiv_symm_hom_app_apply {X : C} {M : ModCat.{v} C} (x : M.obj.obj (op X))
    (Y : Cᵒᵖ) (f : Y.unop ⟶ X) :
    dsimp% (yonedaHomEquiv.symm x).hom.app Y f = M.obj.map f.op x :=
  preadditiveYonedaHomEquiv_symm_app_apply x Y f

/-- The Yoneda equivalence for modules is natural in the target module. -/
theorem yonedaHomEquiv_comp {X : C} {M N : ModCat.{v} C} (f : (yoneda C).obj X ⟶ M)
    (g : M ⟶ N) : yonedaHomEquiv (f ≫ g) = g.hom.app (op X) (yonedaHomEquiv f) :=
  preadditiveYonedaHomEquiv_comp f.hom g.hom

/-- Evaluating the Yoneda image of an arrow recovers that arrow. -/
@[simp↓] -- Evaluate before simplifying the lifted Yoneda map.
theorem yonedaHomEquiv_yoneda_map {X Y : C} (f : X ⟶ Y) :
    yonedaHomEquiv ((yoneda C).map f) = f :=
  preadditiveYonedaHomEquiv_yoneda_map f

/-- The inverse Yoneda equivalence for modules is natural in the representing object. -/
theorem yonedaHomEquiv_symm_naturality_left {M : ModCat.{v} C} {X Y : C}
    (f : X ⟶ Y) (x : M.obj.obj (op Y)) :
    (yoneda C).map f ≫ yonedaHomEquiv.symm x = yonedaHomEquiv.symm (M.obj.map f.op x) :=
  ObjectProperty.hom_ext _ (preadditiveYonedaHomEquiv_symm_naturality_left f x)

/-- The representable modules separate morphisms of modules in {lean}`ModCat.{v} C`, where $`v` is
the universe of the morphisms of {lean}`C`: the representables take values in
{lean}`AddCommGrpCat.{v}`. An element $`x` of a module $`F` at {lean}`X` is the value of
{name}`yonedaHomEquiv` on the morphism {name}`AddEquiv.symm` of {name}`yonedaHomEquiv` applied to
$`x` out of the representable module at {lean}`X`, so two morphisms agreeing after every such
morphism agree on $`x`. -/
theorem isSeparating_yoneda :
    (ObjectProperty.ofObj (yoneda C).obj).IsSeparating := by
  intro F G f g h
  apply ObjectProperty.hom_ext
  ext X x
  have hc (k : F ⟶ G) : k.hom.app X x = yonedaHomEquiv (yonedaHomEquiv.symm x ≫ k) := by
    rw [yonedaHomEquiv_comp, AddEquiv.apply_symm_apply]
  rw [hc f, hc g, h _ ⟨X.unop⟩ (yonedaHomEquiv.symm x)]

private theorem isSeparating_smallModel_yoneda [EssentiallySmall.{v} C] :
    (ObjectProperty.ofObj ((equivSmallModel.{v} C).inverse ⋙ yoneda C).obj).IsSeparating := by
  let e := equivSmallModel.{v} C
  intro M N f g h
  apply isSeparating_yoneda f g
  rintro _ ⟨Y⟩ y
  let k := (yoneda C).map (e.unitIso.app Y).inv
  exact (cancel_epi k).mp (by
    simpa only [Category.assoc] using h _ ⟨e.functor.obj Y⟩ (k ≫ y))

/-- For an essentially small source, a small family of representable modules is a strong
generator of the module category. -/
theorem exists_small_strongGenerator_yoneda [EssentiallySmall.{v} C] :
    ∃ (P : ObjectProperty (ModCat.{v} C)) (_ : ObjectProperty.Small.{v} P),
      P.IsStrongGenerator ∧ P ≤ (yoneda C).essImage := by
  let e := equivSmallModel.{v} C
  let P := ObjectProperty.ofObj (e.inverse ⋙ yoneda C).obj
  have hsep := isSeparating_smallModel_yoneda (C := C)
  refine ⟨P, inferInstance, ObjectProperty.isStrongGenerator_iff.2 ⟨hsep, ?_⟩, ?_⟩
  · intro X Y i hi hsurj
    exact (hsep.isDetecting.isIso_iff_of_mono i).2 hsurj
  · rintro _ ⟨X⟩
    exact (yoneda C).obj_mem_essImage (e.inverse.obj X)

variable (C)

/-- *Representable modules are projective.* A morphism $`\operatorname{Hom}(-, X) \longrightarrow G`
is an element of $`G(X)` by Yoneda, and it lifts along an epimorphism $`F \longrightarrow G`, which
is surjective at {lean}`X`. -/
instance (X : C) : Projective ((yoneda C).obj X) where
  factors {E F} g π _ := by
    have := (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).preservesEpimorphisms_ι_of_isNormalMonoCategory
    have : Epi π.hom := (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).ι.map_epi π
    obtain ⟨s, hs⟩ := exists_comp_eq_preadditiveYoneda_obj_of_epi π.hom g.hom
    exact ⟨ObjectProperty.homMk s, ObjectProperty.hom_ext _ hs⟩

variable {C} in
/-- Over an essentially small preadditive category, a projective module is a retract of a
small coproduct of representable modules. -/
theorem exists_retract_coproduct_yoneda [EssentiallySmall.{v} C] (P : ModCat.{v} C) [Projective P] :
    ∃ (ι : Type v) (X : ι → C), Nonempty (Retract P (∐ fun i ↦ (yoneda C).obj (X i))) := by
  let e := equivSmallModel.{v} C
  let R := ObjectProperty.ofObj (e.inverse ⋙ yoneda C).obj
  have hR := isSeparating_smallModel_yoneda (C := C)
  let I := CostructuredArrow R.ι P
  have : ObjectProperty.Small.{v} R := by
    dsimp only [R]
    infer_instance
  have : LocallySmall.{v} (ModCat.{v} C) := inferInstance
  have : Small.{v} I := by
    dsimp only [I]
    infer_instance
  have : HasCoproducts.{v} (ModCat.{v} C) := ⟨fun _ ↦ inferInstance⟩
  have := hasCoproductsOfShape_of_small.{v} (ModCat.{v} C) I
  have := hR.epi_coproductFrom P
  let i := (equivShrink.{v} I).symm
  have h (j : Shrink.{v} I) : ∃ Y : C, (yoneda C).obj Y = (i j).left.obj := by
    obtain ⟨Y, hY⟩ := (ObjectProperty.ofObj_iff _ _).mp (i j).left.property
    exact ⟨e.inverse.obj Y, hY⟩
  choose X hX using h
  let p := (Sigma.mapIso (fun j ↦ eqToIso (hX j)) ≪≫
    Sigma.reindex i (R.coproductFromFamily P)).hom ≫ R.coproductFrom P
  obtain ⟨s, hs⟩ := Projective.factors (𝟙 P) p
  exact ⟨_, X, ⟨⟨s, p, hs⟩⟩⟩

end ModCat

section Linear

variable {D : Type*} [Category* D] [Preadditive D]

namespace ModCat

/-- *Additive functors into abelian groups out of an {lean}`R`-linear category are
{lean}`R`-linear*, with the structure {name}`AdditiveFunctor.sourceLinear` applied to {lean}`R`.
This is a scoped instance; use {lit}`open scoped TauCeti.ModCat` to get it. It is scoped because at
$`R = \mathbb{Z}` it competes with Mathlib's
{name (full := CategoryTheory.Linear.preadditiveIntLinear)}`preadditiveIntLinear`: the two actions
agree only propositionally ({name}`AdditiveFunctor.sourceLinear_smul_int`), not definitionally. Its
low priority makes {name (full := CategoryTheory.Linear.preadditiveIntLinear)}`preadditiveIntLinear`
win at $`\mathbb{Z}` when the scope is open. -/
scoped instance (priority := low) linear (R : Type*) [Ring R] [Linear R D] :
    Linear R (D ⥤+ AddCommGrpCat.{w}) :=
  AdditiveFunctor.sourceLinear R

end ModCat

open scoped TauCeti.ModCat in
/-- *`Mod D` is `R`-linear* when `D` is, once the scope `TauCeti.ModCat` is open: specialize
the scoped instance `ModCat.linear` to the source `Dᵒᵖ`. -/
example (R : Type*) [Ring R] [Linear R D] : Linear R (ModCat.{w} D) := inferInstance

open scoped TauCeti.ModCat in
/-- The Yoneda embedding $`X \mapsto \operatorname{Hom}(-, X)` of an {lean}`R`-linear category into
{lean}`ModCat D`, with its {lean}`R`-linear structure {name}`ModCat.linear`, is {lean}`R`-linear. -/
instance ModCat.yoneda_linear (R : Type*) [Ring R] [Linear R D] : (ModCat.yoneda D).Linear R where
  map_smul {X Y} f r := by
    ext Z (g : Z.unop ⟶ X)
    simp only [AdditiveFunctor.sourceLinear_smul_hom_app]
    -- The elements of `((ModCat.yoneda D).obj X).obj.obj Z` are the arrows `Z.unop ⟶ X` only after
    -- unfolding `ObjectProperty.lift`, so the evaluation lemmas `preadditiveYoneda_map_app_apply`
    -- and `preadditiveYoneda_obj_map_apply` do not match the goal (rewriting with them leaves a
    -- goal that is not type-correct at implicit transparency). After this unfolding Yoneda acts by
    -- composition, so both sides are composites in `D` and equal `r • (g ≫ f)`.
    change g ≫ (r • f) = (r • 𝟙 Z.unop) ≫ g ≫ f
    simp

end Linear

namespace ModCat

/-- The inclusion $`\operatorname{mod}(C) \longrightarrow \operatorname{Mod}(C)` of finitely
presented functors into all modules. It is fully faithful by
{name}`ObjectProperty.fullyFaithfulιOfLE`, and {name}`ObjectProperty.liftCompιOfLEIso` identifies
{lean}`modYoneda ⋙ ofFinitelyPresented C` with {lean}`ModCat.yoneda C`. -/
abbrev ofFinitelyPresented : (isFinitelyPresentedFunctor C).FullSubcategory ⥤ ModCat.{v} C :=
  ObjectProperty.ιOfLE (isFinitelyPresentedFunctor_le_additiveFunctor C)

end ModCat

end TauCeti
