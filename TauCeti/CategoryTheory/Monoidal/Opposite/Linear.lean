/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Opposite
public import TauCeti.CategoryTheory.Semisimple.Basic
public import TauCeti.CategoryTheory.Simple.Classes
import scripts.DocRoles

set_option doc.verso true

/-!
# The monoidal opposite of a linear monoidal category

The monoidal opposite {forward_lean}`Cᴹᵒᵖ` of a monoidal category $`C` has the same objects and
morphisms as $`C`, and the reversed tensor product
$`\operatorname{mop}(X) \otimes \operatorname{mop}(Y) = \operatorname{mop}(Y \otimes X)`. This file
transports the additive structure of $`C` to {forward_lean}`Cᴹᵒᵖ`: if $`C` is preadditive and
$`R`-linear, so is {forward_lean}`Cᴹᵒᵖ`, with
{forward_lean (ns := CategoryTheory.MonoidalOpposite)}`mop` and
{forward_lean (ns := CategoryTheory.MonoidalOpposite)}`unmop` linear on morphisms, and
{forward_lean (ns := CategoryTheory.MonoidalOpposite)}`MonoidalPreadditive` and
{forward_lean (ns := CategoryTheory.MonoidalOpposite)}`MonoidalLinear` pass to {forward_lean}`Cᴹᵒᵖ`
because whiskering in {forward_lean}`Cᴹᵒᵖ` is whiskering on the other side in $`C`. The
zero-morphism, preadditive and linear structures and their simp lemmas mirror Mathlib's instances on
the categorical opposite $`C^{\mathrm{op}}` in
{module}`Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms`,
{module}`Mathlib.CategoryTheory.Preadditive.Opposite` and
{module}`Mathlib.CategoryTheory.Linear.Basic`.

Since {name (full := CategoryTheory.mopFunctor)}`mopFunctor` $`C` from $`C` to {forward_lean}`Cᴹᵒᵖ`
is an equivalence, finite biproducts, abelianness, simple objects, finiteness of morphism spaces,
finite semisimplicity and finiteness of the simple classes pass from $`C` to {forward_lean}`Cᴹᵒᵖ`.
Together with the rigidity of {forward_lean}`Cᴹᵒᵖ`
({module -checked}`TauCeti.CategoryTheory.Monoidal.Opposite.Rigid`), the monoidal opposite of a
fusion category is a fusion category. This is what makes the Deligne product
$`C \boxtimes C^{\mathrm{mop}}` of a fusion category with its monoidal opposite available, through
the instances on
{name (scope := "TauCeti.CategoryTheory.Linear.DeligneProduct.Basic")}`TauCeti.DeligneProduct`: it
is the category acting on $`C` by $`(X \boxtimes Y) \odot Z = X \otimes Z \otimes Y`, in which the
canonical algebra of $`C` lives.

## Main declarations

* the instances {name (full := CategoryTheory.Limits.HasZeroMorphisms)}`HasZeroMorphisms` on
  {forward_lean}`Cᴹᵒᵖ`, {name (full := CategoryTheory.Preadditive)}`Preadditive` on
  {forward_lean}`Cᴹᵒᵖ`, {name (full := CategoryTheory.Linear)}`Linear` over $`R` on
  {forward_lean}`Cᴹᵒᵖ`, {name (full := CategoryTheory.MonoidalPreadditive)}`MonoidalPreadditive` on
  {forward_lean}`Cᴹᵒᵖ` and {name (full := CategoryTheory.MonoidalLinear)}`MonoidalLinear` over $`R`
  on {forward_lean}`Cᴹᵒᵖ`, with {forward (full := CategoryTheory.unmop_add)}`unmop_add`,
  {forward (full := CategoryTheory.unmop_smul)}`unmop_smul`,
  {forward (full := CategoryTheory.mop_add)}`mop_add`,
  {forward (full := CategoryTheory.mop_smul)}`mop_smul` and the bundled linear equivalence
  {forward (full := CategoryTheory.MonoidalOpposite.unmopLinearEquiv)}`MonoidalOpposite.unmopLinearEquiv`;
* the instances {name (full := CategoryTheory.Limits.HasFiniteBiproducts)}`HasFiniteBiproducts` on
  {forward_lean}`Cᴹᵒᵖ` and {name (full := CategoryTheory.Abelian)}`Abelian` on {forward_lean}`Cᴹᵒᵖ`;
* {forward (full := CategoryTheory.MonoidalOpposite.simple_mop_iff)}`MonoidalOpposite.simple_mop_iff`,
  with instances {name (full := CategoryTheory.Simple)}`Simple` of
  {name (full := CategoryTheory.MonoidalOpposite.mop)}`mop` $`X` and of the tensor unit
  {name (full := CategoryTheory.MonoidalCategory.tensorUnit)}`tensorUnit` of {forward_lean}`Cᴹᵒᵖ`;
* the instances {name}`TauCeti.IsFiniteSemisimpleCategory` on {forward_lean}`Cᴹᵒᵖ`, {name}`Finite`
  of {name}`TauCeti.SimpleClasses` of {forward_lean}`Cᴹᵒᵖ` and {name}`Module.Finite` over $`R` of
  $`X \longrightarrow Y` for $`X, Y` objects of {forward_lean}`Cᴹᵒᵖ`.

## References

* {cite "egno15"}[P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, _Tensor categories_], §2.1 and
  Example 7.9.14
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite

universe w v u

namespace CategoryTheory.MonoidalOpposite

variable {C : Type u} [Category.{v} C]

/-- The morphisms $`X \longrightarrow Y` of {lean}`Cᴹᵒᵖ` are the morphisms {lean}`unmop X ⟶ unmop Y`
of {lean}`C`, through {name}`Quiver.Hom.unmop` with inverse {name}`Quiver.Hom.mop`. -/
@[simps]
def homEquiv (X Y : Cᴹᵒᵖ) : (X ⟶ Y) ≃ (unmop X ⟶ unmop Y) where
  toFun f := f.unmop
  invFun f := f.mop
  left_inv _ := rfl
  right_inv _ := rfl

/-- The monoidal opposite of a category with zero morphisms has zero morphisms, the zero
morphisms of {lean}`C`. -/
instance hasZeroMorphisms [HasZeroMorphisms C] : HasZeroMorphisms Cᴹᵒᵖ where
  zero X Y := ⟨(0 : unmop X ⟶ unmop Y).mop⟩
  comp_zero f Z := Quiver.Hom.unmop_inj (HasZeroMorphisms.comp_zero f.unmop (unmop Z))
  zero_comp X _ _ f := Quiver.Hom.unmop_inj (HasZeroMorphisms.zero_comp (unmop X) f.unmop)

section Preadditive

variable [Preadditive C]

/-- The monoidal opposite of a preadditive category is preadditive, with the addition of
morphisms of {lean}`C`. -/
instance preadditive : Preadditive Cᴹᵒᵖ where
  homGroup X Y := fast_instance% Equiv.addCommGroup (homEquiv X Y)
  add_comp _ _ _ f f' g :=
    Quiver.Hom.unmop_inj (Preadditive.add_comp _ _ _ f.unmop f'.unmop g.unmop)
  comp_add _ _ _ f g g' :=
    Quiver.Hom.unmop_inj (Preadditive.comp_add _ _ _ f.unmop g.unmop g'.unmop)

/-- The two ways to obtain `HasZeroMorphisms Cᴹᵒᵖ` from `Preadditive C` agree. -/
example : (preadditive (C := C)).preadditiveHasZeroMorphisms =
    @hasZeroMorphisms C _ Preadditive.preadditiveHasZeroMorphisms := by
  with_reducible_and_instances rfl

/-- The functor {lean}`mopFunctor C : C ⥤ Cᴹᵒᵖ` is additive. -/
instance : (mopFunctor C).Additive where

/-- The functor {lean}`unmopFunctor C : Cᴹᵒᵖ ⥤ C` is additive. -/
instance : (unmopFunctor C).Additive where

end Preadditive

section Linear

variable (R : Type w) [Semiring R] [Preadditive C] [Linear R C]

/-- The monoidal opposite of an {lean}`R`-linear category is {lean}`R`-linear, with the scalar
multiplication of morphisms of {lean}`C`. -/
instance linear : Linear R Cᴹᵒᵖ where
  homModule X Y := AddEquiv.module R { homEquiv X Y with map_add' := fun _ _ ↦ rfl }
  smul_comp _ _ _ r f g := Quiver.Hom.unmop_inj (Linear.smul_comp _ _ _ r f.unmop g.unmop)
  comp_smul _ _ _ f r g := Quiver.Hom.unmop_inj (Linear.comp_smul _ _ _ f.unmop r g.unmop)

/-- The functor {lean}`mopFunctor C : C ⥤ Cᴹᵒᵖ` is {lean}`R`-linear. -/
instance : (mopFunctor C).Linear R where

/-- The functor {lean}`unmopFunctor C : Cᴹᵒᵖ ⥤ C` is {lean}`R`-linear. -/
instance : (unmopFunctor C).Linear R where

/-- {name}`unmop` is an {lean}`R`-linear equivalence between the morphisms $`X \longrightarrow Y` of
{lean}`Cᴹᵒᵖ` and the morphisms {lean}`unmop X ⟶ unmop Y` of {lean}`C`. -/
@[simps!]
def unmopLinearEquiv (X Y : Cᴹᵒᵖ) : (X ⟶ Y) ≃ₗ[R] (unmop X ⟶ unmop Y) :=
  { homEquiv X Y with
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

/-- Morphism spaces of {lean}`Cᴹᵒᵖ` are finite {lean}`R`-modules when those of {lean}`C` are. -/
instance {X Y : Cᴹᵒᵖ} [Module.Finite R (unmop X ⟶ unmop Y)] : Module.Finite R (X ⟶ Y) :=
  Module.Finite.equiv (unmopLinearEquiv R X Y).symm

end Linear

end CategoryTheory.MonoidalOpposite

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

section HasZeroMorphisms

variable [HasZeroMorphisms C]

@[simp]
theorem unmop_zero (X Y : Cᴹᵒᵖ) : (0 : X ⟶ Y).unmop = 0 :=
  (rfl)

@[simp]
theorem mop_zero (X Y : C) : (0 : X ⟶ Y).mop = 0 :=
  (rfl)

end HasZeroMorphisms

section Preadditive

variable [Preadditive C]

@[simp]
theorem unmop_add {X Y : Cᴹᵒᵖ} (f g : X ⟶ Y) : (f + g).unmop = f.unmop + g.unmop :=
  (rfl)

@[simp]
theorem unmop_neg {X Y : Cᴹᵒᵖ} (f : X ⟶ Y) : (-f).unmop = -f.unmop :=
  (rfl)

@[simp]
theorem unmop_sub {X Y : Cᴹᵒᵖ} (f g : X ⟶ Y) : (f - g).unmop = f.unmop - g.unmop :=
  (rfl)

@[simp]
theorem mop_add {X Y : C} (f g : X ⟶ Y) : (f + g).mop = f.mop + g.mop :=
  (rfl)

@[simp]
theorem mop_neg {X Y : C} (f : X ⟶ Y) : (-f).mop = -f.mop :=
  (rfl)

@[simp]
theorem mop_sub {X Y : C} (f g : X ⟶ Y) : (f - g).mop = f.mop - g.mop :=
  (rfl)

/-- {name}`unmop` commutes with finite sums of morphisms. -/
@[simp]
theorem unmop_sum {X Y : Cᴹᵒᵖ} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).unmop = ∑ i ∈ s, (f i).unmop :=
  (unmopFunctor C).map_sum f s

/-- {name}`mop` commutes with finite sums of morphisms. -/
@[simp]
theorem mop_sum {X Y : C} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).mop = ∑ i ∈ s, (f i).mop :=
  (mopFunctor C).map_sum f s

end Preadditive

section Linear

variable {R : Type w} [Semiring R] [Preadditive C] [Linear R C]

@[simp]
theorem unmop_smul {X Y : Cᴹᵒᵖ} (r : R) (f : X ⟶ Y) : (r • f).unmop = r • f.unmop :=
  (rfl)

@[simp]
theorem mop_smul {X Y : C} (r : R) (f : X ⟶ Y) : (r • f).mop = r • f.mop :=
  (rfl)

end Linear

end CategoryTheory

namespace CategoryTheory.MonoidalOpposite

variable {C : Type u} [Category.{v} C]

section Monoidal

variable [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]

/-- The monoidal opposite of a monoidal preadditive category is monoidal preadditive. -/
instance monoidalPreadditive : MonoidalPreadditive Cᴹᵒᵖ where
  whiskerLeft_zero := Quiver.Hom.unmop_inj (by simp)
  zero_whiskerRight := Quiver.Hom.unmop_inj (by simp)
  whiskerLeft_add := by intros; exact Quiver.Hom.unmop_inj (by simp)
  add_whiskerRight := by intros; exact Quiver.Hom.unmop_inj (by simp)

/-- The monoidal opposite of a monoidal {lean}`R`-linear category is monoidal {lean}`R`-linear. -/
instance monoidalLinear (R : Type w) [Semiring R] [Linear R C] [MonoidalLinear R C] :
    MonoidalLinear R Cᴹᵒᵖ where
  whiskerLeft_smul := by intros; exact Quiver.Hom.unmop_inj (by simp)
  smul_whiskerRight := by intros; exact Quiver.Hom.unmop_inj (by simp)

end Monoidal

section Equivalence

/-- The functor {lean}`mopFunctor C : C ⥤ Cᴹᵒᵖ` is an equivalence. -/
instance : (mopFunctor C).IsEquivalence :=
  (mopEquiv C).isEquivalence_functor

/-- The functor {lean}`unmopFunctor C : Cᴹᵒᵖ ⥤ C` is an equivalence. -/
instance : (unmopFunctor C).IsEquivalence :=
  (mopEquiv C).isEquivalence_inverse

/-- The monoidal opposite of a category with finite products has finite products. -/
instance [HasFiniteProducts C] : HasFiniteProducts Cᴹᵒᵖ :=
  ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence (unmopFunctor C)⟩

section HasZeroMorphisms

variable [HasZeroMorphisms C]

/-- An object of {lean}`Cᴹᵒᵖ` is simple exactly when the underlying object of {lean}`C` is. -/
theorem simple_mop_iff (X : C) : Simple (mop X) ↔ Simple X :=
  simple_obj_iff (mopFunctor C) X

/-- The monoidal opposite of a simple object is simple. -/
instance (X : C) [Simple X] : Simple (mop X) :=
  (simple_mop_iff X).2 inferInstance

/-- The unit of {lean}`Cᴹᵒᵖ` is simple when the unit of {lean}`C` is. -/
instance [MonoidalCategory C] [Simple (𝟙_ C)] : Simple (𝟙_ Cᴹᵒᵖ) :=
  inferInstanceAs (Simple (mop (𝟙_ C)))

/-- The monoidal opposite of a category with finitely many simple classes has finitely many
simple classes. -/
instance [Finite (TauCeti.SimpleClasses C)] : Finite (TauCeti.SimpleClasses Cᴹᵒᵖ) :=
  .of_equiv _ (TauCeti.SimpleClasses.equiv (mopEquiv C))

end HasZeroMorphisms

/-- The monoidal opposite of a category with finite biproducts has finite biproducts. -/
instance [Preadditive C] [HasFiniteBiproducts C] : HasFiniteBiproducts Cᴹᵒᵖ :=
  .of_hasFiniteProducts

end Equivalence

section Abelian

variable [Abelian C]

/-- The monoidal opposite of an abelian category is abelian. -/
noncomputable instance abelian : Abelian Cᴹᵒᵖ :=
  abelianOfEquivalence (unmopFunctor C)

/-- The monoidal opposite of a finite semisimple category is finite semisimple. -/
instance [TauCeti.IsFiniteSemisimpleCategory C] :
    TauCeti.IsFiniteSemisimpleCategory Cᴹᵒᵖ :=
  .of_equivalence (mopEquiv C)

end Abelian

end CategoryTheory.MonoidalOpposite
