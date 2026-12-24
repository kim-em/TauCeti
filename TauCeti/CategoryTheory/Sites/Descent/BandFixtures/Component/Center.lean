/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.CategoryTheory.Center.Basic
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.SingleObj
public import TauCeti.CategoryTheory.Center.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The centre of a disjoint union of copies of a one-object groupoid

Let $`G` be a commutative group and $`I` a type. The groupoid
{forward_lean (ns := CategoryTheory.Pseudofunctor.BandFixtures)}`Discrete I × SingleObj G` is a
disjoint union, indexed by $`I`, of copies of the one-object groupoid of $`G`. A profile
$`a : I \to G` gives the central endomorphism of its identity functor acting by $`a(i)` on the
object $`(i, \star)`
({forward (full := CategoryTheory.Pseudofunctor.BandFixtures.componentCenter)}`BandFixtures.componentCenter`);
it is a unit of the categorical centre, with inverse the pointwise inverse profile
({forward (full := CategoryTheory.Pseudofunctor.BandFixtures.componentCenterUnit)}`BandFixtures.componentCenterUnit`),
and every centre unit arises from a unique profile: the units of the centre are the profiles
({forward (full := CategoryTheory.Pseudofunctor.BandFixtures.componentCenterEquiv)}`BandFixtures.componentCenterEquiv`).
For a single copy, a coefficient $`g` is the central endomorphism of
{forward_lean (ns := CategoryTheory.Pseudofunctor.BandFixtures)}`SingleObj G` acting by $`g`
({forward (full := CategoryTheory.Pseudofunctor.BandFixtures.singleCenter)}`BandFixtures.singleCenter`),
a unit of the centre with inverse $`g^{-1}`
({forward (full := CategoryTheory.Pseudofunctor.BandFixtures.singleCenterUnit)}`BandFixtures.singleCenterUnit`).

These are the fibres of the constant pseudofunctors used to test central sections of gerbes: for
{forward_lean}`I = Bool` the profile $`(1, 2)` of $`C_3` acts differently on the two components, so
no single coefficient represents it.

## Main definitions

In the namespace CategoryTheory.Pseudofunctor.BandFixtures:

* {forward (full := CategoryTheory.Pseudofunctor.BandFixtures.singleCenter)}`singleCenter` $`g`,
  {forward (full := CategoryTheory.Pseudofunctor.BandFixtures.singleCenterUnit)}`singleCenterUnit`
  $`g`: a coefficient as a central endomorphism and a central unit of
  {forward_lean (ns := CategoryTheory.Pseudofunctor.BandFixtures)}`SingleObj G`.
* {forward (full := CategoryTheory.Pseudofunctor.BandFixtures.componentCenter)}`componentCenter`
  $`a`: the central endomorphism with component $`(\mathbb{1}, a(i))` at $`(i, \star)`.
* {forward (full := CategoryTheory.Pseudofunctor.BandFixtures.componentCenterUnit)}`componentCenterUnit`
  $`a`: the corresponding unit of the centre.
* {forward (full := CategoryTheory.Pseudofunctor.BandFixtures.componentCenterEquiv)}`componentCenterEquiv`
  $`I` $`G`: the multiplicative isomorphism
  $`(I \to G) \simeq_{*} \operatorname{CatCenter}(\operatorname{Discrete} I \times \operatorname{SingleObj} G)^\times`.

## References

* [The Stacks Project, Definition 8.11.1 (06NZ)](https://stacks.math.columbia.edu/tag/06NZ)
* [The Stacks Project, Lemma 8.11.8 (0CJY)](https://stacks.math.columbia.edu/tag/0CJY)
-/

public section

universe u v

open CategoryTheory

namespace CategoryTheory.Pseudofunctor.BandFixtures

variable {I : Type u} {G : Type v}

section CommMonoid

variable [CommMonoid G]

-- Exposed so that central sections of one-object diagrams can be compared with it by unfolding
-- `MonCat.toCat`.
/-- A coefficient {lean}`g` of a commutative monoid {lean}`G` as a natural endomorphism of the
identity functor of {lean}`SingleObj G`. It is natural because {lean}`G` is commutative. -/
@[expose] def singleCenter (g : G) : CatCenter (SingleObj G) :=
  .of
    { app _ := (g : SingleObj.star G ⟶ SingleObj.star G)
      naturality _ _ f := mul_comm g f }

@[simp]
theorem singleCenter_app (g : G) (x : SingleObj G) :
    (singleCenter g).app x = (g : SingleObj.star G ⟶ SingleObj.star G) :=
  (rfl)

@[simp]
theorem singleCenter_mul (g h : G) : singleCenter (g * h) = singleCenter g * singleCenter h :=
  CatCenter.ext _ _ fun _ ↦ rfl

@[simp]
theorem singleCenter_one : singleCenter (1 : G) = 1 :=
  CatCenter.ext _ _ fun _ ↦ rfl

/-- The *centre of a profile* $`a : I \to G`: the natural endomorphism of the identity of
{lean}`Discrete I × SingleObj G` with component $`(\mathbb{1}, a(i))` at an object over the label
$`i`. It is natural because {lean}`G` is commutative. -/
def componentCenter (a : I → G) : CatCenter (Discrete I × SingleObj G) :=
  .of
    { app x := (𝟙 x.1, (a x.1.as : SingleObj.star G ⟶ SingleObj.star G))
      naturality x y f := by
        obtain ⟨⟨i⟩, ⟨⟩⟩ := x
        obtain ⟨⟨j⟩, ⟨⟩⟩ := y
        obtain rfl : i = j := Discrete.eq_of_hom f.1
        refine Prod.hom_ext (Subsingleton.elim _ _) ?_
        simp only [Functor.id_obj, Functor.id_map, prod_comp, SingleObj.comp_as_mul]
        exact mul_comm _ _ }

/-- The component of the centre of a profile at an object over the label $`i` is
$`(\mathbb{1}, a(i))`. -/
theorem componentCenter_app (a : I → G) (x : Discrete I × SingleObj G) :
    (componentCenter a).app x = (𝟙 x.1, (a x.1.as : SingleObj.star G ⟶ SingleObj.star G)) :=
  (rfl)

/-- The group component of the centre of a profile at an object over $`i` is $`a(i)`. -/
@[simp]
theorem componentCenter_app_snd (a : I → G) (x : Discrete I × SingleObj G) :
    ((componentCenter a).app x).2 = (a x.1.as : SingleObj.star G ⟶ SingleObj.star G) :=
  (rfl)

/-- The centre of the pointwise product of profiles is the product of their centres. -/
@[simp]
theorem componentCenter_mul (a b : I → G) :
    componentCenter (a * b) = componentCenter a * componentCenter b :=
  CatCenter.ext_prod_singleObj fun x ↦ by
    simp [CatCenter.mul_app', SingleObj.comp_as_mul]

/-- The centre of the trivial profile is the identity. -/
@[simp]
theorem componentCenter_one : componentCenter (1 : I → G) = 1 :=
  CatCenter.ext_prod_singleObj fun _ ↦ by
    simp [CatCenter.app_one, SingleObj.id_as_one]

end CommMonoid

section CommGroup

variable [CommGroup G]

-- Exposed for the same reason as `singleCenter`.
/-- A coefficient {lean}`g` of a commutative group {lean}`G` as a unit of the categorical centre of
{lean}`SingleObj G`, with inverse coefficient $`g^{-1}`. -/
@[expose] def singleCenterUnit (g : G) : (CatCenter (SingleObj G))ˣ :=
  MonoidHom.toHomUnits
    { toFun := singleCenter, map_one' := singleCenter_one, map_mul' := singleCenter_mul } g

@[simp]
theorem val_singleCenterUnit (g : G) : (singleCenterUnit g).val = singleCenter g :=
  (rfl)

/-- The inverse of the central unit of {lean}`g` is the central endomorphism of $`g^{-1}`. -/
theorem val_inv_singleCenterUnit (g : G) : (singleCenterUnit g)⁻¹.val = singleCenter g⁻¹ :=
  (rfl)

/-- The inverse of the central unit of {lean}`g` is the central unit of $`g^{-1}`. -/
@[simp]
theorem singleCenterUnit_inv (g : G) : (singleCenterUnit g)⁻¹ = singleCenterUnit g⁻¹ :=
  Units.ext (val_inv_singleCenterUnit g)

@[simp]
theorem singleCenterUnit_mul (g h : G) :
    singleCenterUnit (g * h) = singleCenterUnit g * singleCenterUnit h :=
  Units.ext (singleCenter_mul g h)

@[simp]
theorem singleCenterUnit_one : singleCenterUnit (1 : G) = 1 :=
  Units.ext singleCenter_one

/-- The *centre unit of a profile* {lean}`a`, with inverse the centre of the pointwise inverse
profile. -/
def componentCenterUnit (a : I → G) : (CatCenter (Discrete I × SingleObj G))ˣ :=
  MonoidHom.toHomUnits
    { toFun := componentCenter, map_one' := componentCenter_one, map_mul' := componentCenter_mul } a

@[simp]
theorem val_componentCenterUnit (a : I → G) : (componentCenterUnit a).val = componentCenter a :=
  (rfl)

theorem val_inv_componentCenterUnit (a : I → G) :
    (componentCenterUnit a)⁻¹.val = componentCenter a⁻¹ :=
  (rfl)

/-- The inverse of the centre unit of a profile is the centre unit of the inverse profile. -/
@[simp]
theorem componentCenterUnit_inv (a : I → G) :
    (componentCenterUnit a)⁻¹ = componentCenterUnit a⁻¹ :=
  Units.ext (val_inv_componentCenterUnit a)

/-- The centre unit of the pointwise product of profiles is the product of their centre units. -/
@[simp]
theorem componentCenterUnit_mul (a b : I → G) :
    componentCenterUnit (a * b) = componentCenterUnit a * componentCenterUnit b :=
  Units.ext (componentCenter_mul a b)

/-- The centre unit of the trivial profile is the identity. -/
@[simp]
theorem componentCenterUnit_one : componentCenterUnit (1 : I → G) = 1 :=
  Units.ext componentCenter_one

variable (I G) in
/-- *The centre units of {lean}`Discrete I × SingleObj G` are the profiles* $`I \to G`, for a
commutative group {lean}`G`. The inverse reads the group component of a centre unit at each object
$`(i, \star)`. -/
def componentCenterEquiv : (I → G) ≃* (CatCenter (Discrete I × SingleObj G))ˣ where
  toFun := componentCenterUnit
  invFun z i := (z.val.app (⟨i⟩, SingleObj.star G)).2
  left_inv _ := rfl
  right_inv _ := Units.ext <| CatCenter.ext_prod_singleObj fun ⟨⟨_⟩, ⟨⟩⟩ ↦ rfl
  map_mul' := componentCenterUnit_mul

@[simp]
theorem componentCenterEquiv_apply (a : I → G) :
    componentCenterEquiv I G a = componentCenterUnit a :=
  (rfl)

/-- The inverse of {name}`componentCenterEquiv` reads the group component at $`(i, \star)`. -/
@[simp]
theorem componentCenterEquiv_symm_apply (z : (CatCenter (Discrete I × SingleObj G))ˣ) (i : I) :
    (componentCenterEquiv I G).symm z i = (z.val.app (⟨i⟩, SingleObj.star G)).2 :=
  (rfl)

end CommGroup

end CategoryTheory.Pseudofunctor.BandFixtures
