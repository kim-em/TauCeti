/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Associator
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import TauCeti.CategoryTheory.GrothendieckGroup.Split
import scripts.DocRoles

set_option doc.verso true

/-!
# The tensor product makes split $`K_0` a ring

The split Grothendieck group {name}`TauCeti.SplitK0` $`C` of
{module}`TauCeti.CategoryTheory.GrothendieckGroup.Split` records the additive structure of a
category: $`[X \boxplus Y] = [X] + [Y]`. When $`C` also carries a monoidal structure whose tensor
product is additive in each factor ({name}`CategoryTheory.MonoidalPreadditive`), the tensor product
descends to a multiplication on {name (full := TauCeti.SplitK0)}`SplitK0` of $`C` and makes it a
ring, commutative as soon as $`C` is braided.

The tensor product bifunctor is additive in each variable, so the biadditivity of split $`K_0`,
{name}`TauCeti.SplitK0.map₂`, descends it to {forward}`TauCeti.SplitK0.mulHom`, a biadditive
multiplication with $`[X] \cdot [Y] = [X \otimes Y]`. Distributivity is then automatic, and the
remaining ring axioms are the associator, the unitors, and the braiding: each of them is an equality
of bundled additive maps, so it is checked on the classes of objects by
{name}`TauCeti.SplitK0.hom_ext`.

The multiplication is _not_ obtained by a second presentation: no new relation is imposed, and the
underlying additive group is unchanged. In particular a biproduct-additive invariant into a ring
becomes a ring homomorphism {forward}`TauCeti.SplitK0.liftRingHom` exactly when it sends the tensor
unit to $`1` and is multiplicative on the classes of objects, which is how character-style
invariants are recognized.

This is the ring structure the representation ring $`R(G)` of a finite group carries. Split $`K_0`
is the right home for it: the Grothendieck group of a semisimple category, such as the
finite-dimensional representations of a finite group over a field of characteristic zero, has no
relations beyond the biproduct ones, so the split group _is_ the representation ring there.
Producing that instantiation additionally needs the smallness of the representation category,
which is a separate matter and is not proved here; nothing below assumes semisimplicity.

## Main definitions

* {forward}`TauCeti.SplitK0.mulHom` (for $`C`): multiplication on split $`K_0`, as a biadditive map.
* {forward}`TauCeti.SplitK0.instRing` and {forward}`TauCeti.SplitK0.instCommRing`: the ring
  structure, commutative for a braided category.
* {forward}`TauCeti.SplitK0.liftRingHom`: the ring homomorphism induced by a multiplicative,
  unit-preserving biproduct-additive invariant.
* {forward}`TauCeti.SplitK0.mapRingHom`: the ring homomorphism induced by a monoidal additive
  functor.

## Main results

* {forward}`TauCeti.SplitK0.of_mul_of`: the computation rule $`[X] \cdot [Y] = [X \otimes Y]`, and
  {forward}`TauCeti.SplitK0.one_def`: the unit is the class of the tensor unit.
* {forward}`TauCeti.SplitK0.ringHom_ext`: two ring homomorphisms out of split $`K_0` agreeing on the
  classes of objects are equal.
* {forward}`TauCeti.SplitK0.mapRingHom_id` and {forward}`TauCeti.SplitK0.mapRingHom_comp`: the
  induced ring homomorphism is functorial.

## Implementation notes

{forward}`TauCeti.SplitK0.mulHom` is stated as a bundled additive map from
{name (full := TauCeti.SplitK0)}`SplitK0` of $`C` to the additive maps from
{name (full := TauCeti.SplitK0)}`SplitK0` of $`C` to itself rather than as a bare function, because
biadditivity is exactly what makes the ring axioms checkable on the classes of objects:
associativity, commutativity, and multiplicativity of an induced map are each an equality of bundled
maps, so {name}`TauCeti.SplitK0.hom_ext` reduces them to the classes of objects with no additive
bookkeeping left to do.

The {name}`Mul` and {name}`One` instances are installed before the {name}`Ring` instance so that the
axioms can be stated in the usual notation; the {name}`Ring` instance reuses them rather than
introducing new operations. Distributivity alone stages a private {name}`NonUnitalNonAssocRing`
structure, which is what makes Mathlib's bundled {name}`AddMonoidHom.mulLeft₃`,
{name}`AddMonoidHom.mulRight₃` and {name}`AddMonoidHom.mul` applicable to the remaining axioms. No
axiom witness is exported under a {name}`TauCeti.SplitK0` name: each is a field of the instance it
discharges, so the general lemmas {name}`mul_assoc`, {name}`one_mul`, ... are the only ones to use.

## References

* Charles A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Chapter II, Section 6,
  for the product on $`K_0` of a symmetric monoidal category.
* {module -checked}`Mathlib.Algebra.DirectSum.Ring`, whose bundled-multiplication proof pattern for
  the ring structure on a graded direct sum is the one followed here: the associativity proof below
  is the same {name}`AddMonoidHom.mulLeft₃` $`=` {name}`AddMonoidHom.mulRight₃` argument, the unit
  proofs the same {forward}`TauCeti.SplitK0.mulHom` applied to $`1` equals {name}`AddMonoidHom.id`
  and the {name (full := AddMonoidHom.flip)}`flip` of {forward}`TauCeti.SplitK0.mulHom` applied to
  $`1` equals {name}`AddMonoidHom.id` arguments, and {forward}`TauCeti.SplitK0.ringHom_ext` the same
  {name}`RingHom.toAddMonoidHom_injective` argument as
  {name (scope := "Mathlib.Algebra.DirectSum.Ring")}`DirectSum.ringHom_ext`, with the additive
  extensionality of the direct sum replaced by {name}`TauCeti.SplitK0.hom_ext`.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe w w' w'' v v' v'' u u' u''

namespace SplitK0

section Ring

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasBinaryBiproducts C] [EssentiallySmall.{w} C]

variable (C) in
/-- Multiplication on split $`K_0`, as a biadditive map: the map induced by the tensor product,
which is additive in each variable. -/
noncomputable def mulHom : SplitK0 C →+ SplitK0 C →+ SplitK0 C :=
  map₂ (curriedTensor C)

/-- Multiplication evaluates on classes of objects as the class of their tensor product. -/
private lemma mulHom_of_of (X Y : C) : mulHom C (of X) (of Y) = of (X ⊗ Y) :=
  map₂_of_of (curriedTensor C) X Y

/-- The multiplication on split $`K_0` induced by the tensor product. -/
noncomputable instance instMul : Mul (SplitK0 C) where
  mul a b := mulHom C a b

/-- The multiplication on split $`K_0` is {name}`TauCeti.SplitK0.mulHom`. -/
lemma mul_def (a b : SplitK0 C) : a * b = mulHom C a b := (rfl)

/-- The unit of split $`K_0` is the class of the tensor unit. -/
noncomputable instance instOne : One (SplitK0 C) where
  one := of (𝟙_ C)

omit [MonoidalPreadditive C] in
/-- The unit of split $`K_0` is the class of the tensor unit. -/
lemma one_def : (1 : SplitK0 C) = of (𝟙_ C) := (rfl)

/-- The computation rule for the product: the class of a tensor product is the product of the
classes. -/
@[simp]
theorem of_mul_of (X Y : C) : (of X : SplitK0 C) * of Y = of (X ⊗ Y) :=
  mulHom_of_of X Y

/-! ### The ring structure

Distributivity is additivity of {forward}`TauCeti.SplitK0.mulHom` in each variable; it already
stages a {name}`NonUnitalNonAssocRing` structure. The remaining axioms are then equalities of the
bundled maps {name}`AddMonoidHom.mulLeft₃`, {name}`AddMonoidHom.mulRight₃` and
{name}`AddMonoidHom.mul`, so {name}`TauCeti.SplitK0.hom_ext` reduces them to the classes of objects.
-/

/-- Split $`K_0` with the multiplication descended from the tensor product, before associativity and
the unit are available: each field is additivity of {name}`TauCeti.SplitK0.mulHom` in one of its two
variables. This staging structure is what makes Mathlib's bundled multiplications
{name}`AddMonoidHom.mulLeft₃`, {name}`AddMonoidHom.mulRight₃` and {name}`AddMonoidHom.mul`
applicable, so that the remaining ring axioms become equalities of additive maps. It is private, and
the {name}`Ring` instance below therefore repeats its four one-line field proofs rather than
extending it: the module system exposes the value of an instance, which a private declaration may
not enter. -/
@[reducible]
private noncomputable def nonUnitalNonAssocRing : NonUnitalNonAssocRing (SplitK0 C) where
  left_distrib a b c := map_add (mulHom C a) b c
  right_distrib a b c := by rw [mul_def, mul_def, mul_def, map_add, AddMonoidHom.add_apply]
  zero_mul a := by rw [mul_def, map_zero, AddMonoidHom.zero_apply]
  mul_zero a := map_zero (mulHom C a)

section Associativity

attribute [local instance] nonUnitalNonAssocRing

/-- Associativity of the tensor multiplication, as the equality of the two bundled triple products:
this is the associator of {lean}`C`, and {name}`TauCeti.SplitK0.hom_ext` reduces the equality to the
classes of objects. -/
private theorem mulLeft₃_eq_mulRight₃ :
    (AddMonoidHom.mulLeft₃ : SplitK0 C →+ _) = AddMonoidHom.mulRight₃ := by
  refine hom_ext fun X => hom_ext fun Y => hom_ext fun Z => ?_
  simp only [AddMonoidHom.mulLeft₃_apply, AddMonoidHom.mulRight₃_apply, of_mul_of]
  exact of_congr (α_ X Y Z)

end Associativity

/-- The tensor product makes the split Grothendieck group of a monoidal additive category a ring,
with $`[X] \cdot [Y] = [X \otimes Y]` and unit the class of the tensor unit: associativity is the
associator of {lean}`C`, and the unit laws are its unitors. -/
noncomputable instance instRing : Ring (SplitK0 C) where
  __ := (inferInstance : AddCommGroup (SplitK0 C))
  left_distrib a b c := map_add (mulHom C a) b c
  right_distrib a b c := by rw [mul_def, mul_def, mul_def, map_add, AddMonoidHom.add_apply]
  zero_mul a := by rw [mul_def, map_zero, AddMonoidHom.zero_apply]
  mul_zero a := map_zero (mulHom C a)
  mul_assoc a b c := by
    simpa only [AddMonoidHom.mulLeft₃_apply, AddMonoidHom.mulRight₃_apply] using
      DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun mulLeft₃_eq_mulRight₃ a) b) c
  one_mul a := by
    suffices h : mulHom C 1 = AddMonoidHom.id (SplitK0 C) by
      rw [mul_def, h, AddMonoidHom.id_apply]
    refine hom_ext fun X => ?_
    rw [one_def, mulHom_of_of, AddMonoidHom.id_apply]
    exact of_congr (λ_ X)
  mul_one a := by
    suffices h : (mulHom C).flip 1 = AddMonoidHom.id (SplitK0 C) by
      rw [mul_def, ← AddMonoidHom.flip_apply, h, AddMonoidHom.id_apply]
    refine hom_ext fun X => ?_
    rw [AddMonoidHom.flip_apply, one_def, mulHom_of_of, AddMonoidHom.id_apply]
    exact of_congr (ρ_ X)

/-- Two ring homomorphisms out of split $`K_0` agreeing on the classes of objects are equal. -/
@[ext]
theorem ringHom_ext {R : Type*} [NonAssocSemiring R] {f g : SplitK0 C →+* R}
    (h : ∀ X : C, f (of X) = g (of X)) : f = g :=
  RingHom.toAddMonoidHom_injective (hom_ext h)

section Lift

variable {R : Type*} [NonAssocRing R] (a : AdditiveInvariant C R) (hone : a.obj (𝟙_ C) = 1)
  (hmul : ∀ X Y : C, a.obj (X ⊗ Y) = a.obj X * a.obj Y)

/-- The ring homomorphism out of split $`K_0` induced by a biproduct-additive invariant which sends
the tensor unit to $`1` and is multiplicative on tensor products. With
{name}`TauCeti.SplitK0.ringHom_ext` for uniqueness, this is the universal property of split $`K_0`
as a ring: it is what promotes a multiplicative invariant, such as a character, to a ring
homomorphism. The target is a ring rather than a semiring because a
{name}`TauCeti.SplitK0.AdditiveInvariant` takes values in an additive _group_. -/
noncomputable def liftRingHom : SplitK0 C →+* R where
  toFun := lift a
  __ := lift a
  map_one' := by
    rw [one_def, lift_of]
    exact hone
  map_mul' := by
    rw [AddMonoidHom.map_mul_iff]
    refine hom_ext fun X => hom_ext fun Y => ?_
    simp only [AddMonoidHom.compr₂_apply, AddMonoidHom.mul_apply, AddMonoidHom.compl₂_apply,
      AddMonoidHom.comp_apply, of_mul_of, lift_of]
    exact hmul X Y

/-- The induced ring homomorphism takes the class of an object to the value of the invariant. -/
@[simp]
lemma liftRingHom_of (X : C) : liftRingHom a hone hmul (of X) = a.obj X :=
  lift_of a X

/-- The additive homomorphism underlying {name}`TauCeti.SplitK0.liftRingHom` is the additive lift of
the invariant. -/
@[simp]
lemma liftRingHom_toAddMonoidHom :
    ((liftRingHom a hone hmul : SplitK0 C →+* R) : SplitK0 C →+ R) = lift a :=
  (rfl)

end Lift

end Ring

section CommRing

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [HasBinaryBiproducts C] [EssentiallySmall.{w} C]

/-- For a braided monoidal additive category the ring structure on split $`K_0` is commutative:
$`[X] \cdot [Y] = [X \otimes Y] = [Y \otimes X] = [Y] \cdot [X]` by the braiding of {lean}`C`. -/
noncomputable instance instCommRing : CommRing (SplitK0 C) where
  __ := instRing
  mul_comm a b := by
    suffices h : (AddMonoidHom.mul : SplitK0 C →+ SplitK0 C →+ SplitK0 C) = AddMonoidHom.mul.flip by
      simpa only [AddMonoidHom.flip_apply, AddMonoidHom.mul_apply] using
        DFunLike.congr_fun (DFunLike.congr_fun h a) b
    refine hom_ext fun X => hom_ext fun Y => ?_
    rw [AddMonoidHom.flip_apply, AddMonoidHom.mul_apply, AddMonoidHom.mul_apply, of_mul_of,
      of_mul_of]
    exact of_congr (β_ X Y)

end CommRing

section Functoriality

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasBinaryBiproducts C] [EssentiallySmall.{w} C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [MonoidalCategory D]
  [MonoidalPreadditive D] [HasBinaryBiproducts D] [EssentiallySmall.{w'} D]

/-- The ring homomorphism of split Grothendieck groups induced by a monoidal additive functor: the
functorial additive map {name}`TauCeti.SplitK0.map`, which the comparison isomorphisms of {lean}`F`
make unit-preserving and multiplicative on tensor products. -/
noncomputable def mapRingHom (F : C ⥤ D) [F.Additive] [F.Monoidal] :
    SplitK0 C →+* SplitK0 D where
  toFun := map F
  __ := map F
  map_one' := by
    simp only [one_def, map_of]
    exact of_congr (Functor.Monoidal.εIso F).symm
  map_mul' := by
    rw [AddMonoidHom.map_mul_iff]
    refine hom_ext fun X => hom_ext fun Y => ?_
    simp only [AddMonoidHom.compr₂_apply, AddMonoidHom.mul_apply, AddMonoidHom.compl₂_apply,
      AddMonoidHom.comp_apply, of_mul_of, map_of]
    exact of_congr (Functor.Monoidal.μIso F X Y).symm

/-- The additive homomorphism underlying {name}`TauCeti.SplitK0.mapRingHom` is the functorial map.
-/
@[simp]
lemma mapRingHom_toAddMonoidHom (F : C ⥤ D) [F.Additive] [F.Monoidal] :
    ((mapRingHom F : SplitK0 C →+* SplitK0 D) : SplitK0 C →+ SplitK0 D) = map F :=
  (rfl)

/-- The induced ring homomorphism takes the class of an object to the class of its image. -/
@[simp]
lemma mapRingHom_of (F : C ⥤ D) [F.Additive] [F.Monoidal] (X : C) :
    mapRingHom F (of X : SplitK0 C) = of (F.obj X) := by
  rw [← AddMonoidHom.coe_ofClass, mapRingHom_toAddMonoidHom, map_of]

/-- {name}`TauCeti.SplitK0.mapRingHom` sends the identity functor to the identity ring homomorphism.
-/
@[simp]
lemma mapRingHom_id : mapRingHom (𝟭 C) = RingHom.id (SplitK0 C) :=
  ringHom_ext fun X => by rw [mapRingHom_of, RingHom.id_apply, Functor.id_obj]

/-- {name}`TauCeti.SplitK0.mapRingHom` sends a composite of monoidal additive functors to the
composite ring homomorphism. -/
@[simp]
lemma mapRingHom_comp {E : Type u''} [Category.{v''} E] [Preadditive E] [MonoidalCategory E]
    [MonoidalPreadditive E] [HasBinaryBiproducts E] [EssentiallySmall.{w''} E] (F : C ⥤ D)
    (G : D ⥤ E) [F.Additive] [G.Additive] [F.Monoidal] [G.Monoidal] :
    mapRingHom (F ⋙ G) = (mapRingHom G).comp (mapRingHom F) :=
  ringHom_ext fun X => by
    rw [mapRingHom_of, RingHom.coe_comp, Function.comp_apply, mapRingHom_of, mapRingHom_of,
      Functor.comp_obj]

/-- Objectwise isomorphic monoidal additive functors induce the same ring homomorphism; in
particular naturally isomorphic ones do. -/
lemma mapRingHom_congr {F G : C ⥤ D} [F.Additive] [G.Additive] [F.Monoidal] [G.Monoidal]
    (h : ∀ X : C, Nonempty (F.obj X ≅ G.obj X)) : mapRingHom F = mapRingHom G :=
  ringHom_ext fun X => by rw [mapRingHom_of, mapRingHom_of, of_congr (h X).some]

end Functoriality

end SplitK0

end TauCeti
