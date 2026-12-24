/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Preadditive.SingleObj
public import TauCeti.CategoryTheory.SingleObj
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear structure on the one-object category of an algebra

A ring $`A` is a preadditive category {forward_lean (ns := CategoryTheory.SingleObj)}`SingleObj A`
with one object. When $`A` is an algebra over a commutative semiring $`R`, the scalar action of $`R`
on $`A` makes {forward_lean (ns := CategoryTheory.SingleObj)}`SingleObj A` an $`R`-linear category.
At $`R = \mathbb{Z}` this linear structure is definitionally Mathlib's
{name}`CategoryTheory.Linear.preadditiveIntLinear` with {name}`Ring.toIntAlgebra`, or with
{lean}`Algebra.id ℤ` when $`A = \mathbb{Z}`. The equivalence
{name}`CategoryTheory.SingleObj.mulOppositeEquiv` between
$`\mathrm{SingleObj}(A^{\mathrm{mop}})` and $`\mathrm{SingleObj}(A)^{\mathrm{op}}` is additive.

## Main results

* {forward}`CategoryTheory.SingleObj.linear`, of type
  {forward_lean (ns := CategoryTheory.SingleObj)}`CategoryTheory.Linear R (SingleObj A)`, an
  instance.
* The instances making the functor of {name}`CategoryTheory.SingleObj.mulOppositeEquiv`
  {name}`CategoryTheory.Functor.Additive` and {name}`CategoryTheory.Functor.Linear` over $`R`.
* The instances making {name}`MulEquiv.toSingleObjEquiv` of a ring isomorphism additive, and that of
  an $`R`-algebra isomorphism additive and $`R`-linear.
-/

public section

namespace CategoryTheory.SingleObj

/-- The ring of endomorphisms of the unique object of {lean}`SingleObj A` is canonically {lean}`A`.
-/
def toEndRingEquiv (A : Type*) [Ring A] : A ≃+* End (star A) where
  __ := toEnd A
  -- The hom groups of `SingleObj A` use addition in `A`, and `End` inherits that addition.
  map_add' _ _ := rfl

/-- A ring element is sent to the endomorphism with that element as its underlying arrow. -/
@[simp]
theorem toEndRingEquiv_apply (A : Type*) [Ring A] (a : A) : toEndRingEquiv A a = End.of a :=
  (rfl)

/-- The inverse ring equivalence takes the underlying arrow of an endomorphism. -/
@[simp]
theorem toEndRingEquiv_symm_apply (A : Type*) [Ring A] (f : End (star A)) :
    (toEndRingEquiv A).symm f = f.asHom :=
  (rfl)

variable (R A : Type*) [CommSemiring R] [Ring A] [Algebra R A]

/-- *{lean}`SingleObj A` is {lean}`R`-linear* for an {lean}`R`-algebra {lean}`A`, with the scalar
action on {lean}`A`. At $`R = \mathbb{Z}` it is definitionally
{name (full := CategoryTheory.Linear.preadditiveIntLinear)}`preadditiveIntLinear` with
{name}`Ring.toIntAlgebra`, or with {lean}`Algebra.id ℤ` when $`A = \mathbb{Z}`. -/
instance linear : Linear R (SingleObj A) where
  homModule _ _ := inferInstanceAs (Module R A)
  smul_comp _ _ _ r f g := Algebra.mul_smul_comm (A := A) r g f
  comp_smul _ _ _ f r g := Algebra.smul_mul_assoc (A := A) r g f

/-- At `R = ℤ`, with the canonical algebra `Ring.toIntAlgebra`, `linear ℤ A` is Mathlib's
`preadditiveIntLinear` up to reducible and instance unfolding, so the two instances do not form a
non-definitional diamond. -/
example : Linear.preadditiveIntLinear (C := SingleObj A) = linear ℤ A := by
  with_reducible_and_instances rfl

/-- The same holds for `A = ℤ` with the algebra `Algebra.id ℤ`. -/
example : Linear.preadditiveIntLinear (C := SingleObj ℤ) = @linear ℤ ℤ _ _ (Algebra.id ℤ) := by
  with_reducible_and_instances rfl

/-- The isomorphism
{lean}`SingleObj Aᵐᵒᵖ ≌ (SingleObj A)ᵒᵖ` is additive. -/
instance : (mulOppositeEquiv A).functor.Additive where
  map_add {_ _ f g} := by
    simp only [mulOppositeEquiv_functor_map]
    rfl

/-- The isomorphism {lean}`SingleObj Aᵐᵒᵖ ≌ (SingleObj A)ᵒᵖ` is {lean}`R`-linear. -/
instance : (mulOppositeEquiv A).functor.Linear R where
  map_smul {_ _} f r := by
    rw [mulOppositeEquiv_functor_map, mulOppositeEquiv_functor_map, ← Linear.op_smul]
    exact congrArg Quiver.Hom.op (MulOpposite.unop_smul r f)

variable {A} {B : Type*} [Ring B]

/-- The equivalence of one-object categories induced by a ring isomorphism is additive. -/
instance (e : A ≃+* B) : e.toMulEquiv.toSingleObjEquiv.functor.Additive where
  map_add {_ _ f g} := map_add e f g

variable [Algebra R B]

/-- The equivalence of one-object categories induced by an {lean}`R`-algebra isomorphism is
additive. The instance for ring isomorphisms does not apply here: {name}`AlgEquiv` extends
{name}`RingEquiv`, so {lean}`e.toRingEquiv.toMulEquiv` is indexed as {lean}`AlgEquiv.toMulEquiv e`.
-/
instance (e : A ≃ₐ[R] B) : e.toRingEquiv.toMulEquiv.toSingleObjEquiv.functor.Additive where
  map_add {_ _ f g} := map_add e f g

/-- The equivalence of one-object categories induced by an {lean}`R`-algebra isomorphism is
{lean}`R`-linear. -/
instance (e : A ≃ₐ[R] B) :
    e.toRingEquiv.toMulEquiv.toSingleObjEquiv.functor.Linear R where
  map_smul f r := map_smul e r f

end CategoryTheory.SingleObj
