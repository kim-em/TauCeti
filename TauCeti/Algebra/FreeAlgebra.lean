/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
import scripts.DocRoles

set_option doc.verso true

/-!
# Left induction on words in the free algebra

Every element of {name}`FreeAlgebra` $`R` $`X` is a linear combination of words, and every word is
built from $`1` by multiplying on the left by generators. Hence a property of elements that holds at
$`1` and is preserved by scalar multiplication, addition and left multiplication by a generator
holds everywhere ({forward}`FreeAlgebra.induction_ι_mul`). Compared with Mathlib's
{name}`FreeAlgebra.induction`, the multiplication step only has to handle a generator on the left.
This is the form needed for statements about an operator defined by its action on a generator times
an arbitrary element, such as a bilinear form $`B` determined by
$`B(\iota(x) \cdot y, z) = B(y, D(z))` for some operator $`D`.

This file also records that the constant term {name}`FreeAlgebra.algebraMapInv` vanishes on
generators and is unchanged by relabelling the generators, and that an algebra map composed with
{name}`FreeAlgebra.lift` $`R` $`f` is the lift of the composite ({forward}`FreeAlgebra.comp_lift`,
{forward}`FreeAlgebra.hom_map_lift`), as for free monoids: evaluating a noncommutative polynomial
and then applying an algebra map is evaluating it at the images.
-/

public section

namespace FreeAlgebra

variable {R X : Type*} [CommSemiring R]

/-- An induction principle for the free algebra by left multiplication with generators: a property
holding at $`1` and preserved by scalar multiplication, addition and left multiplication by any
$`\iota R x` holds for every element. -/
@[elab_as_elim]
theorem induction_ι_mul {motive : FreeAlgebra R X → Prop} (one : motive 1)
    (smul : ∀ (r : R) a, motive a → motive (r • a))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (ι_mul : ∀ x a, motive a → motive (ι R x * a)) (a : FreeAlgebra R X) : motive a := by
  -- Every element `a` maps elements satisfying the property, by left multiplication, to elements
  -- satisfying it; apply this to `1`.
  suffices h : ∀ b, motive b → motive (a * b) by simpa using h 1 one
  induction a using FreeAlgebra.induction with
  | grade0 r => exact fun b hb => by simpa [Algebra.smul_def] using smul r b hb
  | grade1 x => exact ι_mul x
  | mul a a' ha ha' => exact fun b hb => by simpa [mul_assoc] using ha _ (ha' b hb)
  | add a a' ha ha' => exact fun b hb => by simpa [add_mul] using add _ _ (ha b hb) (ha' b hb)

/-- The constant term of a generator is zero. -/
@[simp]
theorem algebraMapInv_ι (x : X) : algebraMapInv (ι R x) = 0 :=
  lift_ι_apply _ _

/-- Relabelling the generators along a map $`f : X \to Y` does not change the constant term. -/
@[simp]
theorem algebraMapInv_lift_ι_comp {Y : Type*} (f : X → Y) (x : FreeAlgebra R X) :
    algebraMapInv (lift R (ι R ∘ f) x) = algebraMapInv x :=
  DFunLike.congr_fun (show algebraMapInv.comp (lift R (ι R ∘ f)) = algebraMapInv by ext; simp) x

variable {A B : Type*} [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- An algebra map composed with the lift of {lean}`f` is the lift of the composite. -/
theorem comp_lift (g : A →ₐ[R] B) (f : X → A) : g.comp (lift R f) = lift R (g ∘ f) := by
  ext
  simp

/-- Applying an algebra map to the evaluation of {lean}`x` at {lean}`f` is evaluating {lean}`x` at
the composite. -/
theorem hom_map_lift (g : A →ₐ[R] B) (f : X → A) (x : FreeAlgebra R X) :
    g (lift R f x) = lift R (g ∘ f) x :=
  DFunLike.congr_fun (comp_lift g f) x

end FreeAlgebra
