/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import TauCeti.CategoryTheory.Limits.Shapes.FunctorToTypes
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of corepresentable functors

For a family of functors $`F(i)` from $`C` to $`\operatorname{Type} w` indexed by a type $`I`, the
functor {name (full := CategoryTheory.FunctorToTypes.pi)}`FunctorToTypes.pi` applied to $`F` sends
an object $`A` to the type $`\forall i,\ F(i)(A)` of tuples of values. If each $`F(i)` is
corepresented by $`X(i)`, then a tuple of values on $`A` is a tuple of morphisms
$`X i \longrightarrow A`. A colimit cofan of the family $`X` therefore corepresents
{name (full := CategoryTheory.FunctorToTypes.pi)}`FunctorToTypes.pi` applied to $`F`. The coproduct
$`\coprod X` is the special case of the coproduct cofan. For a constant family,
{name (full := CategoryTheory.FunctorToTypes.pi)}`FunctorToTypes.pi` is the functor of $`I`-indexed
tuples of values of one functor.

## Main results

* {forward}`CategoryTheory.Functor.CorepresentableBy.cofan`: if each $`F(i)` is corepresented by
  $`X(i)` and $`c` is a colimit cofan of $`X`, then
  {name (full := CategoryTheory.FunctorToTypes.pi)}`FunctorToTypes.pi` applied to $`F` is
  corepresented by {name (full := CategoryTheory.Limits.Cocone.pt)}`Cocone.pt` of $`c`.
* {forward}`CategoryTheory.Functor.CorepresentableBy.cofan_homEquiv_apply`: the $`i`-th entry of the
  tuple of a morphism $`f` from {name (full := CategoryTheory.Limits.Cocone.pt)}`Cocone.pt` of $`c`
  to $`A` is the value of $`F(i)` classified by the composite of
  {name (full := CategoryTheory.Limits.Cofan.inj)}`Cofan.inj` of $`c` at $`i` with $`f`.
* {forward}`CategoryTheory.Functor.CorepresentableBy.cofan_homEquiv_symm_apply`: the inverse is the
  morphism out of {name (full := CategoryTheory.Limits.Cocone.pt)}`Cocone.pt` of $`c`
  induced by the morphisms that classify the entries.
* {forward}`CategoryTheory.Functor.CorepresentableBy.coproduct`: the corollary for the coproduct
  $`\coprod X`, with the lemmas
  {forward (full := CategoryTheory.Functor.CorepresentableBy.coproduct_homEquiv_apply)}`coproduct_homEquiv_apply`
  and
  {forward (full := CategoryTheory.Functor.CorepresentableBy.coproduct_homEquiv_symm_apply)}`coproduct_homEquiv_symm_apply`.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w w' v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {I : Type w'}

namespace Functor.CorepresentableBy

variable {F : I → C ⥤ Type w} {X : I → C} (e : ∀ i, (F i).CorepresentableBy (X i))
  (c : Cofan X) (hc : IsColimit c)

/-- If each $`F(i)` is corepresented by $`X(i)` and {lean}`c` is a colimit cofan of {lean}`X`, then
the functor of tuples of values of the $`F(i)` is corepresented by the point of {lean}`c`. -/
def cofan : (FunctorToTypes.pi F).CorepresentableBy c.pt where
  homEquiv {A} :=
    { toFun f i := (e i).homEquiv (c.inj i ≫ f)
      invFun x := Cofan.IsColimit.desc hc fun i => (e i).homEquiv.symm (x i)
      left_inv f := Cofan.IsColimit.hom_ext hc _ _ fun i => by simp
      right_inv x := funext fun i => by simp }
  -- The tuple `FunctorToTypes.pi F` maps entrywise, and Lean unfolds this definitionally.
  homEquiv_comp g f := funext fun i =>
    (congrArg (e i).homEquiv (Category.assoc _ _ _).symm).trans
      ((e i).homEquiv_comp g (c.inj i ≫ f))

/-- The $`i`-th entry of the tuple of a morphism {lean}`f : c.pt ⟶ A` is the value of $`F(i)` that
{lean}`f` composed with the $`i`-th injection of {lean}`c` classifies. -/
@[simp]
theorem cofan_homEquiv_apply {A : C} (f : c.pt ⟶ A) :
    (cofan e c hc).homEquiv f = fun i => (e i).homEquiv (c.inj i ≫ f) :=
  (rfl)

/-- The inverse of the classifying bijection of {lean}`cofan e c hc` is the morphism out of
{lean}`c.pt` that classifies each entry of the tuple. -/
@[simp]
theorem cofan_homEquiv_symm_apply {A : C} (x : ∀ i, (F i).obj A) :
    (cofan e c hc).homEquiv.symm x =
      Cofan.IsColimit.desc hc fun i => (e i).homEquiv.symm (x i) :=
  (rfl)

/-- If each $`F(i)` is corepresented by $`X(i)` and {lean}`∐ X` exists, then the functor of tuples
of values of the $`F(i)` is corepresented by {lean}`∐ X`. -/
noncomputable def coproduct [HasCoproduct X] : (FunctorToTypes.pi F).CorepresentableBy (∐ X) :=
  cofan e _ (coproductIsCoproduct X)

/-- The $`i`-th entry of the tuple of a morphism {lean}`f : ∐ X ⟶ A` is the value of $`F(i)` that
{lean}`Sigma.ι X` at $`i` composed with {lean}`f` classifies. -/
@[simp]
theorem coproduct_homEquiv_apply [HasCoproduct X] {A : C} (f : ∐ X ⟶ A) :
    (coproduct e).homEquiv f = fun i => (e i).homEquiv (Sigma.ι X i ≫ f) :=
  (rfl)

/-- The inverse of the classifying bijection of {lean}`coproduct e` is the morphism out of
{lean}`∐ X` that classifies each entry of the tuple. -/
@[simp]
theorem coproduct_homEquiv_symm_apply [HasCoproduct X] {A : C} (x : ∀ i, (F i).obj A) :
    (coproduct e).homEquiv.symm x = Sigma.desc fun i => (e i).homEquiv.symm (x i) := by
  apply Sigma.hom_ext
  intro i
  rw [Sigma.ι_comp_desc]
  -- `coproduct e` is `cofan e c _` for the cofan `c = Cofan.mk _ (Sigma.ι X)`. By definition its
  -- injection `c.inj i` is `Sigma.ι X i`, and the inverse of the bijection of `cofan` is
  -- `Cofan.IsColimit.desc`. So the goal is the factorization of the `i`-th injection.
  exact Cofan.IsColimit.fac (coproductIsCoproduct X) _ i

end Functor.CorepresentableBy

end CategoryTheory
