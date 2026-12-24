/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Opposites
import scripts.DocRoles

set_option doc.verso true

/-!
# Involutive contravariant endofunctors

A contravariant endofunctor $`F : C^{\mathrm{op}} \to C` is _involutive_ when double dualization is
naturally isomorphic to the identity by an isomorphism satisfying the triangle identity
{forward}`CategoryTheory.Functor.IsInvolutiveDual`. This constrains the chosen isomorphism, not just
its existence: rescaling the linear double-dual isomorphism by a nonzero scalar $`c` with
$`c^2 \ne 1` breaks it. The linear dual on finite-dimensional vector spaces and finite dualization
of finite locally free Hopf algebras are the motivating examples.

Turning such an $`F` into an equivalence $`C^{\mathrm{op}} \simeq C` by
{name}`CategoryTheory.Functor.asEquivalence` loses the involutivity: the inverse produced there is
an abstract quasi-inverse, so no theorem identifies it with $`F` again.
{forward}`CategoryTheory.Functor.dualityEquivalence` instead takes the double-dual isomorphism as
input and returns an equivalence whose inverse is {name}`CategoryTheory.Functor.rightOp` of $`F`, so
both directions and both structural isomorphisms compute.

## Main declarations

* {forward}`CategoryTheory.Functor.comp_app_comp_map`: naturality of a double-dual map, in the form
  used to test symmetry of a form after restricting it along a morphism.
* {forward}`CategoryTheory.Functor.IsInvolutiveDual`: the triangle identity a double-dual
  isomorphism must satisfy, and
  {forward}`CategoryTheory.Functor.IsInvolutiveDual.hom_app_comp_map_hom_app`, the same identity for
  the double-dual isomorphism itself.
* {forward}`CategoryTheory.Functor.dualityEquivalence`: the anti-equivalence attached to an
  involutive contravariant endofunctor, together with the computations of its functor, inverse, unit
  and counit in both directions.
-/

public section

namespace CategoryTheory

open Opposite

universe v u

variable {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ C) (ev : 𝟭 C ≅ F.rightOp ⋙ F)

namespace Functor

/-- The triangle identity for a double-dual isomorphism {lean}`ev : 𝟭 C ≅ F.rightOp ⋙ F`: dualizing
{lean}`ev.inv` at $`X` and then applying {lean}`ev.inv` at the dual of $`X` is the identity. -/
abbrev IsInvolutiveDual : Prop :=
  ∀ X : C, F.map (ev.inv.app X).op ≫ ev.inv.app (F.obj (op X)) = 𝟙 (F.obj (op X))

variable {F} in
/-- Naturality of a double-dual map {lean}`η : 𝟭 C ⟶ F.rightOp ⋙ F`, tested on a morphism {lean}`φ`
into a dual and restricted along $`f : X \longrightarrow Y`:
$`F(\varphi) \circ \eta_Y \circ f = F(F(f) \circ \varphi) \circ \eta_X`. -/
@[reassoc]
theorem comp_app_comp_map (η : 𝟭 C ⟶ F.rightOp ⋙ F) {X Y Z : C} (f : X ⟶ Y)
    (φ : Z ⟶ F.obj (op Y)) :
    f ≫ η.app Y ≫ F.map φ.op = η.app X ≫ F.map (φ ≫ F.map f.op).op := by
  have := η.naturality f
  dsimp at this
  rw [reassoc_of% this, ← F.map_comp, ← op_comp]

variable (triangle : IsInvolutiveDual F ev)

/-- An involutive contravariant endofunctor is an anti-equivalence.

The inverse of the double-dual isomorphism {lean}`ev` plays the role of the counit, and the opposite
of that inverse plays the role of the unit, so unlike {name}`CategoryTheory.Functor.asEquivalence`
the inverse of the resulting equivalence is {lean}`F.rightOp`: dualizing back is the same operation
as dualizing.

The body is exposed so that {name (full := CategoryTheory.Equivalence.functor)}`functor` and
{name (full := CategoryTheory.Equivalence.inverse)}`inverse` reduce to {lean}`F` and
{lean}`F.rightOp` outside this file: the unit and counit computations below only typecheck after
that reduction. -/
@[expose, simps! functor inverse]
def dualityEquivalence : Cᵒᵖ ≌ C where
  functor := F
  inverse := F.rightOp
  -- `(𝟭 C).op` and `(F.rightOp ⋙ F).op` are `𝟭 Cᵒᵖ` and `F ⋙ F.rightOp` up to eta for
  -- `Opposite`, which is why `Functor.opId` is `Iso.refl`.
  unitIso := NatIso.op ev.symm
  counitIso := ev.symm
  functor_unitIso_comp X := triangle X.unop

/-- The unit of {name}`dualityEquivalence` is the opposite of the inverse double-dual isomorphism.
-/
@[simp]
theorem dualityEquivalence_unitIso_hom_app (X : Cᵒᵖ) :
    (dualityEquivalence F ev triangle).unitIso.hom.app X = (ev.inv.app X.unop).op :=
  (rfl)

/-- The counit of {name}`dualityEquivalence` is the inverse double-dual isomorphism. -/
@[simp]
theorem dualityEquivalence_counitIso_hom_app (X : C) :
    (dualityEquivalence F ev triangle).counitIso.hom.app X = ev.inv.app X :=
  (rfl)

/-- The inverse unit of {name}`dualityEquivalence` is the opposite of the double-dual isomorphism.
-/
@[simp]
theorem dualityEquivalence_unitIso_inv_app (X : Cᵒᵖ) :
    (dualityEquivalence F ev triangle).unitIso.inv.app X = (ev.hom.app X.unop).op :=
  (rfl)

/-- The inverse counit of {name}`dualityEquivalence` is the double-dual isomorphism. -/
@[simp]
theorem dualityEquivalence_counitIso_inv_app (X : C) :
    (dualityEquivalence F ev triangle).counitIso.inv.app X = ev.hom.app X :=
  (rfl)

variable {F ev} in
/-- The triangle identity in terms of the double-dual isomorphism itself rather than its inverse:
applying {lean}`ev` at the dual of {lean}`X` and then dualizing {lean}`ev` at {lean}`X` is the
identity. This is the triangle identity {name}`CategoryTheory.Equivalence.counitInv_functor_comp` of
{name}`CategoryTheory.Functor.dualityEquivalence`. -/
@[reassoc]
theorem IsInvolutiveDual.hom_app_comp_map_hom_app (h : IsInvolutiveDual F ev) (X : C) :
    ev.hom.app (F.obj (op X)) ≫ F.map (ev.hom.app X).op = 𝟙 (F.obj (op X)) :=
  (dualityEquivalence F ev h).counitInv_functor_comp (op X)

end Functor

end CategoryTheory
