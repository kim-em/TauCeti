/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.SingleObj
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import scripts.DocRoles

set_option doc.verso true

/-!
# Constant pseudofunctors with one-object fibres

For a category $`C` and a monoid $`M`, {forward}`TauCeti.constSingleObj` of $`C` and $`M` is the
constant pseudofunctor from {name}`CategoryTheory.LocallyDiscrete` $`C^{\mathrm{op}}` to
{name}`CategoryTheory.Cat` with fibre the one-object category {name}`CategoryTheory.SingleObj` $`M`
and identities as pullbacks. A monoid homomorphism
$`\varphi \colon M \to N` induces the strong transformation
$`\operatorname{constSingleObjMap}(C, \varphi) : \operatorname{constSingleObj}(C, M) \to \operatorname{constSingleObj}(C, N)`,
whose components are the functor obtained by applying {name}`CategoryTheory.SingleObj.mapHom`
$`M` $`N` to $`\varphi` ({forward}`TauCeti.constSingleObjMap_app`): they send the unique object to
the unique object ({forward}`TauCeti.constSingleObjMap_app_obj`) and a morphism $`m` to $`\varphi m`
({forward}`TauCeti.constSingleObjMap_app_map`).
-/

public section

universe w v u

open CategoryTheory Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace TauCeti

variable (C : Type u) [Category.{v} C] {M N : Type w} [Monoid M] [Monoid N]

/-- The constant pseudofunctor on {lean}`C` with fibre the one-object category {lean}`SingleObj M`
of a monoid {lean}`M`, and identities as pullbacks. -/
abbrev constSingleObj (M : Type w) [Monoid M] : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, 0} :=
  ((Functor.const Cᵒᵖ).obj (Cat.of (SingleObj M))).toPseudofunctor.comp (𝟭 Cat).toPseudofunctor'

/-- The strong transformation of constant pseudofunctors on {lean}`C` with one-object fibres induced
by a monoid homomorphism {lean}`φ : M →* N`: each component is the functor
{lean}`SingleObj M ⥤ SingleObj N` of {lean}`φ`. -/
def constSingleObjMap (φ : M →* N) : constSingleObj C M ⟶ constSingleObj C N :=
  (𝟭 Cat).toPseudofunctor'.mapNatTrans ((Functor.const Cᵒᵖ).map (SingleObj.mapHom M N φ).toCatHom)

variable {C}

/-- The components of {lean}`constSingleObjMap C φ` are the functor {lean}`SingleObj.mapHom M N φ`.
-/
lemma constSingleObjMap_app (φ : M →* N) (U : LocallyDiscrete Cᵒᵖ) :
    (constSingleObjMap C φ).app U = (SingleObj.mapHom M N φ).toCatHom :=
  (rfl)

/-- The components of {lean}`constSingleObjMap C φ` send the unique object to the unique object. -/
@[simp]
lemma constSingleObjMap_app_obj (φ : M →* N) (U : LocallyDiscrete Cᵒᵖ)
    (x : (constSingleObj C M).obj U) :
    ((constSingleObjMap C φ).app U).toFunctor.obj x = SingleObj.star N :=
  (rfl)

/-- The components of {lean}`constSingleObjMap C φ` send a morphism {lean}`m` of {lean}`SingleObj M`
to {lean}`φ m`. -/
@[simp]
lemma constSingleObjMap_app_map (φ : M →* N) (U : LocallyDiscrete Cᵒᵖ)
    {x y : (constSingleObj C M).obj U} (m : x ⟶ y) :
    ((constSingleObjMap C φ).app U).toFunctor.map m = (φ m : N) :=
  (rfl)

end TauCeti
