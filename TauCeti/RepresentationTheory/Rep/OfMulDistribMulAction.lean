/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Res
import scripts.DocRoles

set_option doc.verso true

/-!
# Morphisms between representations of multiplicative actions

Mathlib's {name}`Rep.ofMulDistribMulAction` of $`G` and $`M` is the $`\mathbb{Z}`-linear
representation of $`G` on {forward_lean}`Additive M` for a commutative group $`M` on which $`G` acts
by automorphisms. This file provides morphisms between such representations.

Let $`f \colon G' \to G` be a homomorphism of monoids and let $`M` be a commutative group carrying
multiplicative distributive actions of $`G` and $`G'` with $`g' \cdot m = f g' \cdot m`. Then the
restriction along $`f` of the $`G`-representation {name}`Rep.ofMulDistribMulAction` of $`G` and
$`M` and the $`G'`-representation {name}`Rep.ofMulDistribMulAction` of $`G'` and $`M` have the
same underlying module and action, and the identity of $`M` is a morphism between them.

The construction is also functorial in $`M`: an equivariant homomorphism $`f \colon M \to N` (a
{name}`MulDistribMulActionHom` over $`G`) is a morphism from {name}`Rep.ofMulDistribMulAction` of
$`G` and $`M` to {name}`Rep.ofMulDistribMulAction` of $`G` and $`N`, acting by $`f` on the elements
of $`M` read additively.

## Main definitions

* {forward}`TauCeti.Rep.resOfMulDistribMulActionHom` applied to $`f` and $`hf`: the identity of $`M`
  as a morphism of $`G'`-representations from {name}`Rep.res` along $`f` of
  {name}`Rep.ofMulDistribMulAction` of $`G` and $`M` to {name}`Rep.ofMulDistribMulAction` of $`G'`
  and $`M`.
* {forward}`MulDistribMulActionHom.toRepHom` applied to $`f`: the morphism of representations given
  by an equivariant homomorphism $`f \colon M \to N` (a {name}`MulDistribMulActionHom` over $`G`).

## Main results

* {forward}`MulDistribMulActionHom.toRepHom_id`, {forward}`MulDistribMulActionHom.toRepHom_comp`:
  the construction preserves identities and composition.
-/

public section

open CategoryTheory

namespace TauCeti.Rep

variable {G G' M : Type*} [Monoid G] [Monoid G'] [CommGroup M] [MulDistribMulAction G M]
  [MulDistribMulAction G' M] (f : G' →* G) (hf : ∀ (g : G') (m : M), g • m = f g • m)

/-- The identity of {lean}`M`, as a morphism from the restriction along {lean}`f` of the
{lean}`G`-module {lean}`M` to the {lean}`G'`-module {lean}`M`. -/
noncomputable def resOfMulDistribMulActionHom :
    Rep.res f (Rep.ofMulDistribMulAction G M) ⟶ Rep.ofMulDistribMulAction G' M :=
  Rep.ofHom (σ := (Rep.ofMulDistribMulAction G' M).ρ)
    ⟨LinearMap.id, fun g ↦ LinearMap.ext fun x ↦ congrArg Additive.ofMul (hf g x.toMul).symm⟩

@[simp]
theorem resOfMulDistribMulActionHom_hom_apply (x : Additive M) :
    (resOfMulDistribMulActionHom f hf).hom x = x :=
  (rfl)

end TauCeti.Rep

namespace MulDistribMulActionHom

variable {G M N : Type} [Group G] [CommGroup M] [CommGroup N] [MulDistribMulAction G M]
  [MulDistribMulAction G N] (f : M →*[G] N)

/-- An equivariant homomorphism {lean}`M →*[G] N` of {lean}`G`-modules, as a morphism of the
representations {lean}`Rep.ofMulDistribMulAction G M ⟶ Rep.ofMulDistribMulAction G N`. -/
noncomputable def toRepHom : Rep.ofMulDistribMulAction G M ⟶ Rep.ofMulDistribMulAction G N :=
  Rep.ofHom (σ := (Rep.ofMulDistribMulAction G N).ρ)
    ⟨(f : M →* N).toAdditive.toIntLinearMap,
      fun g ↦ LinearMap.ext fun x ↦ congrArg Additive.ofMul (map_smul f g x.toMul)⟩

@[simp]
theorem toRepHom_hom_apply (x : Additive M) :
    (toRepHom f).hom x = Additive.ofMul (f x.toMul) :=
  (rfl)

@[simp]
theorem toRepHom_id : (MulDistribMulActionHom.id G : M →*[G] M).toRepHom = 𝟙 _ :=
  Rep.hom_ext rfl

@[simp]
theorem toRepHom_comp {P : Type} [CommGroup P] [MulDistribMulAction G P] (g : N →*[G] P) :
    (g.comp f).toRepHom = f.toRepHom ≫ g.toRepHom :=
  Rep.hom_ext rfl

end MulDistribMulActionHom
