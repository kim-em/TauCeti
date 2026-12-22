/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.RingTheory.Localization.Away.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic open subfunctors of points of commutative algebras

For a functor $`g` : {forward_lean (ns := TauCeti.CommAlgCat)}`C ⥤ CommAlgCat.{u} A`, an
$`A`-algebra $`T`, and $`a : T`, this file defines the basic open subfunctor
{forward}`TauCeti.CommAlgCat.basicOpen` of $`g` at $`a`, the subfunctor of the composite of $`g`
with the functor {name}`CategoryTheory.uliftCoyoneda` of $`T` consisting of $`A`-algebra
homomorphisms from $`T` to $`g(c)` sending $`a` to a unit, proves multiplicativity
({forward}`TauCeti.CommAlgCat.basicOpen_mul`), and constructs the natural isomorphism
{forward}`TauCeti.CommAlgCat.basicOpenIsoAway` with points of any localization
{name}`IsLocalization.Away` of $`a` and $`L`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicComparison/Duality/GoodPairs.lean][GoodPairs] (New.Variety.testUnitLocus,
the source's multiplicativity lemma for it, the source's isomorphism of it with the localization),
generalized from the source's test category over $`A` to an arbitrary functor $`g` from $`C` to
{name}`CommAlgCat` $`A` and universe lift $`w`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[GoodPairs]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Duality/GoodPairs.lean
-/

public section

open CategoryTheory

universe w u' v' u

namespace TauCeti.CommAlgCat

variable {C : Type u'} [Category.{v'} C] {A T : Type u} [CommRing A] [CommRing T] [Algebra A T]
  (g : C ⥤ CommAlgCat.{u} A)

/-- For $`a : T`, the basic open subfunctor of {lean}`A`-algebra points $`\psi` from $`T` to $`g(c)`
at which $`\psi a` is a unit. -/
def basicOpen (a : T) :
    Subfunctor (g ⋙ uliftCoyoneda.{w}.obj (Opposite.op (CommAlgCat.of A T))) where
  obj _ := {ψ | IsUnit (ψ.down.hom a)}
  map f _ h := h.map (g.map f).hom

@[simp]
theorem mem_basicOpen_iff (a : T) {c : C}
    (ψ : (g ⋙ uliftCoyoneda.{w}.obj (Opposite.op (CommAlgCat.of A T))).obj c) :
    ψ ∈ (basicOpen.{w} g a).obj c ↔ IsUnit (ψ.down.hom a) :=
  Iff.rfl

/-- The basic open of a product is the intersection of the basic opens of its factors. -/
theorem basicOpen_mul (a b : T) :
    basicOpen.{w} g (a * b) = basicOpen.{w} g a ⊓ basicOpen.{w} g b := by
  ext c ψ
  exact (mem_basicOpen_iff g (a * b) ψ).trans
    ((congrArg IsUnit (map_mul ψ.down.hom a b)).to_iff.trans IsUnit.mul_iff)

/-- If {lean}`L` is a localization of {lean}`T` away from {lean}`a`, the functor of
{lean}`A`-algebra points of {lean}`L` along {lean}`g` is naturally isomorphic to
{lean}`(basicOpen g a).toFunctor`. -/
noncomputable def basicOpenIsoAway (a : T) (L : Type u) [CommRing L] [Algebra A L] [Algebra T L]
    [IsScalarTower A T L] [IsLocalization.Away a L] :
    (g ⋙ uliftCoyoneda.{w}.obj (Opposite.op (CommAlgCat.of A L))) ≅
      (basicOpen.{w} g a).toFunctor :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun φ := ⟨⟨CommAlgCat.ofHom (IsScalarTower.toAlgHom A T L) ≫ φ.down⟩,
        (IsLocalization.Away.algebraMap_isUnit a).map φ.down.hom⟩
      invFun ψ := ⟨CommAlgCat.ofHom (IsLocalization.Away.liftAlgHom a ψ.property)⟩
      left_inv _ := ULift.down_injective <| CommAlgCat.hom_ext <|
        IsLocalization.algHom_ext (.powers a) <|
          AlgHom.ext fun t ↦ IsLocalization.lift_eq (M := Submonoid.powers a) _ t
      right_inv _ := Subtype.ext <| ULift.down_injective <| CommAlgCat.hom_ext <|
        AlgHom.ext fun t ↦ IsLocalization.lift_eq (M := Submonoid.powers a) _ t })
    fun _ ↦ rfl

/-- Evaluating {lean}`(basicOpenIsoAway g a L).hom` on {lean}`φ` precomposes {lean}`φ` with
{lean}`T →ₐ[A] L`. -/
@[simp]
theorem basicOpenIsoAway_hom_app_apply_val (a : T) (L : Type u) [CommRing L] [Algebra A L]
    [Algebra T L] [IsScalarTower A T L] [IsLocalization.Away a L] (c : C)
    (φ : ULift.{w} (CommAlgCat.of A L ⟶ g.obj c)) :
    @Subtype.val (ULift.{w} (CommAlgCat.of A T ⟶ g.obj c))
      (fun x ↦ x ∈ (basicOpen.{w} g a).obj c)
      (ConcreteCategory.hom
        (X := ULift.{w} (CommAlgCat.of A L ⟶ g.obj c))
        (Y := ↥((basicOpen.{w} g a).obj c))
        ((basicOpenIsoAway.{w} g a L).hom.app c) φ) =
      ⟨CommAlgCat.ofHom (IsScalarTower.toAlgHom A T L) ≫ φ.down⟩ :=
  (rfl)

/-- Evaluating {lean}`(basicOpenIsoAway g a L).inv` on {lean}`ψ` lifts {lean}`ψ` along
{lean}`T →ₐ[A] L`. -/
@[simp]
theorem basicOpenIsoAway_inv_app_apply_down (a : T) (L : Type u) [CommRing L] [Algebra A L]
    [Algebra T L] [IsScalarTower A T L] [IsLocalization.Away a L] (c : C)
    (ψ : (basicOpen.{w} g a).obj c) :
    @ULift.down (CommAlgCat.of A L ⟶ g.obj c)
      (ConcreteCategory.hom
        (X := ↥((basicOpen.{w} g a).obj c))
        (Y := ULift.{w} (CommAlgCat.of A L ⟶ g.obj c))
        ((basicOpenIsoAway.{w} g a L).inv.app c) ψ) =
      CommAlgCat.ofHom
        (IsLocalization.Away.liftAlgHom a ((mem_basicOpen_iff g a ψ.val).mp ψ.property)) :=
  (rfl)

end TauCeti.CommAlgCat
