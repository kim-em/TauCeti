/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import TauCeti.Algebra.Category.ModuleCat.ULift
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.AlgebraicTopology.Singular.Reduced
import scripts.DocRoles

set_option doc.verso true

/-!
# Singular homology with universe-lifted ring coefficients

For a ring {forward_lean}`(R : Type v)` and a topological space
{forward_lean}`(X : TopCat.{max v u})`, the singular homology of $`X` with coefficients in $`R` can
be formed in two ways:

* inside $`\operatorname{ModuleCat}_{\max(v, u)}(R)`, with coefficient object
  $`\operatorname{ULift}_u(R)` (made an object by {name}`ModuleCat.of`), which is the form used by
  coefficient exact sequences and the Hurewicz homomorphism over $`R`;
* inside $`\operatorname{ModuleCat}_{\max(v, u)}(\operatorname{ULift}_u(R))`, with coefficient ring
  {forward_lean}`ULift.{u} R`, which is the homology of
  $`\operatorname{singularChains}(\operatorname{ULift}_u(R))` and compares directly with normalized
  cubical chains over {forward_lean}`ULift.{u} R`.

Since restriction of scalars along the inverse ({name}`RingEquiv.symm`) of {name}`ULift.ringEquiv`,
a ring homomorphism from $`R` to {forward_lean}`ULift.{u} R` is exact and preserves all coproducts,
the two agree: the $`R`-module homology is the {forward_lean}`ULift.{u} R`-ring homology with its
scalars restricted to $`R` ({forward}`TopCat.singularHomologyUliftIso`). On underlying abelian
groups this furnishes a natural additive equivalence {forward}`TopCat.singularHomologyUliftAddEquiv`
intertwined with {forward_lean}`(ULift.up : R → ULift.{u} R)`, and one homology group vanishes if
and only if the other does ({forward}`TopCat.isZero_singularHomology_ulift_iff`).

When $`R = \mathbb{Z} : \operatorname{Type} 0`, {forward_lean}`max 0 u` is definitionally $`u`, so
these declarations apply directly to {forward_lean}`(X : TopCat.{u})` with coefficients in
{forward_lean}`ModuleCat.of ℤ (ULift.{u} ℤ)`.

In the lowest universe the $`\mathbb{Z}`-module {lean}`ULift ℤ`, the coefficients of fundamental
classes, is isomorphic to $`\mathbb{Z}` itself ({forward}`TauCeti.uliftIntIso`), so singular
homology with either coefficients is the same, naturally in the space
({forward}`TauCeti.uliftIntHomologyIso`).

## Main declarations

* {forward}`TopCat.singularHomologyUliftIso`: $`H_n(X; \operatorname{ULift}_u(R))` computed in
  $`\operatorname{ModuleCat}(R)` is isomorphic to the restriction of scalars of
  $`H_n(X; \operatorname{ULift}_u(R))` computed in
  $`\operatorname{ModuleCat}(\operatorname{ULift}_u(R))`.
* {forward}`TopCat.singularHomologyUliftAddEquiv`: the induced natural additive equivalence with the
  homology of $`\operatorname{singularChains}(\operatorname{ULift}_u(R))`.
* {forward}`TopCat.isZero_singularHomology_ulift_iff`: vanishing equivalence between the two models.
* {forward}`TauCeti.uliftIntHomologyIso`: singular homology with coefficients in {lean}`ULift ℤ` is
  singular homology with coefficients in $`\mathbb{Z}`.
* {forward}`TauCeti.uliftIntHomologyIso_hom_singularHomology₀Section`: reading coefficients
  {lean}`ULift ℤ` as $`\mathbb{Z}` sends the weighted class of a point to the weighted class of the
  point.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.A.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

universe u v

namespace TopCat

/-- *Singular homology with {lean}`ULift.{u} R` as an {lean}`R`-module agrees with singular homology
over the ring {lean}`ULift.{u} R`*: the former is isomorphic in {lean}`ModuleCat.{max v u} R` to the
restriction of scalars of the latter along {lean}`ULift.up : R →+* ULift.{u} R`. -/
def singularHomologyUliftIso (R : Type v) [Ring R] (X : TopCat.{max v u}) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
        (ModuleCat.of R (ULift.{u} R))).obj X ≅
      (ModuleCat.restrictScalars
        ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R)).obj
        (((singularHomologyFunctor (ModuleCat.{max v u} (ULift.{u} R)) n).obj
          (ModuleCat.of (ULift.{u} R) (ULift.{u} R))).obj X) :=
  ((singularHomologyFunctor (ModuleCat.{max v u} R) n).mapIso
      (ModuleCat.restrictScalarsUliftIso.{u} (R := R) (ULift.{u} R)).symm).app X ≪≫
    ((Functor.singularHomologyFunctorObjCompIso
      (ModuleCat.restrictScalars.{max v u}
        ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R))
        (ModuleCat.of (ULift.{u} R) (ULift.{u} R)) n).app X).symm

/-- Explicit formula for the forward morphism of {name}`TopCat.singularHomologyUliftIso`. -/
theorem singularHomologyUliftIso_hom (R : Type v) [Ring R] (X : TopCat.{max v u}) (n : ℕ) :
    (X.singularHomologyUliftIso R n).hom =
      ((singularHomologyFunctor (ModuleCat.{max v u} R) n).map
          (ModuleCat.restrictScalarsUliftIso.{u} (R := R) (ULift.{u} R)).inv).app X ≫
        (Functor.singularHomologyFunctorObjCompIso
          (ModuleCat.restrictScalars.{max v u}
            ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R))
            (ModuleCat.of (ULift.{u} R) (ULift.{u} R)) n).inv.app X :=
  (rfl)

/-- {name}`TopCat.singularHomologyUliftIso` is natural in the space {lean}`X`. -/
@[reassoc]
theorem singularHomologyUliftIso_hom_naturality (R : Type v) [Ring R] {X Y : TopCat.{max v u}}
    (f : X ⟶ Y) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
        (ModuleCat.of R (ULift.{u} R))).map f ≫ (Y.singularHomologyUliftIso R n).hom =
      (X.singularHomologyUliftIso R n).hom ≫
        (ModuleCat.restrictScalars
          ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R)).map
          (((singularHomologyFunctor (ModuleCat.{max v u} (ULift.{u} R)) n).obj
            (ModuleCat.of (ULift.{u} R) (ULift.{u} R))).map f) := by
  rw [singularHomologyUliftIso_hom, singularHomologyUliftIso_hom, NatTrans.naturality_assoc]
  exact congrArg _ ((Functor.singularHomologyFunctorObjCompIso _ _ n).inv.naturality f)

/-- Naturality of the inverse of {name}`TopCat.singularHomologyUliftIso`. -/
@[reassoc]
theorem singularHomologyUliftIso_inv_naturality (R : Type v) [Ring R] {X Y : TopCat.{max v u}}
    (f : X ⟶ Y) (n : ℕ) :
    (ModuleCat.restrictScalars
        ((ULift.ringEquiv : ULift.{u} R ≃+* R).symm : R →+* ULift.{u} R)).map
        (((singularHomologyFunctor (ModuleCat.{max v u} (ULift.{u} R)) n).obj
          (ModuleCat.of (ULift.{u} R) (ULift.{u} R))).map f) ≫
      (Y.singularHomologyUliftIso R n).inv =
    (X.singularHomologyUliftIso R n).inv ≫
      ((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
        (ModuleCat.of R (ULift.{u} R))).map f := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (singularHomologyUliftIso_hom_naturality R f n).symm

/-- Singular homology with coefficients in {lean}`ModuleCat.of R (ULift.{u} R)` vanishes if and only
if singular homology over the lifted ring {lean}`ULift.{u} R` vanishes. -/
theorem isZero_singularHomology_ulift_iff (R : Type v) [Ring R] (X : TopCat.{max v u}) (n : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
        (ModuleCat.of R (ULift.{u} R))).obj X) ↔
      IsZero (((singularHomologyFunctor (ModuleCat.{max v u} (ULift.{u} R)) n).obj
        (ModuleCat.of (ULift.{u} R) (ULift.{u} R))).obj X) := by
  rw [Iso.isZero_iff (X.singularHomologyUliftIso R n), ModuleCat.isZero_iff_subsingleton,
    ModuleCat.isZero_iff_subsingleton]
  -- Restriction of scalars leaves the underlying carrier unchanged.
  rfl

/-- *Additive equivalence between {lean}`R`-module homology with {lean}`ULift.{u} R` coefficients
and singular chain homology over {lean}`ULift.{u} R`*, obtained by passing to underlying abelian
groups in {name}`TopCat.singularHomologyUliftIso`. -/
def singularHomologyUliftAddEquiv (R : Type v) [Ring R] (X : TopCat.{max v u}) (n : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
        (ModuleCat.of R (ULift.{u} R))).obj X) ≃+
      (((TauCeti.singularChains (ULift.{u} R)).obj X).homology n) :=
  -- Restriction of scalars preserves the underlying `AddCommGroup` definitionally, and
  -- `singularHomologyFunctor` applied to `ModuleCat.of k k` is the homology of `singularChains k`.
  (X.singularHomologyUliftIso R n).toLinearEquiv.toAddEquiv

/-- Evaluating {name}`TopCat.singularHomologyUliftAddEquiv` applies the forward morphism of
{name}`TopCat.singularHomologyUliftIso`. -/
theorem singularHomologyUliftAddEquiv_apply (R : Type v) [Ring R] (X : TopCat.{max v u}) (n : ℕ)
    (c : ((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
      (ModuleCat.of R (ULift.{u} R))).obj X) :
    X.singularHomologyUliftAddEquiv R n c = (X.singularHomologyUliftIso R n).hom c :=
  (rfl)

/-- Evaluating the inverse of {name}`TopCat.singularHomologyUliftAddEquiv` applies the inverse
morphism of {name}`TopCat.singularHomologyUliftIso`. -/
theorem singularHomologyUliftAddEquiv_symm_apply (R : Type v) [Ring R] (X : TopCat.{max v u})
    (n : ℕ) (c : ((TauCeti.singularChains (ULift.{u} R)).obj X).homology n) :
    (X.singularHomologyUliftAddEquiv R n).symm c = (X.singularHomologyUliftIso R n).inv c :=
  (rfl)

/-- {name}`TopCat.singularHomologyUliftAddEquiv` intertwines the {lean}`R`-action with the lifted
{lean}`ULift.{u} R`-action. -/
@[simp]
theorem singularHomologyUliftAddEquiv_smul (R : Type v) [Ring R] (X : TopCat.{max v u}) (n : ℕ)
    (r : R)
    (c : ((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
      (ModuleCat.of R (ULift.{u} R))).obj X) :
    X.singularHomologyUliftAddEquiv R n (r • c) =
      (ULift.up r : ULift.{u} R) • X.singularHomologyUliftAddEquiv R n c :=
  (X.singularHomologyUliftIso R n).hom.hom.map_smul r c

/-- The inverse of {name}`TopCat.singularHomologyUliftAddEquiv` intertwines the
{lean}`ULift.{u} R`-action with the {lean}`R`-action. -/
@[simp]
theorem singularHomologyUliftAddEquiv_symm_smul (R : Type v) [Ring R] (X : TopCat.{max v u})
    (n : ℕ) (r : R) (c : ((TauCeti.singularChains (ULift.{u} R)).obj X).homology n) :
    (X.singularHomologyUliftAddEquiv R n).symm ((ULift.up r : ULift.{u} R) • c) =
      r • (X.singularHomologyUliftAddEquiv R n).symm c :=
  (X.singularHomologyUliftIso R n).inv.hom.map_smul r c

/-- {name}`TopCat.singularHomologyUliftAddEquiv` is natural in {lean}`X`. -/
theorem singularHomologyUliftAddEquiv_naturality (R : Type v) [Ring R] {X Y : TopCat.{max v u}}
    (f : X ⟶ Y) (n : ℕ)
    (c : ((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
      (ModuleCat.of R (ULift.{u} R))).obj X) :
    Y.singularHomologyUliftAddEquiv R n
        ((((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
          (ModuleCat.of R (ULift.{u} R))).map f).hom c) =
      HomologicalComplex.homologyMap ((TauCeti.singularChains (ULift.{u} R)).map f) n
        (X.singularHomologyUliftAddEquiv R n c) :=
  ConcreteCategory.congr_hom (singularHomologyUliftIso_hom_naturality R f n) c

/-- The inverse of {name}`TopCat.singularHomologyUliftAddEquiv` is natural in {lean}`X`. -/
theorem singularHomologyUliftAddEquiv_symm_naturality (R : Type v) [Ring R]
    {X Y : TopCat.{max v u}} (f : X ⟶ Y) (n : ℕ)
    (c : ((TauCeti.singularChains (ULift.{u} R)).obj X).homology n) :
    (Y.singularHomologyUliftAddEquiv R n).symm
        (HomologicalComplex.homologyMap ((TauCeti.singularChains (ULift.{u} R)).map f) n c) =
      (((singularHomologyFunctor (ModuleCat.{max v u} R) n).obj
        (ModuleCat.of R (ULift.{u} R))).map f).hom
          ((X.singularHomologyUliftAddEquiv R n).symm c) :=
  ConcreteCategory.congr_hom (singularHomologyUliftIso_inv_naturality R f n) c

end TopCat

namespace TauCeti

/-! ### Integer coefficients

Fundamental classes have coefficients in the $`\mathbb{Z}`-module {lean}`ULift ℤ`. Constructions
with coefficients in a ring $`R` regarded as an $`R`-module, such as homology twisted by a local
system of $`R`-modules, take $`R = \mathbb{Z}` itself; the two coefficient modules give naturally
isomorphic singular homology. -/

/-- The integers and their lift to a universe, as isomorphic $`\mathbb{Z}`-modules. -/
def uliftIntIso : ModuleCat.of ℤ (ULift.{0} ℤ) ≅ ModuleCat.of ℤ ℤ :=
  ULift.moduleEquiv.toModuleIso

/-- The isomorphism {lean}`ULift ℤ ≅ ℤ` forgets the lift. -/
@[simp]
theorem uliftIntIso_hom_apply (x : ULift.{0} ℤ) : uliftIntIso.hom.hom x = x.down :=
  (rfl)

/-- The inverse of the isomorphism {lean}`ULift ℤ ≅ ℤ` lifts an integer. -/
@[simp]
theorem uliftIntIso_inv_apply (x : ℤ) : uliftIntIso.inv.hom x = ULift.up x :=
  (rfl)

/-- Singular homology with coefficients in {lean}`ULift ℤ` is singular homology with coefficients in
$`\mathbb{Z}`, naturally in the space. -/
def uliftIntHomologyIso (X : TopCat.{0}) (k : ℕ) :
    (TopCat.toSSet.obj X).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) k ≅
      (TopCat.toSSet.obj X).homology (ModuleCat.of ℤ ℤ) k :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).mapIso uliftIntIso).app X

/-- The identification of singular homology with coefficients in {lean}`ULift ℤ` and in
$`\mathbb{Z}` is the map induced on homology by the coefficient isomorphism {name}`uliftIntIso`. -/
theorem uliftIntHomologyIso_hom (X : TopCat.{0}) (k : ℕ) :
    (uliftIntHomologyIso X k).hom =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).map uliftIntIso.hom).app X :=
  (rfl)

/-- Changing coefficients from {lean}`ULift ℤ` to $`\mathbb{Z}` commutes with the maps induced by
continuous maps. -/
@[reassoc]
theorem homologyMap_comp_uliftIntHomologyIso_hom {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) :
    SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of ℤ (ULift.{0} ℤ)) k ≫
        (uliftIntHomologyIso Y k).hom =
      (uliftIntHomologyIso X k).hom ≫ SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of ℤ ℤ) k :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).map uliftIntIso.hom).naturality f

/-- A continuous map kills a class with coefficients {lean}`ULift ℤ` if and only if it kills the
corresponding class with coefficients $`\mathbb{Z}`. -/
theorem homologyMap_apply_eq_zero_iff_uliftIntHomologyIso_hom {X Y : TopCat.{0}} (f : X ⟶ Y)
    (k : ℕ) (x : (TopCat.toSSet.obj X).homology (C := ModuleCat.{0} ℤ)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) k) :
    (SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of ℤ (ULift.{0} ℤ)) k).hom x = 0 ↔
      (SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of ℤ ℤ) k).hom
        ((uliftIntHomologyIso X k).hom.hom x) = 0 := by
  rw [← (uliftIntHomologyIso Y k).toLinearEquiv.map_eq_zero_iff, Iso.toLinearEquiv_apply,
    ← ModuleCat.comp_apply, homologyMap_comp_uliftIntHomologyIso_hom, ModuleCat.comp_apply]

/-- *Changing coefficients from {lean}`ULift ℤ` to $`\mathbb{Z}` keeps the class of a point.* The
identification $`H_0(X; \operatorname{ULift} \mathbb{Z}) \cong H_0(X; \mathbb{Z})` sends the class
of {lean}`z` weighted by {lean}`r` to the class of {lean}`z` weighted by the integer {lean}`r.down`.
-/
@[simp]
theorem uliftIntHomologyIso_hom_singularHomology₀Section (X : TopCat.{0}) (z : X)
    (r : ULift.{0} ℤ) :
    (uliftIntHomologyIso X 0).hom
        (singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) z r) =
      singularHomology₀Section (ModuleCat.of ℤ ℤ) z r.down := by
  rw [uliftIntHomologyIso_hom]
  refine (congr(($(singularHomology₀Section_coefficient_naturality uliftIntIso.hom z)).hom
    r)).trans ?_
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, uliftIntIso_hom_apply]

end TauCeti

end
