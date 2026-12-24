/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Tor
public import TauCeti.CategoryTheory.GradedObject.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Tor.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{Tor}` in low degrees: $`\operatorname{Tor}_0` is the tensor product

Let $`F` be a right exact additive functor between abelian categories. The comparison
{name}`CategoryTheory.Functor.fromLeftDerivedZero` of $`F`, a morphism from
{name}`CategoryTheory.Functor.leftDerived` of $`F` in degree $`0` to $`F` is then an isomorphism
({name}`CategoryTheory.Functor.leftDerivedZeroIsoSelf`), computed on a projective resolution $`P` of
$`X` by
{name}`CategoryTheory.ProjectiveResolution.homologyπ_isoLeftDerivedObj_inv_fromLeftDerivedZero_app`
(in {module}`TauCeti.CategoryTheory.Abelian.LeftDerived`): a cycle of $`F(P)` in degree $`0` is sent
to its image under $`F(\pi_0) : F(P_0) \to F(X)`, where $`\pi_0 : P_0 \to X` is the degree-$`0`
component of {name}`CategoryTheory.ProjectiveResolution.π`.

In a monoidal abelian category, for an object $`X` such that $`X \otimes -` is right exact, this
gives the isomorphism
$`\operatorname{torZeroIso}(X, Y) : \operatorname{Tor}_0(X, Y) \cong X \otimes Y` and its
computation on a projective resolution of $`Y`
({forward}`CategoryTheory.homologyπ_isoLeftDerivedObj_inv_torZeroIso_hom`). For graded objects
indexed by an additive monoid with antidiagonals, such as $`\mathbb{N}` (where the coproducts
involved exist automatically), the sums $`\bigoplus_{i + j = n} \operatorname{Tor}_0(X_i, Y_j)` and
$`\bigoplus_{i + j = n} X_i \otimes Y_j` are identified summandwise when each $`X_i \otimes -` is
right exact ({forward}`CategoryTheory.GradedObject.mapBifunctorMapObjTorZeroIso`).

## Main definitions and results

* {forward}`CategoryTheory.torZeroIso`: $`\operatorname{Tor}_0(X, Y) \cong X \otimes Y`, computed by
  {forward}`CategoryTheory.homologyπ_isoLeftDerivedObj_inv_torZeroIso_hom`.
* {forward}`CategoryTheory.GradedObject.mapBifunctorMapObjTorZeroIso`: the graded version,
  characterized by {forward}`CategoryTheory.GradedObject.ι_mapBifunctorMapObjTorZeroIso_hom`.
-/

public section

noncomputable section

namespace CategoryTheory

open Limits MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [Abelian C] [MonoidalPreadditive C]
  [HasProjectiveResolutions C]

/-- *$`\operatorname{Tor}_0` is the tensor product*: $`\operatorname{Tor}_0(X, Y) \cong X \otimes Y`
when $`X \otimes -` is right exact, {name}`Tor` being derived in the second variable. -/
def torZeroIso (X Y : C) [PreservesFiniteColimits ((tensoringLeft C).obj X)] :
    ((Tor C 0).obj X).obj Y ≅ X ⊗ Y :=
  ((tensoringLeft C).obj X).leftDerivedZeroIsoSelf.app Y

/-- The isomorphism {name}`CategoryTheory.torZeroIso` is the comparison
{lean}`((tensoringLeft C).obj X).fromLeftDerivedZero`. -/
lemma torZeroIso_hom (X Y : C) [PreservesFiniteColimits ((tensoringLeft C).obj X)] :
    (torZeroIso X Y).hom = ((tensoringLeft C).obj X).fromLeftDerivedZero.app Y :=
  (rfl)

/-- *$`\operatorname{Tor}_0(X, Y) \cong X \otimes Y` on a projective resolution.* For a projective
resolution {lean}`P` of {lean}`Y`, a cycle of $`X \otimes P` in degree $`0`, identified with a class
of $`\operatorname{Tor}_0(X, Y)`, is sent by {name}`CategoryTheory.torZeroIso` to its image under
$`X \triangleleft \pi_0 : X \otimes P_0 \to X \otimes Y`. -/
@[reassoc]
lemma homologyπ_isoLeftDerivedObj_inv_torZeroIso_hom (X : C)
    [PreservesFiniteColimits ((tensoringLeft C).obj X)] {Y : C} (P : ProjectiveResolution Y) :
    ((((tensoringLeft C).obj X).mapHomologicalComplex _).obj P.complex).homologyπ 0 ≫
        (P.isoLeftDerivedObj ((tensoringLeft C).obj X) 0).inv ≫ (torZeroIso X Y).hom =
      ((((tensoringLeft C).obj X).mapHomologicalComplex _).obj P.complex).iCycles 0 ≫
        X ◁ P.π.f 0 := by
  rw [torZeroIso_hom, P.homologyπ_isoLeftDerivedObj_inv_fromLeftDerivedZero_app]
  -- `(tensoringLeft C).obj X` sends `f` to `X ◁ f` by definition
  rfl

namespace GradedObject

attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type*} [AddMonoid I] [Finset.HasAntidiagonal I] (X Y : GradedObject I C)
  [HasMap (((mapBifunctor (Tor C 0) I I).obj X).obj Y) (fun x ↦ x.1 + x.2)] [X.HasTensor Y]
  [∀ i, PreservesFiniteColimits ((tensoringLeft C).obj (X i))] (n : I)

/--
*$`\bigoplus_{i+j=n} \operatorname{Tor}_0(X_i, Y_j) \cong \bigoplus_{i+j=n} X_i \otimes Y_j`*,
summandwise by {name}`CategoryTheory.torZeroIso`. -/
def mapBifunctorMapObjTorZeroIso :
    mapBifunctorMapObj (Tor C 0) (fun x ↦ x.1 + x.2) X Y n ≅ Monoidal.tensorObj X Y n :=
  mapBifunctorMapObjIsoBiproduct (Tor C 0) X Y n ≪≫
    biproduct.mapIso (fun x ↦ torZeroIso (X x.val.1) (Y x.val.2)) ≪≫
    (Monoidal.tensorObjIsoBiproduct X Y n).symm

/-- On the summand $`\operatorname{Tor}_0(X_i, Y_j)`, the isomorphism
{name}`CategoryTheory.GradedObject.mapBifunctorMapObjTorZeroIso` is
{name}`CategoryTheory.torZeroIso`, followed by the inclusion of the summand $`X_i \otimes Y_j`. -/
@[reassoc (attr := simp)]
lemma ι_mapBifunctorMapObjTorZeroIso_hom (i j : I) (h : i + j = n) :
    ιMapBifunctorMapObj (Tor C 0) (fun x ↦ x.1 + x.2) X Y i j n h ≫
        (mapBifunctorMapObjTorZeroIso X Y n).hom =
      (torZeroIso (X i) (Y j)).hom ≫ Monoidal.ιTensorObj X Y i j n h := by
  simp [mapBifunctorMapObjTorZeroIso]

end GradedObject

end CategoryTheory
