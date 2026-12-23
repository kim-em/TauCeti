/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.FiniteDual.CartierDuality.BaseChange
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Coordinate
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.FiniteLocallyFree
import scripts.DocRoles

set_option doc.verso true

/-!
# Cartier duality commutes with base change

Pullback along $`\operatorname{Spec} S \longrightarrow \operatorname{Spec} R` preserves finite local
freeness and commutativity, so it acts on the category where Cartier duality lives, and it commutes
with Cartier duality: the Cartier dual of a base-changed group scheme is the base change of the
Cartier dual.

Everything is transported from the coordinate Hopf algebras, where the corresponding statement is
{name}`TauCeti.FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso`, itself a repackaging of
{name}`TauCeti.ConvolutionDual.baseChangeBialgEquiv`.

## Main declarations

* {forward}`TauCeti.finiteLocallyFreeCommAffineGroupSchemeProperty_baseChange`: pullback preserves
  finite local freeness and commutativity.
* {forward}`TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.baseChangeFunctor`: pullback of finite
  locally free commutative affine group schemes along
  $`\operatorname{Spec} S \longrightarrow \operatorname{Spec} R`.
* {forward}`TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.hopfSpecBaseChangeNatIso`: base change
  of a Hopf spectrum is the Hopf spectrum of the scalar-extended coordinate Hopf algebra.
* {forward}`TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.coordinateHopfAlgebraBaseChangeNatIso`:
  the coordinate Hopf algebra of a base change is the scalar extension of the coordinate Hopf
  algebra.
* {forward}`TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualBaseChangeNatIso` and its
  objectwise form
  {forward (full := TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualBaseChangeIso)}`cartierDualBaseChangeIso`:
  Cartier duality commutes with base change, identified with the Hopf-level
  {name (full := TauCeti.FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso)}`baseChangeDualIso`
  by
  {forward (full := TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.cartierDualBaseChangeIso_hom)}`cartierDualBaseChangeIso_hom`.

## References

* W. C. Waterhouse, _Introduction to Affine Group Schemes_, Chapter 2.
* J. S. Milne, _Algebraic Groups_ (2017), Section 11.c, with Aside 11.17 for a base ring.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace TauCeti

universe u

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

open FiniteLocallyFreeCommAffineGroupSchemeCat in
/-- Pullback along $`\operatorname{Spec} S \longrightarrow \operatorname{Spec} R` preserves finite
local freeness and commutativity, so it restricts to the category where Cartier duality lives. No
hypothesis beyond commutativity of the two rings is needed: finiteness, flatness and local finite
presentation are all stable under base change. -/
theorem finiteLocallyFreeCommAffineGroupSchemeProperty_baseChange
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of S)
      ((AffineGroupSchemeCat.baseChangeFunctor
        (CommRingCat.ofHom (algebraMap R S))).obj
          ((finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).ι.obj G)) := by
  have hbase :
      finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of S)
        ((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of S)).functor.obj
          (op (CommHopfAlgCat.baseChange (K := S)
            ((finiteLocallyFreeBicommutativeHopfAlgProperty R).ι.obj
              (coordinateHopfAlgebra R G))))) := by
    refine (ObjectProperty.prop_inverseImage_iff _
      (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of S)).functor _).mp ?_
    rw [finiteLocallyFreeCommAffineGroupSchemeProperty_inverseImage S]
    exact finiteLocallyFreeBicommutativeHopfAlgProperty_baseChange R S (coordinateHopfAlgebra R G)
  refine (finiteLocallyFreeCommAffineGroupSchemeProperty
    (CommRingCat.of S)).prop_of_iso ?_ hbase
  refine (AffineGroupSchemeCat.hopfSpecBaseChangeIso (R := R) (S := S)
      ((finiteLocallyFreeBicommutativeHopfAlgProperty R).ι.obj (coordinateHopfAlgebra R G))).symm ≪≫
    (AffineGroupSchemeCat.baseChangeFunctor
      (CommRingCat.ofHom (algebraMap R S))).mapIso ?_
  exact hopfSpecCoordinateHopfAlgebraIso R G

namespace FiniteLocallyFreeCommAffineGroupSchemeCat

/-- Pullback of finite locally free commutative affine group schemes along
$`\operatorname{Spec} S \longrightarrow \operatorname{Spec} R`. -/
noncomputable def baseChangeFunctor :
    FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R) ⥤
      FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of S) :=
  (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of S)).lift
    ((finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).ι ⋙
      AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap R S)))
    (finiteLocallyFreeCommAffineGroupSchemeProperty_baseChange R S)

/-- Forgetting finite local freeness and commutativity turns the restricted base change into
scheme-theoretic pullback. -/
noncomputable def baseChangeFunctorCompιIso :
    baseChangeFunctor R S ⋙
        (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of S)).ι ≅
      (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).ι ⋙
        AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap R S)) :=
  (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of S)).liftCompιIso _ _

/-- *Base change of a Hopf spectrum is the Hopf spectrum of the scalar-extended coordinate Hopf
algebra*, restricted to finite locally free commutative objects. -/
noncomputable def hopfSpecBaseChangeNatIso :
    (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).functor ⋙ baseChangeFunctor R S ≅
      (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctor R S).op ⋙
        (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          S).functor :=
  Functor.fullyFaithfulCancelRight
    (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of S)).ι <|
    Functor.isoWhiskerLeft
        (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          R).functor (baseChangeFunctorCompιIso R S) ≪≫
      Functor.isoWhiskerRight (functorCompFullSubcategoryιIso R)
        (AffineGroupSchemeCat.baseChangeFunctor (CommRingCat.ofHom (algebraMap R S))) ≪≫
      Functor.isoWhiskerLeft
        (forget₂ (FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) (CommHopfAlgCat.{u} R)).op
        (AffineGroupSchemeCat.hopfSpecBaseChangeNatIso (R := R) (S := S)) ≪≫
      Functor.isoWhiskerRight
        (NatIso.op (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctorCompιIso R S))
        (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of S)).functor ≪≫
      (Functor.isoWhiskerLeft
        (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctor R S).op
        (functorCompFullSubcategoryιIso S)).symm

/-- The {name (full := CategoryTheory.Equivalence.rightOp)}`rightOp` form of
{name}`hopfSpecBaseChangeNatIso`, comparing the two ways of passing from a coordinate Hopf algebra
over {lean}`R` to a group scheme over {lean}`S`. It exists only to transport
{name}`hopfSpecBaseChangeNatIso` across the Hopf-spectrum equivalence in the shape
{forward}`coordinateHopfAlgebraBaseChangeNatIso` needs. -/
private noncomputable def rightOpHopfSpecBaseChangeNatIso :
    (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.functor ⋙ (baseChangeFunctor R S).op ≅
      FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctor R S ⋙
        (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          S).rightOp.functor :=
  NatIso.ofComponents (fun H => ((hopfSpecBaseChangeNatIso R S).app (op H)).symm.op)
    fun f => Quiver.Hom.unop_inj ((hopfSpecBaseChangeNatIso R S).inv.naturality f.op).symm

/-- *The coordinate Hopf algebra of a base-changed group scheme is the scalar extension of its
coordinate Hopf algebra*, naturally in the group scheme. -/
noncomputable def coordinateHopfAlgebraBaseChangeNatIso :
    (baseChangeFunctor R S).op ⋙
        (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          S).rightOp.inverse ≅
      (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          R).rightOp.inverse ⋙
        FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctor R S :=
  Functor.isoWhiskerRight
      (Functor.isoWhiskerRight
        (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          R).rightOp.counitIso.symm (baseChangeFunctor R S).op)
      (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        S).rightOp.inverse ≪≫
    Functor.isoWhiskerLeft
      (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.inverse
      (Functor.isoWhiskerRight (rightOpHopfSpecBaseChangeNatIso R S)
        (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          S).rightOp.inverse) ≪≫
    Functor.isoWhiskerLeft
      ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          R).rightOp.inverse ⋙
        FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeFunctor R S)
      (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        S).rightOp.unitIso.symm

/-- *Cartier duality commutes with base change*, naturally in the group scheme. -/
noncomputable def cartierDualBaseChangeNatIso :
    (baseChangeFunctor R S).op ⋙ cartierDualFunctor S ≅
      cartierDualFunctor R ⋙ baseChangeFunctor R S :=
  Functor.isoWhiskerRight (coordinateHopfAlgebraBaseChangeNatIso R S)
      ((FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor (k := S)).rightOp ⋙
        (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          S).functor) ≪≫
    Functor.isoWhiskerLeft
      (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).rightOp.inverse
      (Functor.isoWhiskerRight
        (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualNatIso R S).symm
        (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          S).functor) ≪≫
    Functor.isoWhiskerLeft
      ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          R).rightOp.inverse ⋙
        (FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor (k := R)).rightOp)
      (hopfSpecBaseChangeNatIso R S).symm

variable {R}

/-- The coordinate Hopf algebra of a base-changed group scheme is the scalar extension of its
coordinate Hopf algebra. -/
noncomputable abbrev coordinateHopfAlgebraBaseChangeIso
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    coordinateHopfAlgebra S ((baseChangeFunctor R S).obj G) ≅
      FiniteLocallyFreeBicommutativeHopfAlgCat.baseChange S (coordinateHopfAlgebra R G) :=
  (coordinateHopfAlgebraBaseChangeNatIso R S).app (op G)

/-- *Cartier duality commutes with base change*: the Cartier dual of a base-changed finite
locally free commutative affine group scheme is the base change of its Cartier dual. -/
noncomputable abbrev cartierDualBaseChangeIso
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    cartierDual S ((baseChangeFunctor R S).obj G) ≅
      (baseChangeFunctor R S).obj (cartierDual R G) :=
  (cartierDualBaseChangeNatIso R S).app (op G)

/-- *{name}`cartierDualBaseChangeIso` is the Hopf-level comparison
{name (full := TauCeti.FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso)}`baseChangeDualIso`
transported by {name}`Spec`.* Reading the Cartier dual through its coordinate Hopf algebra, the
comparison is finite dualization of {name}`coordinateHopfAlgebraBaseChangeIso` followed by
{name (full := TauCeti.FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso)}`baseChangeDualIso`,
and then the Hopf-spectrum base-change comparison. This is the identification that lets coherences
be proved without unfolding the whiskered definition. -/
theorem cartierDualBaseChangeIso_hom
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :
    (cartierDualBaseChangeIso S G).hom =
      (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          S).functor.map
        (FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap
          (coordinateHopfAlgebraBaseChangeIso S G).hom).op ≫
      (finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          S).functor.map
        (FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualIso S
          (coordinateHopfAlgebra R G)).hom.op ≫
      ((hopfSpecBaseChangeNatIso R S).app
        (op (FiniteLocallyFreeBicommutativeHopfAlgCat.dual (coordinateHopfAlgebra R G)))).inv := by
  rw [← FiniteLocallyFreeBicommutativeHopfAlgCat.baseChangeDualNatIso_inv_app]
  rfl

end FiniteLocallyFreeCommAffineGroupSchemeCat

end TauCeti
