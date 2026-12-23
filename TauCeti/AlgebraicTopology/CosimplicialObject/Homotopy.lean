/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import TauCeti.AlgebraicTopology.AlternatingCofaceMapComplex
import scripts.DocRoles

set_option doc.verso true

/-!
# Cochain homotopies from simplicial homotopies of opposite cosimplicial objects

A cosimplicial object $`X` of a preadditive category $`C` is a simplicial object $`X^{\mathrm{op}}`
of $`C^{\mathrm{op}}`, and a morphism $`f : X \longrightarrow Y` of cosimplicial objects is a
morphism $`f^{\mathrm{op}} : Y^{\mathrm{op}} \longrightarrow X^{\mathrm{op}}`. A simplicial homotopy
from {name (full := CategoryTheory.NatTrans.op)}`NatTrans.op` $`f` to
{name (full := CategoryTheory.NatTrans.op)}`NatTrans.op` $`g` therefore consists of maps
$`Y([n + 1]) \longrightarrow X([n])` satisfying the simplicial homotopy identities read backwards.

This file shows that such a homotopy induces a cochain homotopy between the maps that $`f` and $`g`
induce on the alternating coface map complexes
({forward}`CategoryTheory.SimplicialObject.Homotopy.toCochainHomotopy`), so that $`f` and $`g` agree
on cohomology. It is obtained from Mathlib's chain homotopy of alternating face map complexes
{name}`CategoryTheory.SimplicialObject.Homotopy.toChainHomotopy` (F. Odermatt) in
$`C^{\mathrm{op}}`, through the opposite homotopy {name}`Homotopy.unop`, and the identification of
the alternating coface map complex of $`X` with the opposite of the alternating face map complex of
$`X^{\mathrm{op}}` ({forward}`AlgebraicTopology.alternatingCofaceMapComplexIsoUnop`).

This is how the singular cochains of a space with values in a local system, a cosimplicial
module, inherit homotopy invariance from the combinatorial homotopy of singular simplices.
-/

public section

noncomputable section

open CategoryTheory Opposite

open scoped Simplicial

universe v u

namespace AlgebraicTopology

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The alternating coface map complex of a cosimplicial object {lean}`X` is the opposite of the
alternating face map complex of the simplicial object {lean}`X.op` of $`C^{\mathrm{op}}`. The
components are identities. -/
def alternatingCofaceMapComplexIsoUnop (X : CosimplicialObject C) :
    (alternatingCofaceMapComplex C).obj X ≅
      ((alternatingFaceMapComplex Cᵒᵖ).obj X.op).unop :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) fun i j (hij : i + 1 = j) ↦ by
    subst hij
    -- The two complexes have the same terms only up to unfolding `HomologicalComplex.unop`, so
    -- the identities are removed by unification rather than by rewriting.
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    exact (congrArg Quiver.Hom.unop (alternatingFaceMapComplex_obj_d X.op i)).trans
      ((AlternatingCofaceMapComplex.d_eq_unop_d X i).symm.trans
        (alternatingCofaceMapComplex_obj_d X i).symm)

/-- The components of {name}`AlgebraicTopology.alternatingCofaceMapComplexIsoUnop` are identities.
-/
@[simp]
lemma alternatingCofaceMapComplexIsoUnop_hom_f (X : CosimplicialObject C) (n : ℕ) :
    (alternatingCofaceMapComplexIsoUnop X).hom.f n = 𝟙 _ := (rfl)

/-- The components of the inverse of {name}`AlgebraicTopology.alternatingCofaceMapComplexIsoUnop`
are identities. -/
@[simp]
lemma alternatingCofaceMapComplexIsoUnop_inv_f (X : CosimplicialObject C) (n : ℕ) :
    (alternatingCofaceMapComplexIsoUnop X).inv.f n = 𝟙 _ := (rfl)

/-- Under {name}`AlgebraicTopology.alternatingCofaceMapComplexIsoUnop`, the map of alternating
coface map complexes induced by $`f : X \longrightarrow Y` is the opposite of the map of alternating
face map complexes induced by {lean}`NatTrans.op f : Y.op ⟶ X.op`. -/
lemma alternatingCofaceMapComplex_map_eq_unop {X Y : CosimplicialObject C} (f : X ⟶ Y) :
    (alternatingCofaceMapComplex C).map f =
      (alternatingCofaceMapComplexIsoUnop X).hom ≫
        (HomologicalComplex.unopFunctor C (ComplexShape.down ℕ)).map
          ((alternatingFaceMapComplex Cᵒᵖ).map (NatTrans.op f)).op ≫
        (alternatingCofaceMapComplexIsoUnop Y).inv := by
  ext n
  -- Both components are `f.app ⦋n⦌`, between the identities of terms that agree only up to
  -- unfolding `HomologicalComplex.unop`, so the identities are removed by unification.
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end AlgebraicTopology

namespace CategoryTheory.SimplicialObject.Homotopy

open AlgebraicTopology

variable {C : Type u} [Category.{v} C] [Preadditive C] {X Y : CosimplicialObject C} {f g : X ⟶ Y}

/-- A simplicial homotopy from {lean}`NatTrans.op f` to {lean}`NatTrans.op g`, for morphisms
$`f g : X \longrightarrow Y` of cosimplicial objects, induces a cochain homotopy from the map of
alternating coface map complexes induced by {lean}`f` to the map induced by {lean}`g`. -/
def toCochainHomotopy (H : Homotopy (NatTrans.op f) (NatTrans.op g)) :
    _root_.Homotopy ((alternatingCofaceMapComplex C).map f)
      ((alternatingCofaceMapComplex C).map g) :=
  (_root_.Homotopy.ofEq (alternatingCofaceMapComplex_map_eq_unop f)).trans
    ((((H.toChainHomotopy.unop).compRight (alternatingCofaceMapComplexIsoUnop Y).inv).compLeft
      (alternatingCofaceMapComplexIsoUnop X).hom).trans
        (_root_.Homotopy.ofEq (alternatingCofaceMapComplex_map_eq_unop g).symm))

/-- The components of {name}`CategoryTheory.SimplicialObject.Homotopy.toCochainHomotopy` are the
opposites of the components of the chain homotopy
{name}`CategoryTheory.SimplicialObject.Homotopy.toChainHomotopy` in $`C^{\mathrm{op}}`. -/
lemma toCochainHomotopy_hom (H : Homotopy (NatTrans.op f) (NatTrans.op g)) (i j : ℕ) :
    H.toCochainHomotopy.hom i j = (H.toChainHomotopy.hom j i).unop := by
  simp only [toCochainHomotopy, _root_.Homotopy.trans_hom, _root_.Homotopy.ofEq_hom,
    _root_.Homotopy.compLeft_hom, _root_.Homotopy.compRight_hom, _root_.Homotopy.unop_hom,
    alternatingCofaceMapComplexIsoUnop_hom_f, alternatingCofaceMapComplexIsoUnop_inv_f,
    Pi.zero_apply, zero_add, add_zero]
  -- The identities are between terms that agree only up to unfolding `HomologicalComplex.unop`.
  exact (Category.id_comp _).trans (Category.comp_id _)

end CategoryTheory.SimplicialObject.Homotopy
