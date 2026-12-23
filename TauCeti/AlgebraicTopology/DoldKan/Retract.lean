/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.DoldKan.EquivalencePseudoabelian
import scripts.DocRoles

set_option doc.verso true

/-!
# Normalized chains as a retract of the alternating face map complex

In an idempotent-complete preadditive category $`C` with finite coproducts, the pseudoabelian
Dold–Kan normalized chain functor {name}`CategoryTheory.Idempotents.DoldKan.N` is a retract of the
alternating face map complex functor {name}`AlgebraicTopology.alternatingFaceMapComplex` of $`C`,
cut out by the idempotent {name (full := AlgebraicTopology.DoldKan.PInfty)}`PInfty`.

This file defines the natural inclusion {forward}`CategoryTheory.Idempotents.DoldKan.inclusionN`,
the projection {forward}`CategoryTheory.Idempotents.DoldKan.PInftyToN`, the bundled retract
{forward}`CategoryTheory.Idempotents.DoldKan.retractN`, and the resulting chain homotopy equivalence
{forward}`CategoryTheory.Idempotents.DoldKan.homotopyEquivNAlternatingFaceMapComplex`.

## Main definitions and results

* {forward}`CategoryTheory.Idempotents.DoldKan.inclusionN`: inclusion
  $`N \longrightarrow \operatorname{alternatingFaceMapComplex}(C)`.
* {forward}`CategoryTheory.Idempotents.DoldKan.PInftyToN`: projection
  $`\operatorname{alternatingFaceMapComplex}(C) \longrightarrow N`.
* {forward}`CategoryTheory.Idempotents.DoldKan.retractN`:
  $`\operatorname{Retract}(N, \operatorname{alternatingFaceMapComplex}(C))`.
* {forward}`CategoryTheory.Idempotents.DoldKan.N_map_eq_inclusionN_comp_PInftyToN`,
  {forward}`CategoryTheory.Idempotents.DoldKan.PInfty_comp_alternatingFaceMapComplex_map_eq`:
  factorization of $`N(f)` and $`\operatorname{PInfty} \gg K(f)`.
* {forward}`CategoryTheory.Idempotents.DoldKan.homotopyEquivNAlternatingFaceMapComplex`: chain
  homotopy equivalence $`N(X) \simeq K[X]`.
* {forward}`CategoryTheory.Idempotents.DoldKan.N.fullyFaithful`: full faithfulness of $`N`.
* {forward}`CategoryTheory.SimplicialObject.quasiIso_N_map_iff`: a simplicial morphism induces a
  quasi-isomorphism on $`N` iff it does on alternating face map complexes.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicTopology AlgebraicTopology.DoldKan Idempotents

universe v u

namespace CategoryTheory.Idempotents.DoldKan

variable {C : Type u} [Category.{v} C] [Preadditive C] [IsIdempotentComplete C]
  [HasFiniteCoproducts C]

omit [HasFiniteCoproducts C] in
private lemma counitIso_hom_app_N₁_obj_f_comp_PInfty (X : SimplicialObject C) :
    ((toKaroubiEquivalence (ChainComplex C ℕ)).counitIso.hom.app (N₁.obj X)).f ≫ PInfty =
      ((toKaroubiEquivalence (ChainComplex C ℕ)).counitIso.hom.app (N₁.obj X)).f := by
  simpa [N₁_obj_p] using
    Karoubi.comp_p ((toKaroubiEquivalence (ChainComplex C ℕ)).counitIso.hom.app (N₁.obj X))

omit [HasFiniteCoproducts C] in
private lemma PInfty_comp_counitIso_inv_app_N₁_obj_f (X : SimplicialObject C) :
    PInfty ≫ ((toKaroubiEquivalence (ChainComplex C ℕ)).counitIso.inv.app (N₁.obj X)).f =
      ((toKaroubiEquivalence (ChainComplex C ℕ)).counitIso.inv.app (N₁.obj X)).f := by
  simpa [N₁_obj_p] using
    Karoubi.p_comp ((toKaroubiEquivalence (ChainComplex C ℕ)).counitIso.inv.app (N₁.obj X))

/-- The inclusion of the normalized chains $`N(X)` of the pseudoabelian Dold–Kan correspondence
into the alternating face map complex of $`X`, as the direct summand cut out by {name}`PInfty`. -/
def inclusionN : (N : SimplicialObject C ⥤ _) ⟶ alternatingFaceMapComplex C where
  app X := ((toKaroubiEquivalence (ChainComplex C ℕ)).counitIso.hom.app (N₁.obj X)).f
  naturality X Y f := by
    have h := congrArg Karoubi.Hom.f
      ((toKaroubiEquivalence (ChainComplex C ℕ)).counitIso.hom.naturality (N₁.map f))
    simp only [Karoubi.comp_f, Functor.comp_map, Functor.id_map, N₁_map_f,
      reassoc_of% (counitIso_hom_app_N₁_obj_f_comp_PInfty X)] at h; exact h

/-- The projection of the alternating face map complex of $`X` onto the normalized chains $`N(X)`
of the pseudoabelian Dold–Kan correspondence. -/
def PInftyToN : alternatingFaceMapComplex C ⟶ (N : SimplicialObject C ⥤ _) where
  app X := ((toKaroubiEquivalence (ChainComplex C ℕ)).counitIso.inv.app (N₁.obj X)).f
  naturality X Y f := by
    have h := congrArg Karoubi.Hom.f
      ((toKaroubiEquivalence (ChainComplex C ℕ)).counitIso.inv.naturality (N₁.map f))
    have hn : PInfty ≫ AlternatingFaceMapComplex.map f =
        AlternatingFaceMapComplex.map f ≫ PInfty := by
      have h := ((natTransPInfty C).naturality f).symm; simp only [natTransPInfty_app] at h; exact h
    simp only [Karoubi.comp_f, Functor.comp_map, Functor.id_map, N₁_map_f, hn, Category.assoc,
      PInfty_comp_counitIso_inv_app_N₁_obj_f Y] at h; exact h

/-- The normalized chains are a retract of the alternating face map complex. -/
@[reassoc (attr := simp)]
lemma inclusionN_app_comp_PInftyToN_app (X : SimplicialObject C) :
    inclusionN.app X ≫ PInftyToN.app X = 𝟙 (N.obj X) := by
  have h := congrArg Karoubi.Hom.f
    ((toKaroubiEquivalence (ChainComplex C ℕ)).counitIso.hom_inv_id_app (N₁.obj X))
  simp only [Karoubi.comp_f, Karoubi.id_f, Functor.comp_obj, toKaroubiEquivalence,
    Functor.asEquivalence_functor, toKaroubi_obj_p] at h; exact h

/-- The idempotent of the alternating face map complex cutting out the normalized chains is
{name}`PInfty`. -/
@[reassoc (attr := simp)]
lemma PInftyToN_app_comp_inclusionN_app (X : SimplicialObject C) :
    PInftyToN.app X ≫ inclusionN.app X = PInfty := by
  have h := congrArg Karoubi.Hom.f
    ((toKaroubiEquivalence (ChainComplex C ℕ)).counitIso.inv_hom_id_app (N₁.obj X))
  simp only [Karoubi.comp_f, Karoubi.id_f, Functor.id_obj, N₁_obj_p] at h; exact h

/-- The projection onto normalized chains is unchanged by first applying {name}`PInfty`. -/
@[reassoc (attr := simp)]
lemma PInfty_comp_PInftyToN_app (X : SimplicialObject C) :
    PInfty ≫ PInftyToN.app X = PInftyToN.app X := PInfty_comp_counitIso_inv_app_N₁_obj_f X

/-- Normalized chains are fixed by {name}`PInfty`. -/
@[reassoc (attr := simp)]
lemma inclusionN_app_comp_PInfty (X : SimplicialObject C) :
    inclusionN.app X ≫ PInfty = inclusionN.app X := counitIso_hom_app_N₁_obj_f_comp_PInfty X

/-- {lean}`N.map f` is obtained by restricting {lean}`(alternatingFaceMapComplex C).map f` to
normalized chains via {name}`inclusionN` and projecting back via {name}`PInftyToN`. -/
lemma N_map_eq_inclusionN_comp_PInftyToN {X Y : SimplicialObject C} (f : X ⟶ Y) :
    N.map f = inclusionN.app X ≫ (alternatingFaceMapComplex C).map f ≫ PInftyToN.app Y := by
  rw [PInftyToN.naturality, inclusionN_app_comp_PInftyToN_app_assoc]

/-- The projection {name}`PInfty` followed by {lean}`(alternatingFaceMapComplex C).map f` factors
through {lean}`N.map f` via {name}`PInftyToN` and {name}`inclusionN`. -/
lemma PInfty_comp_alternatingFaceMapComplex_map_eq {X Y : SimplicialObject C} (f : X ⟶ Y) :
    PInfty ≫ (alternatingFaceMapComplex C).map f =
      PInftyToN.app X ≫ N.map f ≫ inclusionN.app Y := by
  rw [inclusionN.naturality, PInftyToN_app_comp_inclusionN_app_assoc]

/-- The normalized chain functor is a retract of the alternating face map complex functor, with
inclusion {name}`CategoryTheory.Idempotents.DoldKan.inclusionN` and projection
{name}`CategoryTheory.Idempotents.DoldKan.PInftyToN`. -/
def retractN : Retract (N : SimplicialObject C ⥤ _) (alternatingFaceMapComplex C) where
  i := inclusionN
  r := PInftyToN
  retract := by ext X : 2; exact inclusionN_app_comp_PInftyToN_app X

/-- The inclusion of the normalized chains retract. -/
@[simp] lemma retractN_i : (retractN (C := C)).i = inclusionN := (rfl)

/-- The projection of the normalized chains retract. -/
@[simp] lemma retractN_r : (retractN (C := C)).r = PInftyToN := (rfl)

/-- In an idempotent-complete preadditive category with finite coproducts, the inclusion
{lean}`inclusionN.app X` and projection {lean}`PInftyToN.app X` form a chain homotopy equivalence
between the normalized chains {lean}`N.obj X` and the alternating face map complex $`K[X]`. -/
def homotopyEquivNAlternatingFaceMapComplex (X : SimplicialObject C) :
    HomotopyEquiv (N.obj X) ((alternatingFaceMapComplex C).obj X) where
  hom := inclusionN.app X
  inv := PInftyToN.app X
  homotopyHomInvId := Homotopy.ofEq (inclusionN_app_comp_PInftyToN_app X)
  homotopyInvHomId :=
    (Homotopy.ofEq (PInftyToN_app_comp_inclusionN_app X)).trans (homotopyPInftyToId X)

@[simp] lemma homotopyEquivNAlternatingFaceMapComplex_hom (X : SimplicialObject C) :
    (homotopyEquivNAlternatingFaceMapComplex X).hom = inclusionN.app X := (rfl)

@[simp] lemma homotopyEquivNAlternatingFaceMapComplex_inv (X : SimplicialObject C) :
    (homotopyEquivNAlternatingFaceMapComplex X).inv = PInftyToN.app X := (rfl)

/-- The pseudoabelian Dold–Kan normalized chain functor {name}`N` is fully faithful. -/
def N.fullyFaithful : (N (C := C)).FullyFaithful :=
  (equivalence (C := C)).fullyFaithfulFunctor.ofIso (CategoryTheory.eqToIso equivalence_functor)

/-- The pseudoabelian Dold–Kan normalized chain functor {name}`N` is full. -/
instance N.full : (N (C := C)).Full := N.fullyFaithful.full

/-- The pseudoabelian Dold–Kan normalized chain functor {name}`N` is faithful. -/
instance N.faithful : (N (C := C)).Faithful := N.fullyFaithful.faithful

end CategoryTheory.Idempotents.DoldKan

namespace CategoryTheory.SimplicialObject

open Idempotents.DoldKan

/-- A morphism $`f : X \longrightarrow Y` of simplicial objects in an idempotent-complete
preadditive category with finite coproducts and homology induces a quasi-isomorphism on normalized
chains {name}`Idempotents.DoldKan.N` if and only if it induces a quasi-isomorphism on alternating
face map complexes. -/
theorem quasiIso_N_map_iff {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteCoproducts C]
    [IsIdempotentComplete C] [CategoryWithHomology C] {X Y : SimplicialObject C} (f : X ⟶ Y) :
    QuasiIso (N.map f) ↔ QuasiIso ((alternatingFaceMapComplex C).map f) := by
  have : QuasiIso (inclusionN.app X) := (homotopyEquivNAlternatingFaceMapComplex X).quasiIso_hom
  have : QuasiIso (inclusionN.app Y) := (homotopyEquivNAlternatingFaceMapComplex Y).quasiIso_hom
  rw [← quasiIso_iff_comp_right (N.map f) (inclusionN.app Y), inclusionN.naturality f,
    quasiIso_iff_comp_left (inclusionN.app X) ((alternatingFaceMapComplex C).map f)]

end CategoryTheory.SimplicialObject
