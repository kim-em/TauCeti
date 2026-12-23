/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DistinctFiberProduct
public import TauCeti.AlgebraicGeometry.IdealSheaf.WidePullback
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Colimits
public import TauCeti.AlgebraicGeometry.NormalCrossings.Strict
public import TauCeti.AlgebraicGeometry.SmoothPair.AlgebraicChart.StrictNormalCrossings
import scripts.DocRoles

set_option doc.verso true

/-!
# Ordered distinct branch tuples for strict normal crossings divisors

Given a strict normal crossings datum $`C` of type {name}`AlgebraicGeometry.Scheme.SNCData` over
$`X`, let
{forward (full := AlgebraicGeometry.Scheme.SNCData.componentUnionToBase)}`componentUnionToBase` of
$`C` be the canonical finite unramified morphism from the disjoint union over $`i` of the subschemes
of the components of $`C` to $`X`. This file defines the scheme of ordered distinct branches of $`C`
(Deligne, _Théorie de Hodge II_, (3.1.4)).

## Main results

* {forward (full := AlgebraicGeometry.Scheme.SNCData.branchTupleIso)}`Scheme.SNCData.branchTupleIso`
  decomposes {forward (full := AlgebraicGeometry.Scheme.SNCData.branchTuple)}`branchTuple` of $`C`
  and $`J` into a coproduct of strata indexed by injections $`c` from $`J` into the index type of
  the components of $`C`. Its projection formulas identify the base map, each branch on a summand,
  and the action of forgetful maps.
* {forward (full := AlgebraicGeometry.Scheme.SNCData.isEmpty_branchTuple_of_card_lt)}`Scheme.SNCData.isEmpty_branchTuple_of_card_lt`
  gives emptiness when there are too few branches. For an algebraic chart with empty boundary, all
  nonempty tuple schemes are empty.
* {forward (full := AlgebraicGeometry.Scheme.SNCData.branchTupleEmptyIso)}`Scheme.SNCData.branchTupleEmptyIso`
  identifies the empty tuple scheme with the base.

## References
* P. Deligne, _Théorie de Hodge II_, Publ. Math. IHÉS 40 (1971), (3.1.4).
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.SNCData

variable {X : Scheme.{u}} (C : X.SNCData)

/-- The disjoint union of the components {lean}`fun i ↦ (C.comp i).subscheme` of {lean}`C`. -/
noncomputable abbrev componentUnion : Scheme.{u} := ∐ fun i : C.ι ↦ (C.comp i).subscheme

/-- The canonical morphism from the disjoint union of the components of {lean}`C` to {lean}`X`. -/
noncomputable abbrev componentUnionToBase : C.componentUnion ⟶ X :=
  Sigma.desc fun i : C.ι ↦ (C.comp i).subschemeι

instance : IsFinite C.componentUnionToBase := TauCeti.IsFinite.sigmaDesc fun _ ↦ inferInstance

instance : Unramified C.componentUnionToBase :=
  have : IsZariskiLocalAtSource @FormallyUnramified.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @FormallyUnramified.{u})
  have : FormallyUnramified C.componentUnionToBase := IsZariskiLocalAtSource.sigmaDesc fun _ ↦
    inferInstance
  ⟨⟩

/-- *Deligne's scheme $`\tilde{D}_J` of ordered {lean}`J`-tuples of distinct branches* of {lean}`C`.
-/
noncomputable abbrev branchTuple (J : Type) [Finite J] : Scheme.{u} :=
  distinctFiberProduct C.componentUnionToBase J

/-- The canonical finite unramified morphism {lean}`C.branchTuple J ⟶ X`. -/
noncomputable abbrev branchTupleToBase (J : Type) [Finite J] : C.branchTuple J ⟶ X :=
  distinctFiberProduct.base C.componentUnionToBase J

/-- The scheme of empty tuples of branches of {lean}`C` is isomorphic to the base {lean}`X`. -/
noncomputable def branchTupleEmptyIso (J : Type) [IsEmpty J] : C.branchTuple J ≅ X :=
  distinctFiberProductEmptyIso C.componentUnionToBase J

@[simp]
theorem branchTupleEmptyIso_hom (J : Type) [IsEmpty J] :
    (C.branchTupleEmptyIso J).hom = C.branchTupleToBase J :=
  distinctFiberProductEmptyIso_hom C.componentUnionToBase J

@[reassoc (attr := simp)]
theorem branchTupleEmptyIso_inv_toBase (J : Type) [IsEmpty J] :
    (C.branchTupleEmptyIso J).inv ≫ C.branchTupleToBase J = 𝟙 X :=
  distinctFiberProductEmptyIso_inv_base C.componentUnionToBase J

private noncomputable def stratumMapIso {J : Type} [Fintype J] (c : J ↪ C.ι) :
    (C.stratum (Finset.univ.map c)).subscheme ≅ (⨆ j : J, C.comp (c j)).subscheme :=
  have heq := C.stratum_univ_map c
  { hom := IdealSheafData.inclusion heq.ge
    inv := IdealSheafData.inclusion heq.le
    hom_inv_id := by simp
    inv_hom_id := by simp }

/-- *Stratum decomposition of {lean}`C.branchTuple J`*: the scheme of ordered {lean}`J`-tuples of
distinct branches is isomorphic to
{lean}`∐ fun c : J ↪ C.ι ↦ (C.stratum (Finset.univ.map c)).subscheme`. -/
noncomputable def branchTupleIso (J : Type) [Fintype J] :
    (∐ fun c : J ↪ C.ι ↦ (C.stratum (Finset.univ.map c)).subscheme) ≅ C.branchTuple J :=
  (Sigma.mapIso fun c : J ↪ C.ι ↦
    C.stratumMapIso c ≪≫ (IdealSheafData.widePullbackSubschemeIso fun j ↦ C.comp (c j)).symm) ≪≫
    distinctFiberProductSigmaIso (fun i : C.ι ↦ (C.comp i).subscheme)
      (fun i : C.ι ↦ (C.comp i).subschemeι) J

@[reassoc (attr := simp)]
theorem sigmaι_branchTupleIso_hom_toBase {J : Type} [Fintype J] (c : J ↪ C.ι) :
    Sigma.ι _ c ≫ (C.branchTupleIso J).hom ≫ C.branchTupleToBase J =
      (C.stratum (Finset.univ.map c)).subschemeι := by
  simp only [branchTupleIso, Iso.trans_hom, Category.assoc, Sigma.ι_mapIso_hom_assoc, Iso.symm_hom]
  rw [sigmaι_distinctFiberProductSigmaIso_hom_base
    (fun i : C.ι ↦ (C.comp i).subscheme) (fun i : C.ι ↦ (C.comp i).subschemeι) J c]
  simp [stratumMapIso]

@[reassoc (attr := simp)]
theorem sigmaι_branchTupleIso_hom_π {J : Type} [Fintype J] (c : J ↪ C.ι) (j : J) :
    Sigma.ι _ c ≫ (C.branchTupleIso J).hom ≫ distinctFiberProduct.π C.componentUnionToBase J j =
      IdealSheafData.inclusion
        (C.comp_le_stratum (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)) ≫
        Sigma.ι (fun i : C.ι ↦ (C.comp i).subscheme) (c j) := by
  simp only [branchTupleIso, Iso.trans_hom, Category.assoc, Sigma.ι_mapIso_hom_assoc, Iso.symm_hom]
  rw [sigmaι_distinctFiberProductSigmaIso_hom_π
    (fun i : C.ι ↦ (C.comp i).subscheme) (fun i : C.ι ↦ (C.comp i).subschemeι) J c j]
  simp [stratumMapIso]

/-- Forgetting branches along $`e : J' \hookrightarrow J` sends the {lean}`c`-stratum summand to the
{lean}`(e.trans c)`-stratum summand via the canonical inclusion of closed subschemes. -/
@[reassoc (attr := simp)]
theorem sigmaι_branchTupleIso_hom_map {J J' : Type} [Fintype J] [Fintype J']
    (e : J' ↪ J) (c : J ↪ C.ι) :
    Sigma.ι _ c ≫ (C.branchTupleIso J).hom ≫ distinctFiberProduct.map C.componentUnionToBase e =
      IdealSheafData.inclusion (C.stratum_univ_map_trans_le e c) ≫
        Sigma.ι (fun c' : J' ↪ C.ι ↦ (C.stratum (Finset.univ.map c')).subscheme) (e.trans c) ≫
        (C.branchTupleIso J').hom := by
  ext1
  · simp
  · simp only [Category.assoc, distinctFiberProduct.map_π, sigmaι_branchTupleIso_hom_π]
    rename_i j'
    have hle := C.stratum_univ_map_trans_le e c
    have hcomp : C.comp (c (e j')) ≤ C.stratum (Finset.univ.map (e.trans c)) :=
      C.comp_le_stratum (Finset.mem_map.mpr ⟨j', Finset.mem_univ _, rfl⟩)
    exact (IdealSheafData.inclusion_comp_assoc hcomp hle
      (Sigma.ι (fun i : C.ι ↦ (C.comp i).subscheme) (c (e j')))).symm

/-- When {lean}`Nat.card C.ι < Nat.card J`, there are no ordered {lean}`J`-tuples of distinct
branches of {lean}`C`. -/
theorem isEmpty_branchTuple_of_card_lt (J : Type) [Finite J]
    (hcard : Nat.card C.ι < Nat.card J) : IsEmpty (C.branchTuple J) :=
  isEmpty_distinctFiberProduct_sigmaDesc_of_card_lt _ _ J hcard

end AlgebraicGeometry.Scheme.SNCData

namespace TauCeti.SmoothPair

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.IdealSheafData

universe v

namespace AlgebraicChart

variable {K : Type*} [Field K] {R : CommRingCat.{v}} {σ : K →+* R} {I : Ideal R}
  (c : AlgebraicChart K σ I)

/-- For the empty divisor ($`r = 0`), {lean}`c.sncData.branchTuple J` is empty for nonempty
{lean}`J`. -/
theorem isEmpty_branchTuple_of_r_eq_zero (hr : c.r = 0) (J : Type) [Finite J] [Nonempty J] :
    IsEmpty (c.sncData.branchTuple J) := by
  apply c.sncData.isEmpty_branchTuple_of_card_lt J
  simpa only [Nat.card_eq_fintype_card, c.card_sncData_ι, hr] using (Nat.card_pos : 0 < Nat.card J)

end AlgebraicChart

end TauCeti.SmoothPair
