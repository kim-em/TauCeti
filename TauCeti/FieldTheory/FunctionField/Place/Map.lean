/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Transport of places along isomorphisms

A $`k`-algebra isomorphism $`e \colon F \simeq_{k\text{-alg}} F'` carries a place $`P` of $`F / k`
to the place {forward_lean (ns := TauCeti.Place)}`map e P` of $`F' / k` whose valuation is
$`v_P \circ e^{-1}`. Normalization is preserved because $`e` is bijective, and triviality on the
constants because $`e` commutes with the structure maps from $`k`. The construction is the one
behind the action of $`\operatorname{Aut}(F' / F)` on the places of $`F' / k`
({name (scope := "TauCeti.FieldTheory.FunctionField.Place.Extension.Galois")}`TauCeti.Place.instMulActionAlgEquiv`),
which it extends to isomorphisms between different fields; the two agree on automorphisms
({name (scope := "TauCeti.FieldTheory.FunctionField.Place.Extension.Galois")}`TauCeti.Place.smul_eq_map`).

## Main definitions

* {forward}`TauCeti.Place.map`: the place {forward_lean (ns := TauCeti.Place)}`map e P` of $`F'`
  obtained from a place $`P` of $`F` and an isomorphism $`e \colon F \simeq_{k\text{-alg}} F'`.
* {forward}`TauCeti.Place.mapEquiv`: the resulting bijection between the places of $`F` and those of
  $`F'`.

## Main results

* {forward}`TauCeti.Place.valuation_map_apply` and {forward}`TauCeti.Place.ord_map_apply`: $`e`
  carries the valuation and the order function of $`P` to those of
  {forward_lean (ns := TauCeti.Place)}`map e P`.
* {forward}`TauCeti.Place.integersEquivMap` and {forward}`TauCeti.Place.residueFieldEquivMap`: $`e`
  carries the valuation ring and the residue field of $`P` isomorphically onto those
  of {forward_lean (ns := TauCeti.Place)}`map e P`.
* {forward}`TauCeti.Place.degree_map`: transport preserves the degree of a place.
-/

public section

namespace TauCeti.Place

universe u v v'

variable {k : Type u} {F : Type v} {F' : Type v'}
variable [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

/-- *Transport of a place along an isomorphism*: the place {lean}`P.map e` of $`F' / k` whose
valuation is $`v_P \circ e^{-1}`, for a {lean}`k`-algebra isomorphism {lean}`e : F ≃ₐ[k] F'` and a
place {lean}`P` of $`F / k`. -/
def map (e : F ≃ₐ[k] F') (P : Place k F) : Place k F' where
  valuation := P.valuation.comap (e.symm : F' →+* F)
  valuation_surjective := fun y ↦ by
    obtain ⟨x, hx⟩ := P.valuation_surjective y
    exact ⟨e x, by simpa using hx⟩
  isTrivialOn :=
    { eq_one := fun c hc ↦ by
        rw [Valuation.comap_apply, RingHom.coe_coe, AlgEquiv.commutes]
        exact P.isTrivialOn.eq_one c hc }

variable (e : F ≃ₐ[k] F') (P : Place k F)

/-- *The defining property of transport*: the valuation of {lean}`P.map e` is the valuation of
{lean}`P` composed with $`e^{-1}`. -/
@[simp]
theorem valuation_map (x : F') : (P.map e).valuation x = P.valuation (e.symm x) := by rfl

/-- Transport moves the valuation along {lean}`e`. -/
theorem valuation_map_apply (x : F) : (P.map e).valuation (e x) = P.valuation x := by
  simp

/-- The order function of {lean}`P.map e` is the order function of {lean}`P` composed with
$`e^{-1}`. -/
@[simp]
theorem ord_map (x : F') : (P.map e).ord x = P.ord (e.symm x) := by
  rw [ord_def, ord_def, valuation_map]

/-- Transport moves the order function along {lean}`e`. -/
theorem ord_map_apply (x : F) : (P.map e).ord (e x) = P.ord x := by
  simp

/-- Membership in the valuation ring of {lean}`P.map e`, read off at {lean}`P`. -/
theorem mem_integers_map_iff {x : F'} : x ∈ (P.map e).integers ↔ e.symm x ∈ P.integers := by
  simp

/-- Transport along the identity is the identity. -/
@[simp]
theorem map_refl : P.map AlgEquiv.refl = P :=
  Place.ext (Valuation.ext fun _ ↦ rfl)

/-- Transport respects composition: transporting along {lean}`e` and then along {lean}`e'` is
transport along {lean}`e.trans e'`. -/
@[simp]
theorem map_map {F'' : Type*} [Field F''] [Algebra k F''] (e' : F' ≃ₐ[k] F'') :
    (P.map e).map e' = P.map (e.trans e') :=
  Place.ext (Valuation.ext fun _ ↦ rfl)

/-- Transport along {lean}`e.symm` undoes transport along {lean}`e`. -/
theorem map_symm_map : (P.map e).map e.symm = P := by
  rw [map_map, AlgEquiv.self_trans_symm, map_refl]

/-- Transport along {lean}`e` undoes transport along {lean}`e.symm`. -/
theorem map_map_symm (Q : Place k F') : (Q.map e.symm).map e = Q := by
  rw [map_map, AlgEquiv.symm_trans_self, map_refl]

/-- *Transport is a bijection* between the places of $`F / k` and those of $`F' / k`, with
inverse the transport along $`e^{-1}`. -/
def mapEquiv : Place k F ≃ Place k F' where
  toFun := map e
  invFun := map e.symm
  left_inv := map_symm_map e
  right_inv := map_map_symm e

@[simp]
theorem mapEquiv_apply : mapEquiv e P = P.map e := by rfl

@[simp]
theorem mapEquiv_symm_apply (Q : Place k F') : (mapEquiv e).symm Q = Q.map e.symm := by rfl

/-- *Transport of the valuation ring*: {lean}`e` carries the valuation ring of {lean}`P`
isomorphically onto the valuation ring of {lean}`P.map e`. -/
def integersEquivMap : P.integers ≃+* (P.map e).integers where
  toFun x := ⟨e x, (mem_integers_map_iff e P).mpr (by simp)⟩
  invFun y := ⟨e.symm y, (mem_integers_map_iff e P).mp y.property⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

@[simp]
theorem coe_integersEquivMap (x : P.integers) :
    ((integersEquivMap e P x : (P.map e).integers) : F') = e (x : F) := by rfl

@[simp]
theorem coe_integersEquivMap_symm (y : (P.map e).integers) :
    (((integersEquivMap e P).symm y : P.integers) : F) = e.symm (y : F') := by rfl

/-- {lean}`e` carries the constants of $`\mathcal{O}_P` to the constants of
{lean}`(P.map e).integers`. -/
@[simp]
theorem integersEquivMap_algebraMap (c : k) :
    integersEquivMap e P (algebraMap k P.integers c) = algebraMap k (P.map e).integers c :=
  Subtype.ext (by simp)

/-- *Transport of the residue field*: the {lean}`k`-algebra isomorphism
{lean}`P.ResidueField ≃ₐ[k] (P.map e).ResidueField` of residue fields induced by {lean}`e`. -/
noncomputable def residueFieldEquivMap : P.ResidueField ≃ₐ[k] (P.map e).ResidueField :=
  AlgEquiv.ofCommutes (e := IsLocalRing.ResidueField.mapEquiv (integersEquivMap e P)) fun c ↦ by
    simp only [IsScalarTower.algebraMap_apply k P.integers P.ResidueField,
      IsScalarTower.algebraMap_apply k (P.map e).integers (P.map e).ResidueField,
      IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ResidueField.mapEquiv_apply,
      IsLocalRing.ResidueField.map_residue, RingHom.coe_coe, integersEquivMap_algebraMap]

/-- The residue-field isomorphism of transport sends the residue of {lean}`x` at {lean}`P` to the
residue of {lean}`e x` at {lean}`P.map e`. -/
@[simp]
theorem residueFieldEquivMap_residue (x : P.integers) :
    residueFieldEquivMap e P (IsLocalRing.residue P.integers x) =
      IsLocalRing.residue (P.map e).integers (integersEquivMap e P x) := by
  simp only [residueFieldEquivMap, AlgEquiv.ofCommutes_apply,
    IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue, RingHom.coe_coe]

/-- *Transport preserves the degree of a place*: {lean}`e` identifies the residue fields of
{lean}`P` and {lean}`P.map e` as {lean}`k`-algebras. -/
@[simp]
theorem degree_map : (P.map e).degree = P.degree := by
  rw [degree_eq_finrank, degree_eq_finrank]
  exact (residueFieldEquivMap e P).toLinearEquiv.finrank_eq.symm

end TauCeti.Place
