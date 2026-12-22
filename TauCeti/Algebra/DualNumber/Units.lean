/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.Algebra.DualNumber.Map
import TauCeti.RingTheory.Extension.SquareZero.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Units of the dual numbers modulo scalars

Over a commutative ring $`R`, a dual number $`a + b\varepsilon` is a unit exactly when $`a` is, and
then $`a + b\varepsilon = a(1 + (b / a)\varepsilon)`. The infinitesimal units $`1 + c\varepsilon`
multiply by adding the coefficients $`c` ({name}`TauCeti.dualNumberUnit_mul`), so the map
$`a + b\varepsilon \mapsto b / a` is a homomorphism from the units of $`R[\varepsilon]` onto the
additive group of $`R` whose kernel is the group $`R^x` of scalar units. Hence

  $`R[\varepsilon]^\times / R^\times \simeq_{*} R`,

written multiplicatively, with inverse $`b \mapsto 1 + b\varepsilon`. This is the group $`1 + tR` of
principal units of the truncated polynomial ring $`R[t] / (t^2)`, which measures, for instance, the
units of $`R[t] / (t^2)` that do not come from $`R`.

The scalar and infinitesimal coordinates together split the full unit group.
The splitting commutes with ring homomorphisms on the coefficients.

## Main definitions

* {forward}`TauCeti.dualNumberUnitsQuotientEquiv` applied to $`R`: the isomorphism
  $`R[\varepsilon]^\times / R^\times \simeq_{*} \operatorname{Multiplicative}(R)`,
  $`a + b\varepsilon \mapsto b / a`.
* {forward}`TauCeti.dualNumberUnitsMulEquiv` applied to $`R`: the splitting
  $`a + b\varepsilon \mapsto (a, b/a)`.

## Main results

* {forward}`TauCeti.isMulCommutative_units_dualNumber`: the units of $`R[\varepsilon]` commute, so
  every subgroup of $`R[\varepsilon]^x` is normal.
* {forward}`TauCeti.dualNumber_fst_mul_fst_inv`: the scalar part of the inverse of a unit of
  $`R[\varepsilon]` is the inverse of its scalar part.
* {forward}`TauCeti.dualNumberUnitsQuotientEquiv_mk`: the class of a unit $`u` goes to
  $`\operatorname{snd}(u) \cdot \operatorname{fst}(u^{-1})`, which is $`b / a` for
  $`u = a + b\varepsilon`.
* {forward}`TauCeti.dualNumberUnitsQuotientEquiv_symm_apply`: the inverse sends $`b` to the class of
  $`1 + b\varepsilon`.
-/

public section

open TrivSqZeroExt

namespace TauCeti

/-- The units of the dual numbers over a commutative semiring commute. Instance search does not find
this through the commutative semiring structure of $`R[\varepsilon]` unaided, so it is recorded
here; it makes every subgroup of $`R[\varepsilon]^x` normal. -/
instance isMulCommutative_units_dualNumber {R : Type*} [CommSemiring R] :
    IsMulCommutative (DualNumber R)ˣ :=
  CommMagma.to_isCommutative (G := (DualNumber R)ˣ)

/-- The scalar part of the inverse of a unit of $`R[\varepsilon]` is the inverse of its scalar part.
-/
theorem dualNumber_fst_mul_fst_inv {R : Type*} [Semiring R] (u : (DualNumber R)ˣ) :
    fst (u : DualNumber R) * fst ((u⁻¹ : (DualNumber R)ˣ) : DualNumber R) = 1 := by
  rw [← fst_mul, Units.mul_inv, fst_one]

variable (R : Type*) [CommRing R]

/-- A unit of the dual numbers is the product of its scalar unit and a unique principal unit. -/
noncomputable def dualNumberUnitsMulEquiv : (DualNumber R)ˣ ≃* Rˣ × Multiplicative R :=
  (SquareZeroExtension.squareZeroSplitting R R R).unitsEquiv.symm.trans MulEquiv.prodComm

/-- The scalar component of the unit splitting is reduction modulo the infinitesimal. -/
@[simp]
theorem dualNumberUnitsMulEquiv_fst (u : (DualNumber R)ˣ) :
    (dualNumberUnitsMulEquiv R u).1 = Units.map (fstHom R R R : DualNumber R →* R) u := by
  have h := (SquareZeroExtension.squareZeroSplitting R R R).unitsEquiv_symm_apply_snd u
  rw [SquareZeroExtension.squareZero_π_toMonoidHom] at h
  exact h

/-- The underlying ring element of an inverse image under the unit splitting is
the product of the scalar unit and the principal unit. -/
@[simp]
theorem coe_dualNumberUnitsMulEquiv_symm_apply (a : Rˣ) (b : Multiplicative R) :
    ((dualNumberUnitsMulEquiv R).symm (a, b)).val =
      inl (a : R) * (dualNumberUnit b.toAdd).val := by
  -- Use the extension carrier to apply the unit equivalence before taking the value.
  change ((SquareZeroExtension.squareZeroSplitting R R R).unitsEquiv (b, a)).val = _
  simp only [SquareZeroExtension.Splitting.unitsEquiv_apply, Units.val_mul,
    SquareZeroExtension.val_oneAdd, Units.coe_map, SquareZeroExtension.squareZeroSplitting_toAlgHom,
    SquareZeroExtension.squareZero_ι, coe_dualNumberUnit]
  exact mul_comm _ _

/-- The infinitesimal component of $`a + b\varepsilon` is $`b/a`. -/
@[simp]
theorem dualNumberUnitsMulEquiv_snd (u : (DualNumber R)ˣ) :
    (dualNumberUnitsMulEquiv R u).2 = Multiplicative.ofAdd
      (snd (u : DualNumber R) * fst ((u⁻¹ : (DualNumber R)ˣ) : DualNumber R)) := by
  apply Multiplicative.toAdd.injective
  -- The extension carrier is definitionally the dual numbers; expose the product projection.
  change ((SquareZeroExtension.squareZeroSplitting R R R).unitsEquiv.symm u).1.toAdd = _
  have h := (SquareZeroExtension.squareZeroSplitting R R R).oneAdd_toAdd_unitsEquiv_symm_fst u
  rw [SquareZeroExtension.squareZeroSplitting_toAlgHom,
    SquareZeroExtension.squareZero_π_toMonoidHom] at h
  -- Coercion of a unit product is stated for a single fixed monoid instance.
  have hv : _ = (↑(u * (Units.map (inlAlgHom R R R : R →* DualNumber R)
      (Units.map (fstHom R R R : DualNumber R →* R) u))⁻¹) : DualNumber R) :=
    congrArg Units.val h
  rw [SquareZeroExtension.val_oneAdd, SquareZeroExtension.squareZero_ι,
    Units.val_mul, Units.coe_map_inv, Units.coe_map_inv] at hv
  have hs : ((1 : DualNumber R) + inr _).snd = _ :=
    congrArg (fun w : DualNumber R ↦ w.snd) hv
  simpa only [MonoidHom.coe_ofClass, inlAlgHom_apply, fstHom_apply,
    snd_add, snd_one, snd_inr, zero_add, DualNumber.snd_mul, snd_inl, fst_inl,
    mul_zero, add_zero, toAdd_ofAdd] using hs

/-- The inverse splitting on the additive factor produces the principal unit. -/
@[simp]
theorem dualNumberUnitsMulEquiv_symm_one_ofAdd (a : R) :
    (dualNumberUnitsMulEquiv R).symm (1, Multiplicative.ofAdd a) = dualNumberUnit a := by
  apply Units.ext
  simp

/-- The homomorphism $`a + b\varepsilon \mapsto b / a` from the units of $`R[\varepsilon]` to the
additive group of {lean}`R`. -/
private noncomputable def unitsSndMulFstInv : (DualNumber R)ˣ →* Multiplicative R :=
  (MonoidHom.snd _ _).comp (dualNumberUnitsMulEquiv R).toMonoidHom

private theorem unitsSndMulFstInv_apply (u : (DualNumber R)ˣ) :
    unitsSndMulFstInv R u = (dualNumberUnitsMulEquiv R u).2 := rfl

/-- The kernel of $`a + b\varepsilon \mapsto b / a` is the group of scalar units. -/
private theorem ker_unitsSndMulFstInv :
    (unitsSndMulFstInv R).ker =
      (Units.map (algebraMap R (DualNumber R) : R →* DualNumber R)).range := by
  ext u
  rw [MonoidHom.mem_ker, MonoidHom.mem_range, unitsSndMulFstInv_apply,
    dualNumberUnitsMulEquiv_snd]
  constructor
  · intro h
    have hsnd : snd (u : DualNumber R) = 0 := by
      have h' : snd (u : DualNumber R) * fst ((u⁻¹ : (DualNumber R)ˣ) : DualNumber R) = 0 :=
        congrArg Multiplicative.toAdd h
      simpa [mul_assoc, mul_comm (fst ((u⁻¹ : (DualNumber R)ˣ) : DualNumber R)),
        dualNumber_fst_mul_fst_inv] using congrArg (· * fst (u : DualNumber R)) h'
    refine ⟨Units.map (fstHom R R R : DualNumber R →* R) u, Units.ext ?_⟩
    ext
    · simp [algebraMap_eq_inl]
    · simp [algebraMap_eq_inl, hsnd]
  · rintro ⟨a, rfl⟩
    simp [algebraMap_eq_inl]

/-- $`b \mapsto 1 + b\varepsilon` is a right inverse of $`a + b\varepsilon \mapsto b / a`. -/
private theorem unitsSndMulFstInv_dualNumberUnit (b : Multiplicative R) :
    unitsSndMulFstInv R (dualNumberUnit b.toAdd) = b := by
  simp [unitsSndMulFstInv_apply]

/-- *The units of the dual numbers modulo the scalar units are the additive group of {lean}`R`.* The
class of a unit $`a + b\varepsilon` goes to $`b / a`, and the inverse sends $`b` to the class of
$`1 + b\varepsilon`. -/
noncomputable def dualNumberUnitsQuotientEquiv :
    (DualNumber R)ˣ ⧸ (Units.map (algebraMap R (DualNumber R) : R →* DualNumber R)).range ≃*
      Multiplicative R :=
  (QuotientGroup.quotientMulEquivOfEq (ker_unitsSndMulFstInv R).symm).trans
    (QuotientGroup.quotientKerEquivOfRightInverse _ _ (unitsSndMulFstInv_dualNumberUnit R))

/-- The class of a unit $`u = a + b\varepsilon` goes to $`b / a`, written as
$`\operatorname{snd}(u) \cdot \operatorname{fst}(u^{-1})`. -/
@[simp]
theorem dualNumberUnitsQuotientEquiv_mk (u : (DualNumber R)ˣ) :
    dualNumberUnitsQuotientEquiv R u = Multiplicative.ofAdd
      (snd (u : DualNumber R) * fst ((u⁻¹ : (DualNumber R)ˣ) : DualNumber R)) := by
  rw [dualNumberUnitsQuotientEquiv, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk,
    QuotientGroup.quotientKerEquivOfRightInverse_apply, QuotientGroup.kerLift_mk,
    unitsSndMulFstInv_apply, dualNumberUnitsMulEquiv_snd]

/-- The inverse of {name}`TauCeti.dualNumberUnitsQuotientEquiv` sends {lean}`b` to the class of
$`1 + b\varepsilon`. -/
@[simp]
theorem dualNumberUnitsQuotientEquiv_symm_apply (b : Multiplicative R) :
    (dualNumberUnitsQuotientEquiv R).symm b = dualNumberUnit b.toAdd := by
  rw [MulEquiv.symm_apply_eq, dualNumberUnitsQuotientEquiv_mk]
  simp

/-- The change from the constant equation {lean}`t` to the deformed equation $`t - \varepsilon u` on
an open where {lean}`t` is a unit multiplies by the principal unit $`1 - \varepsilon(u/t)`. -/
theorem inl_mul_dualNumberUnit_neg_mul_inv (t : Rˣ) (u : R) :
    inl (t : R) * (dualNumberUnit (-(u * ↑t⁻¹)) : DualNumber R) =
      inl (t : R) - inr u := by
  have ht : (t : R) * (u * ↑t⁻¹) = u := by
    rw [mul_left_comm, Units.mul_inv, mul_one]
  apply TrivSqZeroExt.ext
  · simp
  · simpa [DualNumber.snd_mul] using congrArg Neg.neg ht

/-- The scalar and infinitesimal coordinates commute with a ring homomorphism. -/
theorem _root_.RingHom.dualNumberUnitsMulEquiv_naturality {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (u : (DualNumber A)ˣ) :
    dualNumberUnitsMulEquiv B (Units.map f.toIntAlgHom.dualNumberMap.toRingHom.toMonoidHom u) =
      (Units.map f.toMonoidHom (dualNumberUnitsMulEquiv A u).1,
        Multiplicative.ofAdd (f (dualNumberUnitsMulEquiv A u).2.toAdd)) := by
  apply Prod.ext
  · apply Units.ext
    simp
  · simp [dualNumberUnitsMulEquiv_snd, ← map_inv]

end TauCeti
