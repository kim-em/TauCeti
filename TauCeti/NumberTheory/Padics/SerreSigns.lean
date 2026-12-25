/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.IntUnitsPower
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import TauCeti.NumberTheory.Padics.PrincipalUnits
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.NumberTheory.Padics.DyadicUnits
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Serre's sign functions on $`\mathbb{Z}_2^x` and the square classes of $`2`-adic units

For a unit $`u` of $`\mathbb{Z}_2`, Serre (_A Course in Arithmetic_, Chapter I, §3.2) puts

* $`\varepsilon(u) = (u - 1)/2 \bmod 2`, and
* $`\omega(u) = (u^2 - 1)/8 \bmod 2`.

Both depend only on $`u \bmod 8`: on the odd residues $`1, 3, 5, 7` they take the values
$`\varepsilon = 0, 1, 0, 1` and $`\omega = 0, 1, 1, 0`. They are the {lean}`ZMod 2`-valued
logarithms of the characters {name}`ZMod.χ₄` and {name}`ZMod.χ₈` of Mathlib, and they are the
exponents in Serre's closed formula for the Hilbert symbol over $`\mathbb{Q}_2`.

The point of $`\varepsilon` and $`\omega` is that together they classify $`2`-adic units up to
squares. A unit is the square of a unit exactly when it is $`1 \bmod 8`, and every unit $`u`
satisfies

$`u = (-1)^{\varepsilon}(u) \cdot 5^{\omega}(u) \cdot w^2`

for some unit $`w`. Read in $`\mathbb{Q}_2`, a unit of $`\mathbb{Z}_2` is a square of
$`\mathbb{Q}_2` exactly when it is $`1 \bmod 8`.

## Main definitions

* {forward}`TauCeti.serreEps`: Serre's $`\varepsilon : \mathbb{Z}_2^\times \to \mathbb{Z}/2`.
* {forward}`TauCeti.serreOmega`: Serre's $`\omega : \mathbb{Z}_2^\times \to \mathbb{Z}/2`.

## Main results

* {forward}`TauCeti.serreEps_eq_one_iff`, {forward}`TauCeti.serreOmega_eq_one_iff` (and the
  variants {forward}`TauCeti.serreEps_eq_zero_iff`, {forward}`TauCeti.serreOmega_eq_zero_iff`):
  the values of $`\varepsilon` and $`\omega` in terms of $`u \bmod 8`.
* {forward}`TauCeti.serreEps_eq_natCast_div_two_of_coe_eq_natCast`:
  $`\varepsilon(m) = (m - 1)/2 \bmod 2` for a natural number $`m` that is a unit of $`\mathbb{Z}_2`.
* {forward}`TauCeti.serreEps_eq_intCast_of_coe_eq_intCast`,
  {forward}`TauCeti.serreOmega_eq_intCast_of_coe_eq_intCast`: $`\varepsilon(m) = (m - 1)/2 \bmod 2`
  and $`\omega(m) = (m^2 - 1)/8 \bmod 2` for an integer $`m` that is a unit of $`\mathbb{Z}_2`.
* {forward}`TauCeti.serreEps_mul`, {forward}`TauCeti.serreOmega_mul`: $`\varepsilon` and $`\omega`
  are homomorphisms to the additive group {lean}`ZMod 2`; {forward}`TauCeti.serreEps_pow`,
  {forward}`TauCeti.serreOmega_pow` are the power forms.
* {forward}`TauCeti.coe_neg_one_uzpow_serreEps`, {forward}`TauCeti.coe_neg_one_uzpow_serreOmega`:
  $`(-1)^{\varepsilon}(u)` is $`\chi_4(u \bmod 4)` and $`(-1)^{\omega}(u)` is $`\chi_8(u \bmod 8)`.
* {forward}`TauCeti.serreEps_eq_zero_and_serreOmega_eq_zero_iff`: $`\varepsilon(u) = \omega(u) = 0`
  exactly when $`u \equiv 1 \bmod 8`.
* {forward}`TauCeti.exists_eq_neg_one_pow_mul_five_pow_mul_sq`:
  $`u = (-1)^{\varepsilon}(u) \cdot 5^{\omega}(u) \cdot w^2`.
* {forward}`TauCeti.isSquare_coe_iff_mem_unitsPrincipal_three`: a unit of $`\mathbb{Z}_2` is a
  square in $`\mathbb{Q}_2` exactly when it lies in $`U^3 = 1 + 8\mathbb{Z}_2`, and
  {forward}`TauCeti.isSquare_iff_serreEps_eq_zero_and_serreOmega_eq_zero` exactly when
  $`\varepsilon(u) = \omega(u) = 0`. For instance, $`-15` is a square in $`\mathbb{Q}_2`
  ({forward}`TauCeti.isSquare_neg_fifteen_padicTwo`).

## References

* J.-P. Serre, _A Course in Arithmetic_, Chapter I, §3.2, Chapter II, §3.3, and Chapter III,
  §1.2.
-/

public section

open PadicInt (isUnit_iff_toZModPow_three_mul_self)

namespace TauCeti

/-- Serre's $`\varepsilon(u) = (u - 1)/2 \bmod 2` for a unit {lean}`u` of $`\mathbb{Z}_2`, read off
$`u \bmod 8`. On the odd residues $`1, 3, 5, 7` it takes the values $`0, 1, 0, 1`. -/
noncomputable def serreEps (u : ℤ_[2]ˣ) : ZMod 2 :=
  if PadicInt.toZModPow 3 (u : ℤ_[2]) = 3 ∨ PadicInt.toZModPow 3 (u : ℤ_[2]) = 7 then 1 else 0

/-- Serre's $`\omega(u) = (u^2 - 1)/8 \bmod 2` for a unit {lean}`u` of $`\mathbb{Z}_2`, read off
$`u \bmod 8`. On the odd residues $`1, 3, 5, 7` it takes the values $`0, 1, 1, 0`. -/
noncomputable def serreOmega (u : ℤ_[2]ˣ) : ZMod 2 :=
  if PadicInt.toZModPow 3 (u : ℤ_[2]) = 3 ∨ PadicInt.toZModPow 3 (u : ℤ_[2]) = 5 then 1 else 0

/-- $`\varepsilon` is a homomorphism from $`\mathbb{Z}_2^x` to the additive group {lean}`ZMod 2`. -/
theorem serreEps_mul (u v : ℤ_[2]ˣ) : serreEps (u * v) = serreEps u + serreEps v := by
  have key : ∀ x x' : ZMod (2 ^ 3), x * x = 1 → x' * x' = 1 →
      (if x * x' = 3 ∨ x * x' = 7 then (1 : ZMod 2) else 0) =
        (if x = 3 ∨ x = 7 then 1 else 0) + (if x' = 3 ∨ x' = 7 then 1 else 0) := by
    decide
  simpa only [serreEps, Units.val_mul, map_mul] using
    key _ _ (isUnit_iff_toZModPow_three_mul_self.mp u.isUnit)
      (isUnit_iff_toZModPow_three_mul_self.mp v.isUnit)

/-- $`\omega` is a homomorphism from $`\mathbb{Z}_2^x` to the additive group {lean}`ZMod 2`. -/
theorem serreOmega_mul (u v : ℤ_[2]ˣ) : serreOmega (u * v) = serreOmega u + serreOmega v := by
  have key : ∀ x x' : ZMod (2 ^ 3), x * x = 1 → x' * x' = 1 →
      (if x * x' = 3 ∨ x * x' = 5 then (1 : ZMod 2) else 0) =
        (if x = 3 ∨ x = 5 then 1 else 0) + (if x' = 3 ∨ x' = 5 then 1 else 0) := by
    decide
  simpa only [serreOmega, Units.val_mul, map_mul] using
    key _ _ (isUnit_iff_toZModPow_three_mul_self.mp u.isUnit)
      (isUnit_iff_toZModPow_three_mul_self.mp v.isUnit)

/-- $`\varepsilon(u) = 1` exactly when {lean}`u` is $`3` or $`7` modulo $`8`. -/
theorem serreEps_eq_one_iff (u : ℤ_[2]ˣ) :
    serreEps u = 1 ↔
      PadicInt.toZModPow 3 (u : ℤ_[2]) = 3 ∨ PadicInt.toZModPow 3 (u : ℤ_[2]) = 7 := by
  unfold serreEps
  split_ifs with h <;> simp [h]

/-- $`\varepsilon(u) = 0` exactly when {lean}`u` is $`1` or $`5` modulo $`8`. -/
theorem serreEps_eq_zero_iff (u : ℤ_[2]ˣ) :
    serreEps u = 0 ↔
      PadicInt.toZModPow 3 (u : ℤ_[2]) = 1 ∨ PadicInt.toZModPow 3 (u : ℤ_[2]) = 5 := by
  have key : ∀ x : ZMod (2 ^ 3), x * x = 1 →
      ((if x = 3 ∨ x = 7 then (1 : ZMod 2) else 0) = 0 ↔ x = 1 ∨ x = 5) := by
    decide
  exact key _ (isUnit_iff_toZModPow_three_mul_self.mp u.isUnit)

/-- $`\omega(u) = 1` exactly when {lean}`u` is $`3` or $`5` modulo $`8`. -/
theorem serreOmega_eq_one_iff (u : ℤ_[2]ˣ) :
    serreOmega u = 1 ↔
      PadicInt.toZModPow 3 (u : ℤ_[2]) = 3 ∨ PadicInt.toZModPow 3 (u : ℤ_[2]) = 5 := by
  unfold serreOmega
  split_ifs with h <;> simp [h]

/-- $`\omega(u) = 0` exactly when {lean}`u` is $`1` or $`7` modulo $`8`. -/
theorem serreOmega_eq_zero_iff (u : ℤ_[2]ˣ) :
    serreOmega u = 0 ↔
      PadicInt.toZModPow 3 (u : ℤ_[2]) = 1 ∨ PadicInt.toZModPow 3 (u : ℤ_[2]) = 7 := by
  have key : ∀ x : ZMod (2 ^ 3), x * x = 1 →
      ((if x = 3 ∨ x = 5 then (1 : ZMod 2) else 0) = 0 ↔ x = 1 ∨ x = 7) := by
    decide
  exact key _ (isUnit_iff_toZModPow_three_mul_self.mp u.isUnit)

/-- $`5` is a unit of $`\mathbb{Z}_2`. -/
theorem isUnit_five_padicInt : IsUnit (5 : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff]
  exact_mod_cast PadicInt.norm_natCast_eq_one_iff.mpr (by norm_num)

/-- $`\varepsilon(5) = 0`, for the unit $`5` of $`\mathbb{Z}_2`. -/
theorem serreEps_eq_zero_of_coe_eq_five {u : ℤ_[2]ˣ} (hu : (u : ℤ_[2]) = 5) :
    serreEps u = 0 := by
  have h : ¬((5 : ZMod (2 ^ 3)) = 3 ∨ (5 : ZMod (2 ^ 3)) = 7) := by decide
  simp [serreEps, hu, map_ofNat, h]

/-- A property {lean}`P` of the residue modulo $`8` of a unit $`u = m` of $`\mathbb{Z}_2` and of
{lean}`m % 8` holds once it holds for every residue $`r < 8` that is a unit modulo $`8`. -/
private theorem toZModPow_three_emod_cases {u : ℤ_[2]ˣ} {m : ℤ} (hu : (u : ℤ_[2]) = m)
    (P : ZMod (2 ^ 3) → ℤ → Prop) (h : ∀ r : ℕ, r < 8 → (r : ZMod (2 ^ 3)) * r = 1 → P r r) :
    P (PadicInt.toZModPow 3 (u : ℤ_[2])) (m % 8) := by
  have hunit := isUnit_iff_toZModPow_three_mul_self.mp u.isUnit
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg m (by norm_num : (8 : ℤ) ≠ 0))
  rw [hu, map_intCast, ← ZMod.intCast_mod m (2 ^ 3)] at hunit ⊢
  norm_num only [Nat.cast_pow, Nat.cast_ofNat] at hunit ⊢
  rw [hr, Int.cast_natCast] at hunit ⊢
  exact h r (by omega) hunit

/-- $`\varepsilon(m) = (m - 1)/2 \bmod 2` for a unit of $`\mathbb{Z}_2` that is an integer
{lean}`m`. -/
theorem serreEps_eq_intCast_of_coe_eq_intCast {u : ℤ_[2]ˣ} {m : ℤ} (hu : (u : ℤ_[2]) = m) :
    serreEps u = (((m - 1) / 2 : ℤ) : ZMod 2) := by
  have h2 : (((m - 1) / 2 : ℤ) : ZMod 2) = (((m % 8 - 1) / 2 : ℤ) : ZMod 2) :=
    (ZMod.intCast_eq_intCast_iff' _ _ 2).2 (by omega)
  rw [serreEps, h2]
  exact toZModPow_three_emod_cases hu
    (fun x r ↦ (if x = 3 ∨ x = 7 then (1 : ZMod 2) else 0) = (((r - 1) / 2 : ℤ) : ZMod 2))
    (by decide)

/-- $`\varepsilon(m) = \lfloor m/2 \rfloor \bmod 2` for a unit of $`\mathbb{Z}_2` that is a natural
number {lean}`m`; as {lean}`m` is odd, this is Serre's $`(m - 1)/2 \bmod 2`. -/
theorem serreEps_eq_natCast_div_two_of_coe_eq_natCast {u : ℤ_[2]ˣ} {m : ℕ}
    (hu : (u : ℤ_[2]) = m) :
    serreEps u = ((m / 2 : ℕ) : ZMod 2) := by
  have hodd : ¬2 ∣ m := PadicInt.isUnit_natCast_iff.1 (hu ▸ u.isUnit)
  rw [serreEps_eq_intCast_of_coe_eq_intCast (m := m) (by exact_mod_cast hu),
    show ((m : ℤ) - 1) / 2 = ((m / 2 : ℕ) : ℤ) by omega, Int.cast_natCast]

/-- $`\omega(5) = 1`, for the unit $`5` of $`\mathbb{Z}_2`. -/
theorem serreOmega_eq_one_of_coe_eq_five {u : ℤ_[2]ˣ} (hu : (u : ℤ_[2]) = 5) :
    serreOmega u = 1 := by
  simp [serreOmega, hu, map_ofNat]

/-- $`\omega(m) = (m^2 - 1)/8 \bmod 2` for a unit of $`\mathbb{Z}_2` that is an integer {lean}`m`.
-/
theorem serreOmega_eq_intCast_of_coe_eq_intCast {u : ℤ_[2]ˣ} {m : ℤ} (hu : (u : ℤ_[2]) = m) :
    serreOmega u = (((m ^ 2 - 1) / 8 : ℤ) : ZMod 2) := by
  -- Writing `m = 8 q + r`, `(m² − 1)/8 = (r² − 1)/8 + 2 (4 q² + q r)`.
  have h2 : (((m ^ 2 - 1) / 8 : ℤ) : ZMod 2) = ((((m % 8) ^ 2 - 1) / 8 : ℤ) : ZMod 2) := by
    have hm : m ^ 2 - 1 = ((m % 8) ^ 2 - 1) + 2 * (4 * (m / 8) ^ 2 + m / 8 * (m % 8)) * 8 := by
      conv_lhs => rw [← Int.emod_add_mul_ediv m 8]
      ring
    rw [hm, Int.add_mul_ediv_right _ _ (by norm_num)]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).2 ⟨-(4 * (m / 8) ^ 2 + m / 8 * (m % 8)),
      by ring⟩
  rw [serreOmega, h2]
  exact toZModPow_three_emod_cases hu
    (fun x r ↦ (if x = 3 ∨ x = 5 then (1 : ZMod 2) else 0) = (((r ^ 2 - 1) / 8 : ℤ) : ZMod 2))
    (by decide)

/-- $`\varepsilon(1) = 0`. -/
@[simp]
theorem serreEps_one : serreEps 1 = 0 := by
  have h : ¬((1 : ZMod (2 ^ 3)) = 3 ∨ (1 : ZMod (2 ^ 3)) = 7) := by decide
  simp [serreEps, h]

/-- $`\omega(1) = 0`. -/
@[simp]
theorem serreOmega_one : serreOmega 1 = 0 := by
  have h : ¬((1 : ZMod (2 ^ 3)) = 3 ∨ (1 : ZMod (2 ^ 3)) = 5) := by decide
  simp [serreOmega, h]

/-- $`\varepsilon(u^n) = n \varepsilon(u)`. -/
theorem serreEps_pow (u : ℤ_[2]ˣ) (n : ℕ) : serreEps (u ^ n) = n • serreEps u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, serreEps_mul, ih, succ_nsmul]

/-- $`\omega(u^n) = n \omega(u)`. -/
theorem serreOmega_pow (u : ℤ_[2]ˣ) (n : ℕ) : serreOmega (u ^ n) = n • serreOmega u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, serreOmega_mul, ih, succ_nsmul]

/-- $`\varepsilon(-1) = 1`. -/
@[simp]
theorem serreEps_neg_one : serreEps (-1) = 1 := by
  have h : (-1 : ZMod (2 ^ 3)) = 7 := by decide
  simp [serreEps, h]

/-- $`\omega(-1) = 0`. -/
@[simp]
theorem serreOmega_neg_one : serreOmega (-1) = 0 := by
  have h : ¬((-1 : ZMod (2 ^ 3)) = 3 ∨ (-1 : ZMod (2 ^ 3)) = 5) := by decide
  simp [serreOmega, h]

/-- The sign $`(-1)^{\varepsilon}(u)` is Mathlib's character $`\chi_4` of $`u \bmod 4`. -/
theorem coe_neg_one_uzpow_serreEps (u : ℤ_[2]ˣ) :
    (((-1 : ℤˣ) ^ serreEps u : ℤˣ) : ℤ) = ZMod.χ₄ (PadicInt.toZModPow 2 (u : ℤ_[2])) := by
  have key : ∀ x : ZMod (2 ^ 3), x * x = 1 →
      (((-1 : ℤˣ) ^ (if x = 3 ∨ x = 7 then (1 : ZMod 2) else 0) : ℤˣ) : ℤ) =
        ZMod.χ₄ (ZMod.castHom (pow_dvd_pow 2 (by norm_num : 2 ≤ 3)) (ZMod (2 ^ 2)) x) := by
    decide
  rw [← PadicInt.cast_toZModPow 2 3 (by norm_num)]
  exact key _ (isUnit_iff_toZModPow_three_mul_self.mp u.isUnit)

/-- The sign $`(-1)^{\omega}(u)` is Mathlib's character $`\chi_8` of $`u \bmod 8`. -/
theorem coe_neg_one_uzpow_serreOmega (u : ℤ_[2]ˣ) :
    (((-1 : ℤˣ) ^ serreOmega u : ℤˣ) : ℤ) = ZMod.χ₈ (PadicInt.toZModPow 3 (u : ℤ_[2])) := by
  have key : ∀ x : ZMod (2 ^ 3), x * x = 1 →
      (((-1 : ℤˣ) ^ (if x = 3 ∨ x = 5 then (1 : ZMod 2) else 0) : ℤˣ) : ℤ) = ZMod.χ₈ x := by
    decide
  exact key _ (isUnit_iff_toZModPow_three_mul_self.mp u.isUnit)

/-- $`\varepsilon` and $`\omega` both vanish exactly on the units $`U^3` that are $`1 \bmod 8`,
which are the squares of $`\mathbb{Z}_2^x` by
{name}`TauCeti.unitsPrincipal_three_eq_range_powMonoidHom_two`. -/
theorem serreEps_eq_zero_and_serreOmega_eq_zero_iff (u : ℤ_[2]ˣ) :
    serreEps u = 0 ∧ serreOmega u = 0 ↔ u ∈ unitsPrincipal 2 3 := by
  have key : ∀ x : ZMod (2 ^ 3), x * x = 1 →
      ((if x = 3 ∨ x = 7 then (1 : ZMod 2) else 0) = 0 ∧
        (if x = 3 ∨ x = 5 then (1 : ZMod 2) else 0) = 0 ↔ x = 1) := by
    decide
  rw [mem_unitsPrincipal_iff_toZModPow]
  exact key _ (isUnit_iff_toZModPow_three_mul_self.mp u.isUnit)

/-- *The square classes of $`\mathbb{Z}_2^x`.* Every unit {lean}`u` of $`\mathbb{Z}_2` is
$`(-1)^{\varepsilon}(u) \cdot 5^{\omega}(u)` times the square of a unit. -/
theorem exists_eq_neg_one_pow_mul_five_pow_mul_sq (u : ℤ_[2]ˣ) :
    ∃ w : ℤ_[2]ˣ, (u : ℤ_[2]) = (-1) ^ (serreEps u).val * 5 ^ (serreOmega u).val * w ^ 2 := by
  set r : ℤ_[2] := (-1) ^ (serreEps u).val * 5 ^ (serreOmega u).val
  have key : ∀ x : ZMod (2 ^ 3), x * x = 1 →
      x = (-1) ^ (if x = 3 ∨ x = 7 then (1 : ZMod 2) else 0).val *
        5 ^ (if x = 3 ∨ x = 5 then (1 : ZMod 2) else 0).val := by
    decide
  -- `u` and `r` have the same residue modulo `8`, so `u r⁻¹ ∈ U^(3)` is a square.
  have hres : PadicInt.toZModPow 3 (u : ℤ_[2]) = PadicInt.toZModPow 3 r := by
    simpa [r, serreEps, serreOmega, map_ofNat] using
      key _ (isUnit_iff_toZModPow_three_mul_self.mp u.isUnit)
  obtain ⟨w, hw, hw'⟩ := PadicInt.exists_eq_sq_mul_of_toZModPow_three_eq u.isUnit hres.symm
  exact ⟨hw.unit, by simp [hw', mul_comm]⟩

/-- *Squares of $`2`-adic units in $`\mathbb{Q}_2`.* A unit of $`\mathbb{Z}_2` is a square in
$`\mathbb{Q}_2` exactly when it is $`1 \bmod 8`. -/
theorem isSquare_coe_iff_mem_unitsPrincipal_three (u : ℤ_[2]ˣ) :
    IsSquare ((u : ℤ_[2]) : ℚ_[2]) ↔ u ∈ unitsPrincipal 2 3 := by
  constructor
  · rintro ⟨b, hb⟩
    have hb1 : ‖b‖ = 1 := by
      have h : ‖b‖ * ‖b‖ = 1 := by
        rw [← norm_mul, ← hb, ← PadicInt.norm_def, PadicInt.norm_units]
      nlinarith [norm_nonneg b]
    have hc : (u : ℤ_[2]) = PadicInt.mkUnits hb1 * PadicInt.mkUnits hb1 :=
      PadicInt.ext (by push_cast [PadicInt.mkUnits_eq]; exact hb)
    have key : ∀ x z : ZMod (2 ^ 3), x * x = 1 → z * z = x → x = 1 := by decide
    rw [mem_unitsPrincipal_iff_toZModPow]
    exact key _ _ (isUnit_iff_toZModPow_three_mul_self.mp u.isUnit) (by rw [hc, map_mul])
  · intro hu
    rw [unitsPrincipal_three_eq_range_powMonoidHom_two] at hu
    obtain ⟨w, rfl⟩ := hu
    exact ⟨w, by simp [pow_two]⟩

/-- $`-15` is a square in $`\mathbb{Q}_2`, since it is $`1 \bmod 8`. -/
theorem isSquare_neg_fifteen_padicTwo : IsSquare (-15 : ℚ_[2]) := by
  have hu : IsUnit (-15 : ℤ_[2]) := by
    refine IsUnit.neg ?_
    rw [PadicInt.isUnit_iff]
    exact_mod_cast PadicInt.norm_natCast_eq_one_iff.mpr (by norm_num)
  have h := (isSquare_coe_iff_mem_unitsPrincipal_three hu.unit).2
    (mem_unitsPrincipal_iff_toZModPow.2 (by rw [IsUnit.unit_spec, map_neg, map_ofNat]; decide))
  rw [IsUnit.unit_spec] at h
  exact_mod_cast h

/-- A unit {lean}`u` of $`\mathbb{Z}_2` is a square of $`\mathbb{Q}_2^x` exactly when
$`\varepsilon(u) = \omega(u) = 0`. -/
theorem isSquare_iff_serreEps_eq_zero_and_serreOmega_eq_zero {a : ℚ_[2]ˣ} {u : ℤ_[2]ˣ}
    (ha : (a : ℚ_[2]) = u) : IsSquare a ↔ serreEps u = 0 ∧ serreOmega u = 0 := by
  rw [← Units.isSquare_coe_iff, ha, isSquare_coe_iff_mem_unitsPrincipal_three,
    serreEps_eq_zero_and_serreOmega_eq_zero_iff]

end TauCeti
