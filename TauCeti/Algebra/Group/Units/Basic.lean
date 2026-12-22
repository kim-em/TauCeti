/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Group.Units.Equiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Units in monoids

This file lifts units in the range of a local monoid homomorphism to units of its source, and units
whose inverses also lie in the range of an injective monoid homomorphism. It also rewrites a
strictly negative integer power of a product $`a \cdot b` with $`a` a unit as an inverse monomial
with consecutive natural exponents, which lets the negative half of a bilateral sum over integer
powers be expressed as a sum over natural numbers without requiring a zero in the ambient monoid.
The nonnegative half is
{name (scope := "TauCeti.Algebra.Group.Pow")}`TauCeti.mul_pow_mul_eq_pow_succ_mul_pow` in
{module -checked}`TauCeti.Algebra.Group.Pow`.

## Main results

* {forward}`TauCeti.mem_range_iff_exists_units_map_eq`: a unit lies in the range of a local monoid
  homomorphism exactly when it is the image of a unit under {name}`Units.map`.
* {forward}`TauCeti.exists_units_map_eq_of_mem_range`: a unit which lies, together with its inverse,
  in the range of an injective monoid homomorphism is the image of a unit under {name}`Units.map`.
* {forward}`TauCeti.isUnit_of_isUnit_mul_of_isUnit_mul`: in any monoid, if $`y \cdot x` and
  $`x \cdot y` are both units, then $`x` is a unit.
* {forward}`TauCeti.map_pow_toNat_eq_val_zpow`: a monoid homomorphism sending $`r` to a unit $`u`
  sends {forward_lean (ns := TauCeti)}`fun {M : Type} [Monoid M] (r : M) (k : ℤ) => r ^ k.toNat` to
  $`u^k` for every integer $`k \ge 0`.
* {forward}`Units.map_inv_eq_mul_of_map_eq_mul`: a monoid morphism that sends a unit $`u` to
  $`A(u) \cdot B(u)` sends $`u^{-1}` to $`B(u^{-1}) \cdot A(u^{-1})`.
* {forward}`Units.mul_mul_inv_eq_iff_eq_of_commute`: for $`z` commuting with a unit $`u`, the
  conjugate of $`a` by $`u` equals $`z` exactly when $`a` does.
* {forward}`Units.map_coeHom_bijective`:
  {lean}`fun (M : Type) [Monoid M] => (Units.map (Units.coeHom M) : Mˣˣ →* Mˣ)` is bijective: it is
  the inverse of Mathlib's
  {lean}`fun (M : Type) [Monoid M] => (toUnits : Mˣ ≃* Mˣˣ)`.
* {forward}`Units.val_inv_mul_mul_mul_eq_one`: if $`(a : M) = z`, then
  $`(l \cdot a)^{-1} \cdot l \cdot z = 1`.
* {forward}`Units.val_inv_mul_mul_inv_mul_eq_one`: if $`(a : M) = z` and $`l^2 \cdot z = b`, then
  $`(l \cdot a)^{-1} \cdot l^{-1} \cdot b = 1`.
* {forward}`Units.smul_mul_inv_smul`: $`(c \cdot a) \cdot (c^{-1} \cdot b) = a \cdot b` for a unit
  $`c`.
* {forward}`Units.val_zpow_smul_val_zpow_smul`: successive scalar actions by integer powers of a
  unit combine by adding the exponents.
* {forward}`Units.mul_unit_mul_eq_iff_mul_inv_mul_eq`: in a Dedekind-finite monoid, for any unit
  $`K : M^x`, $`B \cdot K \cdot A = K \leftrightarrow A \cdot K^{-1} \cdot B = K^{-1}`.
* {forward}`Units.val_zpow_eq_pow_toNat`: for a nonnegative integer exponent $`a`,
  $`((u^a : M^x) : M)` equals $`(u : M)^{\operatorname{toNat}(a)}`.
* {forward}`Units.mul_zpow_mul_zpow`: multiplying two elements scaled on the right by integer powers
  of a unit $`x` moves the first power past the middle factor by conjugation.
* {forward}`IsUnit.mul_zpow_neg_natCast_succ_mul`: negative product powers give inverse monomials.
-/

public section

namespace TauCeti

/-- A unit in the range of a local monoid homomorphism comes from a unit of the source. -/
theorem mem_range_iff_exists_units_map_eq {M N F : Type*} [Monoid M] [Monoid N]
    [FunLike F M N] [MonoidHomClass F M N] (f : F) [IsLocalHom f] (u : Nˣ) :
    (u : N) ∈ Set.range f ↔ ∃ a : Mˣ, Units.map (f : M →* N) a = u :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨(IsUnit.of_map f a (ha ▸ u.isUnit)).unit, Units.ext (by simp [ha])⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, by simp [← ha]⟩⟩

/-- A unit which lies, together with its inverse, in the range of an injective monoid
homomorphism comes from a unit of the source. -/
theorem exists_units_map_eq_of_mem_range {M N F : Type*} [Monoid M] [Monoid N]
    [FunLike F M N] [MonoidHomClass F M N] {f : F} (hf : Function.Injective f) {u : Nˣ}
    (hu : (u : N) ∈ Set.range f) (hu' : ((u⁻¹ : Nˣ) : N) ∈ Set.range f) :
    ∃ a : Mˣ, Units.map (f : M →* N) a = u := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hu'
  exact ⟨⟨a, b, hf (by simp [ha, hb]), hf (by simp [ha, hb])⟩, Units.ext (by simpa using ha)⟩

/-- In any monoid, if both $`y \cdot x` and $`x \cdot y` are units, then {lean}`x` is a unit. -/
theorem isUnit_of_isUnit_mul_of_isUnit_mul {M : Type*} [Monoid M] {x y : M}
    (h₁ : IsUnit (y * x)) (h₂ : IsUnit (x * y)) : IsUnit x := by
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨v, hv⟩ := h₂
  exact isUnit_iff_exists_and_exists.2
    ⟨⟨y * ↑v⁻¹, by rw [← mul_assoc, ← hv, v.mul_inv]⟩,
     ⟨↑u⁻¹ * y, by rw [mul_assoc, ← hu, u.inv_mul]⟩⟩

/-- A monoid homomorphism sending {lean}`r` to the unit {lean}`u` sends the natural power
{lean}`r ^ k.toNat` to the integral power $`u^k`, for every integer $`k \ge 0`. -/
theorem map_pow_toNat_eq_val_zpow {M N F : Type*} [Monoid M] [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] (f : F) {r : M} {u : Nˣ} (h : f r = u) {k : ℤ} (hk : 0 ≤ k) :
    f (r ^ k.toNat) = ((u ^ k : Nˣ) : N) := by
  rw [map_pow, h, ← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_of_nonneg hk]

end TauCeti

namespace Units

/-- Conjugating by {lean}`b` and then by {lean}`a` gives conjugation by $`a \cdot b`. -/
theorem conj_conj {M : Type*} [Monoid M] (a b : Mˣ) (y : M) :
    a.val * (b.val * y * ↑(b⁻¹)) * ↑(a⁻¹) = (a * b).val * y * ↑((a * b)⁻¹) := by
  simp only [mul_inv_rev, Units.val_mul, mul_assoc]

/-- A monoid homomorphism maps a unit to another unit when it maps their values. -/
theorem map_eq_of_val_eq {A B G : Type*} [Monoid A] [Monoid B] [FunLike G A B]
    [MonoidHomClass G A B] {g : G} {u : Aˣ} {v : Bˣ} (h : g u = v) :
    Units.map (g : A →* B) u = v :=
  Units.ext (by simpa only [Units.coe_map, MonoidHom.coe_ofClass] using h)

/-- A monoid homomorphism sending a unit {lean}`u` to a unit {lean}`v` sends $`u^k` to $`v^k`. -/
theorem map_val_zpow {A B G : Type*} [Monoid A] [Monoid B] [FunLike G A B]
    [MonoidHomClass G A B] {g : G} {u : Aˣ} {v : Bˣ} (h : g u = v) (k : ℤ) :
    g ((u ^ k : Aˣ) : A) = ((v ^ k : Bˣ) : B) := by
  rw [← map_eq_of_val_eq h, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]

/-- If a monoid morphism {lean}`F` sends a unit {lean}`u` to {lean}`A u * B u`, then it sends
$`u^{-1}` to $`B(u^{-1}) \cdot A(u^{-1})`. -/
theorem map_inv_eq_mul_of_map_eq_mul {G M N : Type*} [Monoid M] [Monoid N]
    [FunLike G M N] [MonoidHomClass G M N] (F A B : G) (u : Mˣ) (h : F u = A u * B u) :
    F ↑u⁻¹ = B ↑u⁻¹ * A ↑u⁻¹ := by
  have hu : Units.map (F : M →* N) u = Units.map (A : M →* N) u * Units.map (B : M →* N) u :=
    Units.ext h
  simpa using congrArg (fun v : Nˣ => ((v⁻¹ : Nˣ) : N)) hu


/-- {lean}`Units.map (Units.coeHom M) : Mˣˣ →* Mˣ` is bijective, being the inverse of Mathlib's
{lean}`toUnits : Mˣ ≃* Mˣˣ`: the units of the group $`M^x` are the units of {lean}`M`. -/
theorem map_coeHom_bijective (M : Type*) [Monoid M] : Function.Bijective (map (coeHom M)) := by
  have h : ⇑(map (coeHom M)) = (toUnits (G := Mˣ)).symm := funext fun x => by
    ext; simp [toUnits_symm_apply]
  exact h ▸ (toUnits (G := Mˣ)).symm.bijective

/-- For an element {lean}`z` commuting with a unit {lean}`u`, the conjugate of {lean}`a` by
{lean}`u` equals {lean}`z` exactly when {lean}`a` does. -/
theorem mul_mul_inv_eq_iff_eq_of_commute {A : Type*} [Monoid A] {a z : A} (u : Aˣ)
    (hz : Commute z u) : (u : A) * a * ↑u⁻¹ = z ↔ a = z := by
  rw [Units.mul_inv_eq_iff_eq_mul, hz.eq, Units.mul_right_inj]

/-- If $`(a : M) = z`, then $`(l \cdot a)^{-1} \cdot l \cdot z = 1`. -/
theorem val_inv_mul_mul_mul_eq_one {M : Type*} [Monoid M] (a l : Mˣ) {z : M} (ha : (a : M) = z) :
    (↑(l * a)⁻¹ : M) * (l : M) * z = 1 := by
  rw [← ha, mul_assoc, ← Units.val_mul, Units.inv_mul]

/-- If $`(a : M) = z` and $`l^2 \cdot z = b`, then $`(l \cdot a)^{-1} \cdot l^{-1} \cdot b = 1`. -/
theorem val_inv_mul_mul_inv_mul_eq_one {M : Type*} [Monoid M] (a l : Mˣ) {z b : M}
    (ha : (a : M) = z) (hl : (l : M) ^ 2 * z = b) :
    (↑(l * a)⁻¹ : M) * (↑l⁻¹ : M) * b = 1 := by
  have h : (l * a)⁻¹ * l⁻¹ * (l ^ 2 * a) = 1 := by
    simp [sq, mul_assoc]
  simpa only [ha, hl, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one] using
    congrArg Units.val h

/-- Scaling the left factor by a unit {lean}`c` and the right factor by $`c^{-1}` leaves a product
unchanged. -/
theorem smul_mul_inv_smul {M α : Type*} [Monoid M] [Mul α] [MulAction M α]
    [IsScalarTower M α α] [SMulCommClass M α α] (c : Mˣ) (a b : α) :
    (c • a) * (c⁻¹ • b) = a * b := by
  rw [Units.smul_def, Units.smul_def, smul_mul_smul_comm, Units.mul_inv, one_smul]

/-- Successive scalar actions by integer powers of a unit {lean}`u` combine by adding the exponents.
-/
theorem val_zpow_smul_val_zpow_smul {M α : Type*} [Monoid M] [MulAction M α]
    (u : Mˣ) (m n : ℤ) (x : α) :
    ((u ^ m : Mˣ) : M) • ((u ^ n : Mˣ) : M) • x = ((u ^ (m + n) : Mˣ) : M) • x := by
  rw [smul_smul, ← Units.val_mul, ← zpow_add]

/-- In a Dedekind-finite monoid, $`B \cdot K \cdot A = K` holds if and only if
$`A \cdot K^{-1} \cdot B = K^{-1}`, for any unit $`K : M^x`. -/
theorem mul_unit_mul_eq_iff_mul_inv_mul_eq {M : Type*} [Monoid M] [IsDedekindFiniteMonoid M]
    (K : Mˣ) {A B : M} : B * (K : M) * A = K ↔ A * (↑K⁻¹ : M) * B = ↑K⁻¹ := by
  constructor <;> intro h
  · have h1 : A * (↑K⁻¹ * B * K) = 1 := _root_.mul_eq_one_comm.mp <| by
      rw [mul_assoc, mul_assoc, ← mul_assoc B, h, Units.inv_mul]
    calc A * ↑K⁻¹ * B = A * (↑K⁻¹ * B * K) * ↑K⁻¹ := by
          simp only [mul_assoc, Units.mul_inv, mul_one]
      _ = ↑K⁻¹ := by rw [h1, one_mul]
  · have h1 : B * (K * A * ↑K⁻¹) = 1 := _root_.mul_eq_one_comm.mp <| by
      rw [mul_assoc, mul_assoc, ← mul_assoc A, h, Units.mul_inv]
    calc B * K * A = B * (K * A * ↑K⁻¹) * K := by simp only [mul_assoc, Units.inv_mul, mul_one]
      _ = K := by rw [h1, one_mul]

/-- For a nonnegative integer exponent, the coercion of an integer power of a unit equals the
corresponding natural-number power of its underlying element. -/
theorem val_zpow_eq_pow_toNat {M : Type*} [Monoid M] (u : Mˣ) {a : ℤ} (ha : 0 ≤ a) :
    ((u ^ a : Mˣ) : M) = (u : M) ^ a.toNat := by
  simpa only [← zpow_natCast, Int.toNat_of_nonneg ha] using Units.val_pow_eq_pow_val u a.toNat

/-- Multiplying two elements scaled on the right by integer powers of a unit {lean}`x` moves the
first power past the middle factor by conjugation. -/
theorem mul_zpow_mul_zpow {M : Type*} [Monoid M] (x : Mˣ) (a b : M) (i j : ℤ) :
    (a * ↑(x ^ i)) * (b * ↑(x ^ j)) =
      (a * (↑(x ^ i) * b * ↑(x ^ (-i)))) * ↑(x ^ (i + j)) := by
  simp only [zpow_add, zpow_neg, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]

end Units

namespace IsUnit

/-- In a commutative division monoid, a strictly negative power of a product $`a \cdot b` with
{lean}`a` a unit, multiplied by {lean}`a`, is the inverse of the monomial with the consecutive
exponents exchanged. The second factor {lean}`b` need not be a unit. -/
theorem mul_zpow_neg_natCast_succ_mul {M : Type*} [DivisionCommMonoid M] {a : M}
    (ha : IsUnit a) (b : M) (n : ℕ) :
    (a * b) ^ (-((n : ℤ) + 1)) * a = (b ^ (n + 1) * a ^ n)⁻¹ := by
  -- Split one factor `a` off the positive power, so that it cancels against the trailing `a`.
  have h : (a * b) ^ (n + 1) = b ^ (n + 1) * a ^ n * a := by
    rw [mul_pow, pow_succ a, mul_comm, mul_assoc]
  rw [← Int.negSucc_eq, zpow_negSucc, h, mul_inv, ha.inv_mul_cancel_right]

end IsUnit
