/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Topology.Algebra.Valued.ValuativeRel
import Mathlib.SetTheory.Cardinal.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# Extended-nonnegative residue-field cardinality factors

Basic nonzero and finiteness lemmas in $`\mathbb{R}\ge0\infty` for the residue-field scaling factors
$`1 - q^{-1}` and $`q^{-n} \cdot (1 - q^{-1})`, where $`q` = {name}`Nat.card` of the residue field
𝓀\[K\] is the cardinality of a finite residue field.

## Main results

* {forward}`TauCeti.natCard_residueField_ne_zero`: $`q \ne 0` in $`R` for any
  characteristic-zero semiring or $`\mathbb{R}\ge0\infty`.
* {forward}`TauCeti.one_sub_inv_natCard_residueField_ne_zero`,
  {forward}`TauCeti.one_sub_one_div_natCard_residueField_ne_zero`: $`1 - q^{-1} \ne 0` and
  $`1 - 1 / q \ne 0`.
* {forward}`TauCeti.natCard_residueField_pow_mul_one_div_eq_one`: $`q^k \cdot (1 / q^k) = 1` in
  $`\mathbb{R}\ge0\infty`.
* {forward}`TauCeti.one_div_natCard_residueField_pow_mul_one_sub_ne_zero`:
  $`q^{-n} \cdot (1 - q^{-1}) \ne 0`.
* {forward}`TauCeti.one_div_natCard_residueField_pow_mul_one_sub_ne_top`:
  $`q^{-n} \cdot (1 - q^{-1}) \ne \infty`.
-/

public section

open ValuativeRel
open scoped ENNReal

namespace TauCeti

/-- The cardinality of a finite residue field is nonzero in any characteristic-zero semiring or
$`\mathbb{R}\ge0\infty`. -/
theorem natCard_residueField_ne_zero (K : Type*) [Field K] [ValuativeRel K] [Finite 𝓀[K]]
    {R : Type*} [AddMonoidWithOne R] [CharZero R] : (Nat.card 𝓀[K] : R) ≠ 0 :=
  Nat.cast_ne_zero.mpr Nat.card_pos.ne'

/-- The local convergence factor $`1 - q^{-1}` is nonzero when the residue field is finite, since
its residue field has $`q > 1` elements. -/
theorem one_sub_inv_natCard_residueField_ne_zero (K : Type*) [Field K] [ValuativeRel K]
    [Finite 𝓀[K]] : 1 - (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ ≠ 0 :=
  (tsub_pos_iff_lt.2 (ENNReal.inv_lt_one.2 (by exact_mod_cast Finite.one_lt_card))).ne'

/-- The local convergence factor $`1 - 1 / q` is nonzero in $`\mathbb{R}\ge0\infty` when the residue
field is finite. -/
theorem one_sub_one_div_natCard_residueField_ne_zero (K : Type*) [Field K] [ValuativeRel K]
    [Finite 𝓀[K]] : 1 - 1 / (Nat.card 𝓀[K] : ℝ≥0∞) ≠ 0 := by
  simpa [one_div] using one_sub_inv_natCard_residueField_ne_zero K

/-- Multiplying $`q^k` by $`1 / q^k` in $`\mathbb{R}\ge0\infty` equals $`1` when the residue field
is finite. -/
theorem natCard_residueField_pow_mul_one_div_eq_one (K : Type*) [Field K] [ValuativeRel K]
    [Finite 𝓀[K]] (k : ℕ) :
    (Nat.card 𝓀[K] : ℝ≥0∞) ^ k * (1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ k) = 1 := by
  rw [one_div, ENNReal.mul_inv_cancel (pow_ne_zero _ (natCard_residueField_ne_zero K))
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))]

variable {K : Type*} [Field K] [ValuativeRel K] [Finite 𝓀[K]]

/-- The scaling factor $`q^{-n} \cdot (1 - q^{-1})` is nonzero when the residue field is finite. -/
theorem one_div_natCard_residueField_pow_mul_one_sub_ne_zero {n : ℕ} :
    1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ n * (1 - 1 / (Nat.card 𝓀[K] : ℝ≥0∞)) ≠ 0 :=
  mul_ne_zero
    (ENNReal.div_pos one_ne_zero (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))).ne'
    (one_sub_one_div_natCard_residueField_ne_zero K)

/-- The scaling factor $`q^{-n} \cdot (1 - q^{-1})` is finite when the residue field is finite. -/
theorem one_div_natCard_residueField_pow_mul_one_sub_ne_top {n : ℕ} :
    1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ n * (1 - 1 / (Nat.card 𝓀[K] : ℝ≥0∞)) ≠ ∞ := by
  have hq : (1 : ℝ≥0∞) ≤ Nat.card 𝓀[K] := by exact_mod_cast Nat.card_pos
  refine ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
    (ENNReal.sub_ne_top ENNReal.one_ne_top)
  rw [one_div]
  exact ENNReal.inv_le_one.2 (one_le_pow₀ hq)

end TauCeti
