/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# Divisibility and units for rational integers in rings of integers

For a number field $`K`, the norm of a rational integer $`m` is $`m^{[K : \mathbb{Q}]}`, so
divisibility, unit status, and coprimality between rational integers or natural numbers are the same
in $`\mathcal{O} K` as in $`\mathbb{Z}` or $`\mathbb{N}`. In particular
$`\mathcal{O} K / n \mathcal{O} K` has characteristic $`n`.

## Main results

* {forward}`NumberField.RingOfIntegers.natCast_dvd_natCast`,
  {forward}`NumberField.RingOfIntegers.span_natCast_eq_span_natCast`:
  $`(m : \mathcal{O} K) \mid n \leftrightarrow m \mid n` and
  $`\operatorname{span}\{(m : \mathcal{O} K)\} = \operatorname{span}\{(n : \mathcal{O} K)\}
  \leftrightarrow m = n` for $`m n : \mathbb{N}`.
* {forward}`NumberField.RingOfIntegers.isUnit_intCast`,
  {forward}`NumberField.RingOfIntegers.isUnit_natCast`:
  $`\operatorname{IsUnit}(m : \mathcal{O} K) \leftrightarrow \operatorname{IsUnit}(m)` for
  $`m : \mathbb{Z}` or $`m : \mathbb{N}`. Mathlib's {name}`isUnit_natCast_iff_eq_one` gives
  $`\operatorname{IsUnit}(m : \mathcal{O} K) \leftrightarrow m = 1` for $`m : \mathbb{N}`.
* {forward}`NumberField.RingOfIntegers.isCoprime_intCast`,
  {forward}`NumberField.RingOfIntegers.isCoprime_natCast`: coprimality between integers or natural
  numbers is the same in $`\mathcal{O} K` as in $`\mathbb{Z}` or $`\mathbb{N}`.
* {forward}`NumberField.RingOfIntegers.charP_quotient_span_natCast`:
  $`\mathcal{O} K / n \mathcal{O} K` has characteristic $`n`.

## References

* J. S. Milne, _Algebraic Number Theory_, Chapter 2, p. 31.
-/

public section

namespace NumberField.RingOfIntegers

variable {K : Type*} [Field K] [NumberField K]

/-- Divisibility between natural numbers is the same in {lean}`𝓞 K` as in $`\mathbb{N}`. -/
@[simp, norm_cast]
theorem natCast_dvd_natCast {m n : ℕ} : (m : 𝓞 K) ∣ (n : 𝓞 K) ↔ m ∣ n := by
  simpa using (Int.cast_dvd_cast_iff (S := 𝓞 K) (a := m) (b := n)).trans Int.natCast_dvd_natCast

/-- Natural numbers generate equal ideals in {lean}`𝓞 K` if and only if they are equal. -/
@[simp]
theorem span_natCast_eq_span_natCast {m n : ℕ} :
    Ideal.span {(m : 𝓞 K)} = Ideal.span {(n : 𝓞 K)} ↔ m = n := by
  rw [le_antisymm_iff, Ideal.span_singleton_le_span_singleton,
    Ideal.span_singleton_le_span_singleton, natCast_dvd_natCast, natCast_dvd_natCast,
    and_comm, Nat.dvd_antisymm_iff]

/-- A rational integer is a unit in {lean}`𝓞 K` if and only if it is a unit in $`\mathbb{Z}`. -/
@[simp, norm_cast]
theorem isUnit_intCast {m : ℤ} : IsUnit (m : 𝓞 K) ↔ IsUnit m := by
  rw [isUnit_iff_dvd_one, ← Int.cast_one (R := 𝓞 K), Int.cast_dvd_cast_iff, ← isUnit_iff_dvd_one]

/-- A natural number is a unit in {lean}`𝓞 K` if and only if it is a unit in $`\mathbb{N}`. -/
@[norm_cast]
theorem isUnit_natCast {n : ℕ} : IsUnit (n : 𝓞 K) ↔ IsUnit n := by
  rw [← Int.cast_natCast, isUnit_intCast, Int.ofNat_isUnit]

/-- Coprimality between rational integers is the same in {lean}`𝓞 K` as in $`\mathbb{Z}`. -/
@[simp, norm_cast]
theorem isCoprime_intCast {m n : ℤ} : IsCoprime (m : 𝓞 K) (n : 𝓞 K) ↔ IsCoprime m n := by
  refine ⟨fun h ↦ Int.isCoprime_iff_gcd_eq_one.mpr ?_, IsCoprime.intCast⟩
  have hu : IsUnit ((m.gcd n : ℤ) : 𝓞 K) :=
    h.isUnit_of_dvd' (Int.cast_dvd_cast_iff.mpr (Int.gcd_dvd_left m n))
      (Int.cast_dvd_cast_iff.mpr (Int.gcd_dvd_right m n))
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (isUnit_iff_dvd_one.mp (isUnit_intCast.mp hu)))

/-- Coprimality between natural numbers is the same in {lean}`𝓞 K` as in $`\mathbb{N}`. -/
@[simp, norm_cast]
theorem isCoprime_natCast {m n : ℕ} : IsCoprime (m : 𝓞 K) (n : 𝓞 K) ↔ m.Coprime n := by
  rw [← Int.cast_natCast m, ← Int.cast_natCast n, isCoprime_intCast, Nat.isCoprime_iff_coprime]

variable (K) in
/-- The residue ring $`\mathcal{O} K / n \mathcal{O} K` has characteristic {lean}`n`. -/
instance charP_quotient_span_natCast (n : ℕ) : CharP (𝓞 K ⧸ Ideal.span {(n : 𝓞 K)}) n :=
  ⟨fun m ↦ by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton, natCast_dvd_natCast]⟩

end NumberField.RingOfIntegers
