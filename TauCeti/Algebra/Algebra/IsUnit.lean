/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Group.Submonoid.Membership
import scripts.DocRoles

set_option doc.verso true

/-!
# Scalars mapping to units of an algebra

Let $`A` be an $`R`-algebra, not necessarily commutative. The image of $`R` in $`A` is central, so
if $`a \cdot b` maps to a unit of $`A` then so do $`a` and $`b`. Hence the set of scalars mapping to
units is closed under divisors as well as under powers. For $`A = \operatorname{End}_R(M)` these
say that divisors and powers of a scalar acting invertibly on $`M` act invertibly. For instance, the
canonical map $`M \to M_c` to a localization away from $`c` extends to $`M_a \to M_c` whenever
$`a \mid c`.

## Main statements

* {forward}`IsUnit.algebraMap_of_dvd`: a divisor of a scalar mapping to a unit maps to a unit.
* {forward}`IsUnit.algebraMap_powers`: the powers of a scalar mapping to a unit map to units.
* {forward}`IsUnit.val_unit_zpow_eq_mul_algebraMap_pow_of_le`: for a scalar $`a` mapping to a unit
  and integers $`m \le n`, the power $`a^n` in $`A` is $`a^m` times the image of $`a^{n - m}`.
-/

public section

namespace IsUnit

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- A divisor of a scalar mapping to a unit of an {lean}`R`-algebra maps to a unit. -/
theorem algebraMap_of_dvd {a c : R} (hc : IsUnit (algebraMap R A c)) (hac : a ∣ c) :
    IsUnit (algebraMap R A a) := by
  obtain ⟨b, rfl⟩ := hac
  rw [map_mul, (Algebra.commute_algebraMap_left _ _).isUnit_mul_iff] at hc
  exact hc.1

/-- The powers of a scalar mapping to a unit of an {lean}`R`-algebra map to units. -/
theorem algebraMap_powers {a : R} (h : IsUnit (algebraMap R A a)) (x : Submonoid.powers a) :
    IsUnit (algebraMap R A x) := by
  obtain ⟨_, k, rfl⟩ := x
  simpa using h.pow k

/-- For a scalar {lean}`a` mapping to a unit of an {lean}`R`-algebra and integers $`m \le n`, the
integer power $`a^n` of that unit is $`a^m` times the image of the natural power $`a^{n - m}`. -/
theorem val_unit_zpow_eq_mul_algebraMap_pow_of_le {a : R} (h : IsUnit (algebraMap R A a))
    {m n : ℤ} (hmn : m ≤ n) :
    ((h.unit ^ n : Aˣ) : A) = (h.unit ^ m : Aˣ) * algebraMap R A (a ^ (n - m).toNat) := by
  have hn : n = m + ((n - m).toNat : ℕ) := by omega
  conv_lhs => rw [hn, zpow_add, zpow_natCast]
  simp

end IsUnit
