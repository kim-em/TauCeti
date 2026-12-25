/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Basic
public import TauCeti.LinearAlgebra.RootSystem.DynkinType
import Mathlib.Data.Nat.Prime.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Bad primes of Dynkin types

For an irreducible reduced crystallographic root system, a prime $`p` is a *bad prime* if $`p`
divides the coefficient of some simple root in the highest root: type $`A_n` has no bad primes,
$`B_n`, $`C_n` and $`D_n` have bad prime $`2`, $`E_6`, $`E_7`, $`F_4` and $`G_2` have bad primes
$`2` and $`3`, and $`E_8` has bad primes $`2`, $`3` and $`5`.

Like {name}`TauCeti.DynkinType.IsSimplyLaced` and
{name (scope := "TauCeti.LinearAlgebra.RootSystem.LacingNumber")}`TauCeti.DynkinType.lacingNumber`,
this file defines {forward}`TauCeti.DynkinType.IsBadPrime` directly by family constructor on
{name}`TauCeti.DynkinType`; the rank bounds on which the families name pairwise distinct irreducible
root systems ($`1 \le n` for $`A_n`, $`2 \le n` for $`B_n`, $`3 \le n` for $`C_n`, $`4 \le n` for
$`D_n`) are carried by {name}`TauCeti.DynkinType.Valid`.

## Main definitions

* {forward}`TauCeti.DynkinType.IsBadPrime`: the bad primes of a {name}`TauCeti.DynkinType`.

## Main results

* {forward}`TauCeti.DynkinType.IsBadPrime.prime` and
  {forward}`TauCeti.DynkinType.IsBadPrime.le_five`: every bad prime is one of $`2`, $`3` or $`5`.
* {forward}`TauCeti.DynkinType.not_isBadPrime_of_six_le`: no natural number $`p \ge 6` is a bad
  prime.
* {forward}`TauCeti.DynkinType.forall_isBadPrime_isUnit_iff`: over a division semiring $`k`, every
  bad prime of $`t` is invertible in $`k` if and only if $`\operatorname{ringChar}(k)` is not a bad
  prime for $`t`.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, plates I--IX, for the highest-root
  coefficients in each family.
* T. A. Springer and R. Steinberg, _Conjugacy classes_, in *Seminar on Algebraic Groups and Related
  Finite Groups*, Lecture Notes in Math. 131, Springer (1970), Part E, §I.4, for bad primes of root
  systems.
-/

public section

namespace TauCeti.DynkinType

/-- The *bad primes* of a Dynkin type: for a valid type ({name}`TauCeti.DynkinType.Valid`), these
are the primes dividing a simple-root coefficient of the highest root ($`2` for $`B_n`, $`C_n` and
$`D_n`; $`2` and $`3` for $`E_6`, $`E_7`, $`F_4` and $`G_2`; $`2`, $`3` and $`5` for $`E_8`; and
none for $`A_n`). Like {name}`TauCeti.DynkinType.IsSimplyLaced` and
{name (scope := "TauCeti.LinearAlgebra.RootSystem.LacingNumber")}`TauCeti.DynkinType.lacingNumber`,
the predicate is defined uniformly by family constructor, with the irreducibility rank bounds
($`1 \le n` for $`A_n`, $`2 \le n` for $`B_n`, $`3 \le n` for $`C_n`, $`4 \le n` for $`D_n`) carried
separately by {name}`TauCeti.DynkinType.Valid`. Characteristic zero ($`p = 0`) is never bad. -/
def IsBadPrime : DynkinType → ℕ → Prop
  | .A _, _ => False
  | .B _, p | .C _, p | .D _, p => p = 2
  | .E6, p | .E7, p | .F4, p | .G2, p => p = 2 ∨ p = 3
  | .E8, p => p = 2 ∨ p = 3 ∨ p = 5

instance instDecidableIsBadPrime (t : DynkinType) (p : ℕ) : Decidable (t.IsBadPrime p) :=
  match t with
  | .A _ => inferInstanceAs (Decidable False)
  | .B _ | .C _ | .D _ => inferInstanceAs (Decidable (p = 2))
  | .E6 | .E7 | .F4 | .G2 => inferInstanceAs (Decidable (p = 2 ∨ p = 3))
  | .E8 => inferInstanceAs (Decidable (p = 2 ∨ p = 3 ∨ p = 5))

/-- Type $`A_n` has no bad primes. -/
@[simp]
theorem not_isBadPrime_A (n p : ℕ) : ¬ (A n).IsBadPrime p := id

/-- $`2` is the unique bad prime for type $`B_n`. -/
@[simp]
theorem isBadPrime_B_iff {n p : ℕ} : (B n).IsBadPrime p ↔ p = 2 := Iff.rfl

/-- $`2` is the unique bad prime for type $`C_n`. -/
@[simp]
theorem isBadPrime_C_iff {n p : ℕ} : (C n).IsBadPrime p ↔ p = 2 := Iff.rfl

/-- $`2` is the unique bad prime for type $`D_n`. -/
@[simp]
theorem isBadPrime_D_iff {n p : ℕ} : (D n).IsBadPrime p ↔ p = 2 := Iff.rfl

/-- $`2` and $`3` are the bad primes for $`E_6`. -/
@[simp]
theorem isBadPrime_E6_iff {p : ℕ} : E6.IsBadPrime p ↔ p = 2 ∨ p = 3 := Iff.rfl

/-- $`2` and $`3` are the bad primes for $`E_7`. -/
@[simp]
theorem isBadPrime_E7_iff {p : ℕ} : E7.IsBadPrime p ↔ p = 2 ∨ p = 3 := Iff.rfl

/-- $`2`, $`3` and $`5` are the bad primes for $`E_8`. -/
@[simp]
theorem isBadPrime_E8_iff {p : ℕ} : E8.IsBadPrime p ↔ p = 2 ∨ p = 3 ∨ p = 5 := Iff.rfl

/-- $`2` and $`3` are the bad primes for $`F_4`. -/
@[simp]
theorem isBadPrime_F4_iff {p : ℕ} : F4.IsBadPrime p ↔ p = 2 ∨ p = 3 := Iff.rfl

/-- $`2` and $`3` are the bad primes for $`G_2`. -/
@[simp]
theorem isBadPrime_G2_iff {p : ℕ} : G2.IsBadPrime p ↔ p = 2 ∨ p = 3 := Iff.rfl

/-- Characteristic zero ($`p = 0`) is never bad for any Dynkin type. -/
@[simp]
theorem not_isBadPrime_zero (t : DynkinType) : ¬ t.IsBadPrime 0 := by
  cases t <;> simp

/-- $`1` is never a bad prime for any Dynkin type. -/
@[simp]
theorem not_isBadPrime_one (t : DynkinType) : ¬ t.IsBadPrime 1 := by
  cases t <;> simp

/-- Every number satisfying {name}`IsBadPrime` is prime ($`2`, $`3` or $`5`). -/
theorem IsBadPrime.prime {t : DynkinType} {p : ℕ} (h : t.IsBadPrime p) : Nat.Prime p := by
  cases t <;> simp only [not_isBadPrime_A, isBadPrime_B_iff, isBadPrime_C_iff, isBadPrime_D_iff,
    isBadPrime_E6_iff, isBadPrime_E7_iff, isBadPrime_E8_iff, isBadPrime_F4_iff,
    isBadPrime_G2_iff] at h
  · exact h ▸ Nat.prime_two
  · exact h ▸ Nat.prime_two
  · exact h ▸ Nat.prime_two
  · rcases h with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
  · rcases h with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
  · rcases h with rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact Nat.prime_five
  · rcases h with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
  · rcases h with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three

/-- Every bad prime of a Dynkin type is at most $`5`. -/
theorem IsBadPrime.le_five {t : DynkinType} {p : ℕ} (h : t.IsBadPrime p) : p ≤ 5 := by
  cases t <;> simp_all <;> omega

/-- No natural number $`p \ge 6` is a bad prime for any Dynkin type. -/
theorem not_isBadPrime_of_six_le (t : DynkinType) {p : ℕ} (hp : 6 ≤ p) : ¬ t.IsBadPrime p :=
  fun h => by have := h.le_five; omega

/-- Over a division semiring {lean}`k`, every bad prime of {lean}`t` is invertible in {lean}`k` if
and only if {lean}`ringChar k` is not a bad prime for {lean}`t`. -/
theorem forall_isBadPrime_isUnit_iff (t : DynkinType) (k : Type*) [DivisionSemiring k] :
    (∀ p, t.IsBadPrime p → IsUnit (p : k)) ↔ ¬ t.IsBadPrime (ringChar k) :=
  ⟨fun h hp => (h _ hp).ne_zero ringChar.Nat.cast_ringChar,
   fun h _ hp => isUnit_iff_ne_zero.mpr <|
     CharP.cast_ne_zero_of_ne_of_prime k hp.prime fun heq => h (heq ▸ hp)⟩

end TauCeti.DynkinType
