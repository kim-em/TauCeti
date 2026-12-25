/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.RingTheory.Int.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The even extension of the von Mangoldt function to the integers

Sums of the von Mangoldt function over the values of an integer polynomial, as in Skorobogatov and
Sofos, _Schinzel Hypothesis on average and rational points_, Invent. Math. 231 (2023), §3, evaluate
$`\Lambda` at integers of either sign. This file defines the even extension
$`\operatorname{evenVonMangoldt}(n) = \Lambda(|n|)` of the von Mangoldt function to $`\mathbb{Z}`,
which vanishes at $`0`, and transfers the basic API of {name}`ArithmeticFunction.vonMangoldt` to it.

## Main definitions

* {forward}`TauCeti.evenVonMangoldt`: the function $`n \mapsto \Lambda(|n|)` on $`\mathbb{Z}`.

## Main results

* {forward}`TauCeti.evenVonMangoldt_natCast`: on natural numbers it is the von Mangoldt function.
* {forward}`TauCeti.evenVonMangoldt_neg`: it is an even function.
* {forward}`TauCeti.evenVonMangoldt_apply_prime`: its value at a prime integer $`p` of either
  sign is {forward_lean}`Real.log p`.
* {forward}`TauCeti.evenVonMangoldt_eq_zero_iff`: it vanishes exactly where the absolute value
  is not a prime power.
* {forward}`TauCeti.evenVonMangoldt_le_log`: it is at most {forward_lean}`Real.log n`.
-/

public section

open ArithmeticFunction

namespace TauCeti

/-- The even extension of the von Mangoldt function to the integers: {lean}`evenVonMangoldt n` is
$`\Lambda |n|`, so it is {forward_lean}`Real.log p` when $`n = \pm p^k` for a prime $`p` and
$`k \ge 1`, and $`0` otherwise, in particular at $`n = 0`. -/
noncomputable def evenVonMangoldt (n : ℤ) : ℝ :=
  Λ n.natAbs

/-- The even von Mangoldt function at {lean}`n` is the von Mangoldt function at {lean}`n.natAbs`. -/
theorem evenVonMangoldt_def (n : ℤ) : evenVonMangoldt n = Λ n.natAbs := (rfl)

/-- On natural numbers the even von Mangoldt function is the von Mangoldt function. -/
@[simp]
theorem evenVonMangoldt_natCast (n : ℕ) : evenVonMangoldt n = Λ n := by
  rw [evenVonMangoldt_def, Int.natAbs_natCast]

/-- On numeric literals the even von Mangoldt function is the von Mangoldt function. -/
@[simp]
theorem evenVonMangoldt_ofNat (n : ℕ) : evenVonMangoldt ofNat(n) = Λ ofNat(n) :=
  evenVonMangoldt_natCast n

/-- The even von Mangoldt function is even. -/
@[simp]
theorem evenVonMangoldt_neg (n : ℤ) : evenVonMangoldt (-n) = evenVonMangoldt n := by
  rw [evenVonMangoldt_def, evenVonMangoldt_def, Int.natAbs_neg]

/-- The even von Mangoldt function only depends on the absolute value. -/
@[simp]
theorem evenVonMangoldt_abs (n : ℤ) : evenVonMangoldt |n| = evenVonMangoldt n := by
  rw [evenVonMangoldt_def, evenVonMangoldt_def, Int.natAbs_abs]

/-- The even von Mangoldt function vanishes at zero. -/
theorem evenVonMangoldt_zero : evenVonMangoldt 0 = 0 := by
  rw [evenVonMangoldt_def, Int.natAbs_zero, ArithmeticFunction.map_zero]

/-- The even von Mangoldt function vanishes at one. -/
theorem evenVonMangoldt_one : evenVonMangoldt 1 = 0 := by
  rw [evenVonMangoldt_def, Int.natAbs_one, vonMangoldt_apply_one]

/-- The even von Mangoldt function is nonnegative. -/
@[simp]
theorem evenVonMangoldt_nonneg (n : ℤ) : 0 ≤ evenVonMangoldt n := by
  rw [evenVonMangoldt_def]
  exact vonMangoldt_nonneg

/-- The even von Mangoldt function takes the same value at $`n^k` as at {lean}`n`, for $`k \ne 0`.
-/
theorem evenVonMangoldt_apply_pow (n : ℤ) {k : ℕ} (hk : k ≠ 0) :
    evenVonMangoldt (n ^ k) = evenVonMangoldt n := by
  rw [evenVonMangoldt_def, evenVonMangoldt_def, Int.natAbs_pow, vonMangoldt_apply_pow hk]

/-- At a prime integer {lean}`p`, positive or negative, the even von Mangoldt function is
{lean}`Real.log p` (recall that {lean}`Real.log p = Real.log |p|`). -/
theorem evenVonMangoldt_apply_prime {p : ℤ} (hp : Prime p) :
    evenVonMangoldt p = Real.log p := by
  rw [evenVonMangoldt_def, vonMangoldt_apply_prime (Int.prime_iff_natAbs_prime.mp hp),
    Nat.cast_natAbs, Int.cast_abs, Real.log_abs]

/-- The even von Mangoldt function vanishes at {lean}`n` exactly when $`|n|` is not a prime power.
-/
@[simp]
theorem evenVonMangoldt_eq_zero_iff {n : ℤ} : evenVonMangoldt n = 0 ↔ ¬IsPrimePow n.natAbs := by
  rw [evenVonMangoldt_def, vonMangoldt_eq_zero_iff]

/-- The even von Mangoldt function is nonzero at {lean}`n` exactly when $`|n|` is a prime power. -/
theorem evenVonMangoldt_ne_zero_iff {n : ℤ} : evenVonMangoldt n ≠ 0 ↔ IsPrimePow n.natAbs := by
  rw [evenVonMangoldt_def, vonMangoldt_ne_zero_iff]

/-- The even von Mangoldt function is positive at {lean}`n` exactly when $`|n|` is a prime power. -/
@[simp]
theorem evenVonMangoldt_pos_iff {n : ℤ} : 0 < evenVonMangoldt n ↔ IsPrimePow n.natAbs := by
  rw [evenVonMangoldt_def, vonMangoldt_pos_iff]

/-- The even von Mangoldt function is at most the logarithm; at $`n = 0` both sides vanish. -/
theorem evenVonMangoldt_le_log (n : ℤ) : evenVonMangoldt n ≤ Real.log n := by
  rw [evenVonMangoldt_def, ← Real.log_abs, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact vonMangoldt_le_log

example : evenVonMangoldt 0 = 0 := by simp

example : evenVonMangoldt (-2) = Real.log 2 := by
  simp [vonMangoldt_apply_prime Nat.prime_two]

example : evenVonMangoldt (-8) = Real.log 2 := by
  have h : (-8 : ℤ) = -(2 ^ 3) := by norm_num
  rw [h, evenVonMangoldt_neg, evenVonMangoldt_apply_pow 2 three_ne_zero,
    evenVonMangoldt_apply_prime Int.prime_two, Int.cast_ofNat]

example : evenVonMangoldt (-6) = 0 := by
  rw [evenVonMangoldt_eq_zero_iff, isPrimePow_iff_unique_prime_dvd]
  rintro ⟨p, -, hp⟩
  have h2 := hp 2 ⟨Nat.prime_two, by decide⟩
  have h3 := hp 3 ⟨Nat.prime_three, by decide⟩
  omega

end TauCeti
