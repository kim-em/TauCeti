/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.Order.Lemmas
public import Mathlib.Data.Int.Sqrt
import scripts.DocRoles

set_option doc.verso true

/-!
# The integer square root brackets its argument

Mathlib's {forward_lean}`Int.sqrt z` is {forward_lean}`Nat.sqrt (z : ℤ).toNat`: the largest $`r`
with $`r \cdot r \le z` when $`z \ge 0`, and $`0` when $`z < 0`. Mathlib's {name}`Int.abs_le_sqrt`
gives the lower bracket {forward_lean (ns := Int)}`sqrt z * sqrt z ≤ z`; this file adds the upper
bracket {forward_lean (ns := Int)}`z < (sqrt z + 1) * (sqrt z + 1)`, transferred from
{name}`Nat.sqrt`, and the strict lower bracket for nonsquare $`z`. So {forward_lean}`Int.sqrt z` is
the floor of the real square root of a nonnegative integer $`z`.

The integers $`t \in [-m, m]` with $`t^2 \le m` are those with
{forward_lean}`|(t : ℤ)| ≤ Nat.sqrt m`, the floor of $`\sqrt{m}`
({forward}`TauCeti.Icc_filter_sq_le_eq_Icc_sqrt`), which is the finset form of Mathlib's
{name}`Int.abs_le_sqrt_iff_sq_le`.
-/

public section

namespace Int

/-- The integer square root of a nonpositive integer is $`0`. -/
theorem sqrt_eq_zero_of_nonpos {z : ℤ} (hz : z ≤ 0) : sqrt z = 0 := by
  rw [sqrt, Int.toNat_of_nonpos hz, Nat.sqrt_zero, Nat.cast_zero]

/-- {lean}`z` is less than the square of {lean}`Int.sqrt z + 1`. -/
theorem lt_sqrt_add_one_mul_sqrt_add_one (z : ℤ) : z < (sqrt z + 1) * (sqrt z + 1) := by
  have h := Nat.lt_succ_sqrt z.toNat
  rw [sqrt]
  calc z ≤ z.toNat := Int.self_le_toNat z
    _ < _ := by exact_mod_cast h

/-- The square of {lean}`Int.sqrt z` is less than a nonsquare $`z \ge 0`. -/
theorem sqrt_mul_sqrt_lt {z : ℤ} (hz : ¬ IsSquare z) (h₀ : 0 ≤ z) : sqrt z * sqrt z < z :=
  ((abs_le_sqrt h₀).1 (abs_of_nonneg (sqrt_nonneg z)).le).lt_of_ne fun h ↦ hz ⟨_, h.symm⟩

end Int

namespace TauCeti

/-- *The integers with square at most {lean}`m`*: the integers $`t \in [-m, m]` with $`t^2 \le m`
are those with {forward_lean}`|(t : ℤ)| ≤ Nat.sqrt m`, the floor of $`\sqrt{m}`. -/
theorem Icc_filter_sq_le_eq_Icc_sqrt (m : ℕ) :
    (Finset.Icc (-(m : ℤ)) m).filter (fun t ↦ t ^ 2 ≤ (m : ℤ)) =
      Finset.Icc (-(m.sqrt : ℤ)) m.sqrt := by
  -- `t² ≤ m` is `|t| ≤ ⌊√m⌋`, and `⌊√m⌋ ≤ m`
  have hm : m.sqrt ≤ m := m.sqrt_le_self
  ext t
  rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc,
    ← Int.abs_le_sqrt_iff_sq_le (Nat.cast_nonneg m), Int.sqrt_natCast, abs_le]
  exact and_iff_right_of_imp fun h ↦ ⟨by omega, by omega⟩

end TauCeti
