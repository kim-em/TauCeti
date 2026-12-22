/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Defs
import Mathlib.RingTheory.Ideal.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Nilpotent action of sums and differences of commuting scalars on a vector

Commuting elements of a semiring annihilating a vector of a module in degrees $`r_1` and $`r_0` have
sum annihilating it in every degree $`k` with $`r_1 + r_0 \le k + 1`; over a ring, so does their
difference. These are the pointwise forms of Mathlib's
{name (scope := "Mathlib.RingTheory.Nilpotent.Basic")}`Commute.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero`.

## Main results

* {forward}`Commute.add_pow_smul_eq_zero_of_add_le_succ_of_pow_smul_eq_zero`,
  {forward}`Commute.sub_pow_smul_eq_zero_of_add_le_succ_of_pow_smul_eq_zero`: nilpotent action of
  $`x + y` ($`x`, $`y` in a semiring) and of $`x - y` ($`x`, $`y` in a ring) at each degree $`k`
  with $`r_1 + r_0 \le k + 1` when commuting $`x`, $`y` kill a vector $`u` of a module at degrees
  $`r_1`, $`r_0`.
-/

public section

namespace Commute

variable {A M : Type*} [AddCommMonoid M] {x y : A} {r₁ r₀ k : ℕ} {u : M}

/-- If commuting elements {lean}`x` and {lean}`y` of a semiring satisfy $`x^r_1 \cdot u = 0` and
$`y^r_0 \cdot u = 0`, then $`(x + y)^k \cdot u = 0` whenever $`r_1 + r_0 \le k + 1`. This is the
pointwise form of
{name (scope := "Mathlib.RingTheory.Nilpotent.Basic")}`Commute.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero`.
-/
theorem add_pow_smul_eq_zero_of_add_le_succ_of_pow_smul_eq_zero [Semiring A] [Module A M]
    (hxy : Commute x y) (hx : x ^ r₁ • u = 0) (hy : y ^ r₀ • u = 0) (hk : r₁ + r₀ ≤ k + 1) :
    (x + y) ^ k • u = 0 := by
  -- The scalars killing `u` form the left ideal `ker (a ↦ a • u)`, i.e. `Ideal.torsionOf A M u`.
  have hmem (a : A) : a ∈ (LinearMap.toSpanSingleton A M u).ker ↔ a • u = 0 := by
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
  exact (hmem _).1 <|
    Ideal.add_pow_mem_of_pow_mem_of_le_of_commute _ ((hmem _).2 hx) ((hmem _).2 hy) hk hxy

/-- If commuting elements {lean}`x` and {lean}`y` of a ring satisfy $`x^r_1 \cdot u = 0` and
$`y^r_0 \cdot u = 0`, then $`(x - y)^k \cdot u = 0` whenever $`r_1 + r_0 \le k + 1`. -/
theorem sub_pow_smul_eq_zero_of_add_le_succ_of_pow_smul_eq_zero [Ring A] [Module A M]
    (hxy : Commute x y) (hx : x ^ r₁ • u = 0) (hy : y ^ r₀ • u = 0) (hk : r₁ + r₀ ≤ k + 1) :
    (x - y) ^ k • u = 0 := by
  rw [sub_eq_add_neg]
  refine hxy.neg_right.add_pow_smul_eq_zero_of_add_le_succ_of_pow_smul_eq_zero hx ?_ hk
  rw [neg_pow, mul_smul, hy, smul_zero]

end Commute
