/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
public import TauCeti.Combinatorics.Enumerative.Lah
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.RingTheory.PowerSeries.Geometric.Subst
import scripts.DocRoles

set_option doc.verso true

/-!
# The exponential generating function of the Lah numbers

For fixed $`k`, the Lah numbers $`L(n, k)` have the exponential generating function
$`\sum_n L(n, k) \frac{X^n}{n!} = \frac{(X / (1 - X))^k}{k!}`. Here $`X / (1 - X)` is written as the
power series {lean}`(PowerSeries.X * PowerSeries.mk 1 : PowerSeries ℚ)`, the product of $`X` with
the geometric series.

## Main results

* {forward}`TauCeti.egf_lah`:
  $`k! \cdot \operatorname{egf}(L(\cdot, k)) = (X \cdot \operatorname{mk}(1))^k`, over every
  semiring that is a $`\mathbb{Q}`-algebra.

## References

* Ch. A. Charalambides, _Enumerative Combinatorics_, Theorem 8.14, (8.47), at $`s = -1`.
-/

public section

namespace TauCeti

open PowerSeries

open scoped Nat

/-- The exponential generating function of the Lah numbers:
$`k! \sum_n L(n, k) \frac{X^n}{n!} = (X/(1 - X))^k` (Charalambides, Theorem 8.14, (8.47), at
$`s = -1`). -/
theorem egf_lah {A : Type*} [Semiring A] [Algebra ℚ A] (k : ℕ) :
    (k.factorial : ℚ) • egf (fun n => (Nat.lah n k : A)) =
      (PowerSeries.X * PowerSeries.mk 1) ^ k := by
  -- The identity over `ℚ` maps to `A` along `algebraMap ℚ A`.
  suffices h : (k.factorial : ℚ) • egf (fun n => (Nat.lah n k : ℚ)) =
      (PowerSeries.X * PowerSeries.mk 1) ^ k by
    have hmap := congrArg (map (algebraMap ℚ A)) h
    simpa [Algebra.smul_def] using hmap
  ext n
  rw [PowerSeries.coeff_smul, smul_eq_mul]
  cases k with
  | zero =>
    cases n with
    | zero => simp
    | succ n => simp
  | succ k =>
    cases n with
    | zero => simp
    | succ m =>
      -- After multiplying by `(m + 1)!`, this is `L(m + 1, k + 1) * (k + 1)! = C(m, k) * (m + 1)!`.
      have hm : (((m + 1)! : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hegf := factorial_mul_coeff_egf (fun n => (Nat.lah n (k + 1) : ℚ)) (m + 1)
      have hlah := congrArg (Nat.cast (R := ℚ)) (Nat.lah_succ_succ_mul_factorial m k)
      push_cast at hlah
      rw [coeff_succ_X_mul_mk_one_pow_succ]
      refine mul_left_cancel₀ hm ?_
      linear_combination ((k + 1)! : ℚ) * hegf + hlah

end TauCeti
