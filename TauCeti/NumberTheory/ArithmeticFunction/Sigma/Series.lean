/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.PowerSeries.Basic

set_option doc.verso true

/-!
# Divisor-sum power series

This file defines the generating series $`s_k(q) = \sum_{n \ge 1} \sigma_k(n) q^n` of the
divisor-sum function $`\sigma k`.

## Main definitions

* {forward}`TauCeti.divisorSumSeries` of $`k`: the power series over a semiring with $`n`-th
  coefficient $`\sigma k n`.
-/

public section

open PowerSeries ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace TauCeti

variable {R : Type*} [Semiring R]

/-- The divisor-sum series $`s_k(q) = \sum_{n \ge 1} \sigma_k(n) q^n` in $`R[\![q]\!]`, which over
any semiring equals $`\sum_{n \ge 1} n^k \sum_{m \ge 1} q^{nm}`; over a ring this is the expansion
of the Lambert series $`\sum_{n \ge 1} n^k q^n / (1 - q^n)`. Its constant coefficient is
$`\sigma_k(0) = 0`. The coefficient semiring {lean}`R` is implicit, determined by the expected type,
as for {name}`PowerSeries.X`. -/
noncomputable def divisorSumSeries (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (σ k n : R)

@[simp]
theorem coeff_divisorSumSeries (k n : ℕ) : coeff n (divisorSumSeries k : R⟦X⟧) = σ k n :=
  coeff_mk _ _

@[simp]
theorem constantCoeff_divisorSumSeries (k : ℕ) :
    constantCoeff (divisorSumSeries k : R⟦X⟧) = 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply]

end TauCeti

end
