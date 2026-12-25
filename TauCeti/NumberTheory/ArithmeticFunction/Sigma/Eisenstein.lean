/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Bernoulli
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Series
import scripts.DocRoles

set_option doc.verso true

/-!
# The Bernoulli-normalized Eisenstein series

This file defines the formal $`q`-series
$`G_k(q) = -B_k / (2k) + \sum_{n \ge 1} \sigma_{k-1}(n) q^n` over a $`\mathbb{Q}`-algebra, built
from the divisor-sum series {name}`TauCeti.divisorSumSeries`. Thus $`G_2(0) = -1/24` and
$`G_4(0) = 1/240`.

## Main definitions

* {forward}`TauCeti.eisensteinGSeries` $`A` $`k`:
  $`-B_k / (2k) + \sum_{n \ge 1} \sigma_{k-1}(n) q^n`.

## Main results

* {forward}`TauCeti.constantCoeff_eisensteinGSeries`: the constant term of $`G_k` is $`-B_k / (2k)`.
* {forward}`TauCeti.constantCoeff_eisensteinGSeries_two`,
  {forward}`TauCeti.constantCoeff_eisensteinGSeries_four`: $`G_2(0) = -1/24` and $`G_4(0) = 1/240`.
-/

public section

open PowerSeries ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace TauCeti

variable (A : Type*) [CommRing A] [Algebra ℚ A]

/-- The *Bernoulli-normalized Eisenstein series*
$`G_k(q) = -B_k / (2k) + \sum_{n \ge 1} \sigma_{k-1}(n) q^n`, as a formal power series. For even
$`k \ge 4` it is the $`q`-expansion of the level-one Eisenstein series of weight {lean}`k`,
normalized so that $`E_k = -(2k / B_k) G_k`; for $`k = 2` it is the quasimodular
$`G_2 = -1/24 + q + 3q^2 + \ldots`. -/
noncomputable def eisensteinGSeries (k : ℕ) : A⟦X⟧ :=
  C (algebraMap ℚ A (-bernoulli k / (2 * k))) + divisorSumSeries (k - 1)

theorem eisensteinGSeries_def (k : ℕ) :
    eisensteinGSeries A k =
      C (algebraMap ℚ A (-bernoulli k / (2 * k))) + divisorSumSeries (k - 1) :=
  (rfl)

@[simp]
theorem coeff_eisensteinGSeries (k n : ℕ) :
    coeff n (eisensteinGSeries A k) =
      if n = 0 then algebraMap ℚ A (-bernoulli k / (2 * k)) else (σ (k - 1) n : A) := by
  rw [eisensteinGSeries_def, map_add, coeff_C, coeff_divisorSumSeries]
  split_ifs with hn <;> simp [hn]

@[simp]
theorem constantCoeff_eisensteinGSeries (k : ℕ) :
    constantCoeff (eisensteinGSeries A k) = algebraMap ℚ A (-bernoulli k / (2 * k)) := by
  simp [eisensteinGSeries_def]

/-- The constant coefficient of $`G_2` is $`-1/24`. -/
@[simp high]
theorem constantCoeff_eisensteinGSeries_two :
    constantCoeff (eisensteinGSeries A 2) = algebraMap ℚ A (-1 / 24) := by
  rw [constantCoeff_eisensteinGSeries, bernoulli_two]
  norm_num

/-- The constant coefficient of $`G_4` is $`1/240`. -/
@[simp high]
theorem constantCoeff_eisensteinGSeries_four :
    constantCoeff (eisensteinGSeries A 4) = algebraMap ℚ A (1 / 240) := by
  rw [constantCoeff_eisensteinGSeries, bernoulli_four]
  norm_num

end TauCeti

end
