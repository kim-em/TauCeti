/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Algebra.Order.Floor
import scripts.DocRoles

set_option doc.verso true

/-!
# The periodic quadratic $`\operatorname{fract}(t)^2 - \operatorname{fract}(t)`

The function {lean}`fun t : ℝ ↦ Int.fract t ^ 2 - Int.fract t` is $`1`-periodic, vanishes at the
integers, and is continuous because the quadratic $`x^2 - x` takes the same value at $`0` and $`1`.
Its right derivative everywhere is $`2\operatorname{fract}(t) - 1`, and it takes values in
$`[-1/4, 0]`. Half of it is the periodic kernel $`P_2` against which a sawtooth remainder
$`\operatorname{fract}(t) - 1/2` is integrated by parts in Euler–Maclaurin type estimates.

## Main declarations

* {forward}`Int.continuous_fract_sq_sub_fract`, {forward}`Int.continuous_fract_sub_fract_sq`:
  {lean}`fun t : ℝ ↦ Int.fract t ^ 2 - Int.fract t` and
  {lean}`fun t : ℝ ↦ Int.fract t - Int.fract t ^ 2` are continuous.
* {forward}`Int.hasDerivWithinAt_fract_sq_sub_fract`: the right derivative of
  $`\operatorname{fract}(t)^2 - \operatorname{fract}(t)` at $`t` is $`2\operatorname{fract}(t) - 1`.
* {forward}`Int.abs_fract_sq_sub_fract_le`:
  {lean}`∀ t : ℝ, |Int.fract t ^ 2 - Int.fract t| ≤ 1 / 4`.
* {forward}`Int.fract_sub_fract_sq_nonneg`, {forward}`Int.fract_sub_fract_sq_le`:
  $`0 \le \operatorname{fract}(t) - \operatorname{fract}(t)^2 \le 1 / 4`.
-/

public section

open Set Filter

namespace Int

/-- The function {lean}`fun t : ℝ ↦ Int.fract t ^ 2 - Int.fract t` is continuous: $`x^2 - x` agrees
at $`0` and $`1`. -/
theorem continuous_fract_sq_sub_fract : Continuous fun t : ℝ ↦ fract t ^ 2 - fract t :=
  ContinuousOn.comp_fract'' (f := fun x : ℝ ↦ x ^ 2 - x) (by fun_prop) (by norm_num)

/-- The function {lean}`fun t : ℝ ↦ Int.fract t - Int.fract t ^ 2` is continuous: $`x - x^2` agrees
at $`0` and $`1`. -/
theorem continuous_fract_sub_fract_sq : Continuous fun t : ℝ ↦ fract t - fract t ^ 2 :=
  continuous_fract_sq_sub_fract.neg.congr fun _ ↦ neg_sub _ _

/-- The function {lean}`fun t : ℝ ↦ Int.fract t ^ 2 - Int.fract t` has right derivative
$`2\operatorname{fract}(t) - 1` at every point. -/
theorem hasDerivWithinAt_fract_sq_sub_fract (t : ℝ) :
    HasDerivWithinAt (fun u : ℝ ↦ fract u ^ 2 - fract u) (2 * fract t - 1) (Ioi t) t := by
  have hp : HasDerivAt (fun u : ℝ ↦ (u - ⌊t⌋) ^ 2 - (u - ⌊t⌋)) (2 * fract t - 1) t := by
    have h := (((hasDerivAt_id' t).sub_const (⌊t⌋ : ℝ)).pow 2).sub
      ((hasDerivAt_id' t).sub_const (⌊t⌋ : ℝ))
    refine h.congr_deriv ?_
    rw [← self_sub_floor]
    ring
  refine hp.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [← self_sub_floor])
  filter_upwards [Ioo_mem_nhdsGT (lt_floor_add_one t)] with u hu
  have hfl : ⌊u⌋ = ⌊t⌋ := by
    rw [floor_eq_iff]
    exact ⟨(floor_le t).trans hu.1.le, hu.2⟩
  rw [← self_sub_floor, hfl]

/-- {lean}`|fract t ^ 2 - fract t| ≤ 1 / 4`, since {lean}`fract t ∈ Set.Ico (0 : ℝ) 1`. -/
theorem abs_fract_sq_sub_fract_le (t : ℝ) : |fract t ^ 2 - fract t| ≤ 1 / 4 := by
  have h0 := fract_nonneg t
  have h1 := fract_lt_one t
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (fract t - 1 / 2)]

/-- {lean}`0 ≤ fract t - fract t ^ 2`, since {lean}`fract t ∈ Set.Ico (0 : ℝ) 1`. -/
theorem fract_sub_fract_sq_nonneg (t : ℝ) : 0 ≤ fract t - fract t ^ 2 := by
  nlinarith [fract_nonneg t, fract_lt_one t]

/-- {lean}`fract t - fract t ^ 2 ≤ 1 / 4`, with equality at half-integers. -/
theorem fract_sub_fract_sq_le (t : ℝ) : fract t - fract t ^ 2 ≤ 1 / 4 := by
  nlinarith [sq_nonneg (fract t - 1 / 2)]

end Int
