/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Constructions.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# The probability that independent draws all miss a set

If a set $`s` has mass at least $`m` under a probability measure $`\mu`, then $`n` independent draws
from $`\mu` all miss $`s` with probability $`\mu {s^c}^n \le (1 - m)^n \le \exp (-(n m))`. Summed
over the members of a finite cover, this is the union bound behind covering and coupon-collector
estimates for samples. The bounds hold for every real $`m`, and for the zero measure as well.

## Main results

* {forward}`MeasureTheory.measure_compl_pow_le_exp_neg`: $`\mu {s^c}^n \le \exp (-(n m))`.
* {forward}`MeasureTheory.measure_pi_univ_pi_compl_le_exp_neg`: the same bound for the event that
  all coordinates of a point lie outside $`s`, in the product space carrying the product measure
  {name (full := MeasureTheory.Measure.pi)}`Measure.pi` of copies of $`\mu`.
-/

public section

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ] {s : Set Ω}
  {m : ℝ}

/-- If a null-measurable set {lean}`s` has mass at least {lean}`m` under a probability (or zero)
measure {lean}`μ`, then the {lean}`n`-th power of the mass of its complement is at most
$`\exp(-(n(m)))`. -/
theorem measure_compl_pow_le_exp_neg (hs : NullMeasurableSet s μ) (h : ENNReal.ofReal m ≤ μ s)
    (n : ℕ) : μ sᶜ ^ n ≤ ENNReal.ofReal (Real.exp (-(n * m))) := by
  have hle : μ sᶜ ≤ ENNReal.ofReal (Real.exp (-m)) := by
    rw [measure_compl₀ hs (measure_ne_top μ s), tsub_le_iff_right]
    calc μ Set.univ ≤ ENNReal.ofReal 1 := by simpa using prob_le_one
      _ ≤ ENNReal.ofReal (Real.exp (-m) + m) :=
        ENNReal.ofReal_le_ofReal (by linarith [Real.one_sub_le_exp_neg m])
      _ ≤ ENNReal.ofReal (Real.exp (-m)) + μ s := ENNReal.ofReal_add_le.trans (by gcongr)
  calc μ sᶜ ^ n ≤ ENNReal.ofReal (Real.exp (-m)) ^ n := pow_le_pow_left hle n
    _ = ENNReal.ofReal (Real.exp (-(n * m))) := by
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul, mul_neg]

/-- *Independent draws miss a set of mass {lean}`m` with exponentially small probability.* If a
null-measurable set {lean}`s` has mass at least {lean}`m` under a probability (or zero) measure
{lean}`μ`, then under the product measure {lean}`Measure.pi fun _ : ι ↦ μ` all coordinates lie
outside {lean}`s` with probability at most {lean}`Real.exp (-(Fintype.card ι * m))`. -/
theorem measure_pi_univ_pi_compl_le_exp_neg {ι : Type*} [Fintype ι] (hs : NullMeasurableSet s μ)
    (h : ENNReal.ofReal m ≤ μ s) :
    Measure.pi (fun _ : ι ↦ μ) (Set.univ.pi fun _ ↦ sᶜ) ≤
      ENNReal.ofReal (Real.exp (-(Fintype.card ι * m))) := by
  rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ]
  exact measure_compl_pow_le_exp_neg hs h _

end MeasureTheory
