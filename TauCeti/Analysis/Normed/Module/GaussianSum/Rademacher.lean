/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.Cotype.Basic

import TauCeti.Analysis.Normed.Module.GaussianSum.Cotype.Comparison
import scripts.DocRoles

set_option doc.verso true

/-!
# Gaussian sums are dominated by Rademacher sums under cotype $`2`

If a real normed space $`Y` has Gaussian cotype $`2` with constant $`C` (in particular if it has
Rademacher cotype $`2` with constant $`C`), then the Gaussian second moment of every finite family
$`y` is controlled by its Rademacher second moment:
$`G_2(y) = \left(\mathbb{E}_g \left\|\sum_i g_i y_i\right\|^2\right)^{1/2} \le 4 \sqrt{3}\, C\, R_2(y)`.

The proof applies the threshold comparison
{name (full := TauCeti.gaussianSecondMoment_le_two_mul_rademacherSecondMoment)}`gaussianSecondMoment_le_two_mul_rademacherSecondMoment`
at $`t = 2 \sqrt{3} C` together with the tail certificate
{name (full := TauCeti.mul_sqrt_setIntegral_sq_tail_gaussianReal_le)}`mul_sqrt_setIntegral_sq_tail_gaussianReal_le`
(and {name (full := TauCeti.HasGaussianCotype.subsingleton_of_lt_one)}`subsingleton_of_lt_one` when
$`C = 0`). Combining this with Gaussian cotype $`2` yields Rademacher cotype $`2` with constant
$`4 \sqrt{3} C^2`.

## Main declarations

* {forward}`TauCeti.HasGaussianCotype.gaussianSecondMoment_le`,
  {forward}`TauCeti.HasCotype.gaussianSecondMoment_le`: $`G_2(y) \le 4 \sqrt{3} C R_2(y)` under
  Gaussian or Rademacher cotype $`2` with constant $`C`.
* {forward}`TauCeti.HasGaussianCotype.hasCotype_two`: Gaussian cotype $`2` implies Rademacher cotype
  $`2` with constant $`4 \sqrt{3} C^2`.

## References

* G. Pisier, _Factorization of Linear Operators and Geometry of Banach Spaces_, CBMS Regional
  Conference Series in Mathematics 60, AMS, 1986, §3, pp. 33–37.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace TauCeti

section GaussianSecondMoment

variable {ι Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ι] [DecidableEq ι]
  {C : ℝ≥0}

/-- *Gaussian sums under Gaussian cotype $`2`.* If {lean}`Y` has Gaussian cotype $`2` with constant
{lean}`C`, the Gaussian second moment of every finite family is at most $`4 \sqrt{3} C` times its
Rademacher second moment: $`G_2(y) \le 4 \sqrt{3} C R_2(y)`. -/
theorem HasGaussianCotype.gaussianSecondMoment_le (h : HasGaussianCotype Y 2 C) (y : ι → Y) :
    gaussianSecondMoment y ≤ 4 * √3 * C * rademacherSecondMoment y := by
  rcases eq_or_ne C 0 with rfl | hC
  · have : Subsingleton Y := h.subsingleton_of_lt_one one_pos
    simp [Subsingleton.elim y 0]
  have : 0 < (C : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hC)
  have ht : 0 < 2 * √3 * (C : ℝ) := by positivity
  have htail :
      (C : ℝ) * √(∫ r in {r : ℝ | 2 * √3 * (C : ℝ) < |r|}, r ^ 2 ∂gaussianReal 0 1) ≤
        1 / 2 :=
    mul_sqrt_setIntegral_sq_tail_gaussianReal_le ht (by
      rw [show (C : ℝ) * √3 / (2 * √3 * (C : ℝ)) = 1 / 2 by field_simp])
  refine (gaussianSecondMoment_le_two_mul_rademacherSecondMoment h htail y).trans_eq ?_
  ring

/-- *Gaussian sums under cotype $`2`.* If {lean}`Y` has Rademacher cotype $`2` with constant
{lean}`C`, then $`G_2(y) \le 4 \sqrt{3} C R_2(y)` for every finite family {lean}`y`. -/
theorem HasCotype.gaussianSecondMoment_le (h : HasCotype Y 2 C) (y : ι → Y) :
    gaussianSecondMoment y ≤ 4 * √3 * C * rademacherSecondMoment y :=
  h.hasGaussianCotype_two.gaussianSecondMoment_le y

end GaussianSecondMoment

/-- Gaussian cotype $`2` with constant {lean}`C` implies Rademacher cotype $`2` with constant
$`4 \sqrt{3} C^2`. -/
theorem HasGaussianCotype.hasCotype_two {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : ℝ≥0} (hY : HasGaussianCotype Y 2 C) :
    HasCotype Y 2 (4 * NNReal.sqrt 3 * C ^ 2) := by
  rw [hasCotype_iff]
  intro n y
  calc
    ‖WithLp.toLp 2 y‖ ≤ C * gaussianSecondMoment y := hY.norm_toLp_le y
    _ ≤ C * (4 * √3 * C * rademacherSecondMoment y) := by
      gcongr
      exact hY.gaussianSecondMoment_le y
    _ = ((4 * NNReal.sqrt 3 * C ^ 2 : ℝ≥0) : ℝ) * rademacherSecondMoment y := by
      push_cast
      ring

end TauCeti
