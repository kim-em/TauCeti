/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Analysis.Real.Pi.Bounds
import scripts.DocRoles

set_option doc.verso true

/-!
# Class number one from a small discriminant

Minkowski's bound, in the form of Mathlib's
{name}`NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt`, makes $`\mathcal{O} K` a
principal ideal domain as soon as
$`|\operatorname{discr} K| < \left(2 (\pi/4)^{r_2} n^n/n!\right)^2`, where $`n = [K : \mathbb{Q}]`
and $`r_2` is the number of complex places. In degree two the right-hand side is $`16` for
$`r_2 = 0` and $`\pi^2 > 9` for $`r_2 = 1`; in degree three it is $`81` for $`r_2 = 0` and
$`(9\pi/4)^2 > 49` for $`r_2 = 1`. This file records the integer thresholds: a quadratic field with
$`|\operatorname{discr} K| \le 9`, a real quadratic field with $`|\operatorname{discr} K| \le 15`,
and a cubic field with $`|\operatorname{discr} K| \le 49` have class number $`1`.

The proofs follow the pattern of Mathlib's
{name (scope := "Mathlib.NumberTheory.NumberField.Cyclotomic.PID")}`IsCyclotomicExtension.Rat.three_pid`
and
{name (scope := "Mathlib.NumberTheory.NumberField.Cyclotomic.PID") (full := IsCyclotomicExtension.Rat.five_pid)}`five_pid`
in {module -checked}`Mathlib.NumberTheory.NumberField.Cyclotomic.PID`, with the discriminant bounded
by an integer instead of computed; the two signature-independent results split into the cases
$`r_2 = 0` and $`r_2 = 1`, and the real quadratic result fixes $`r_2 = 0`.

## Main results

* {forward}`TauCeti.NumberField.isPrincipalIdealRing_of_finrank_eq_two_of_natAbs_discr_le_nine`: a
  quadratic field with $`|\operatorname{discr} K| \le 9` has $`\mathcal{O} K` a principal ideal
  domain.
* {forward (full := TauCeti.NumberField.isPrincipalIdealRing_of_finrank_eq_two_of_nrComplexPlaces_eq_zero_of_natAbs_discr_le_fifteen)}`isPrincipalIdealRing_of_finrank_eq_two_of_nrComplexPlaces_eq_zero_of_natAbs_discr_le_fifteen`
  (in the same namespace): a real quadratic field with $`|\operatorname{discr} K| \le 15` has
  $`\mathcal{O} K` a principal ideal domain.
* {forward}`TauCeti.NumberField.isPrincipalIdealRing_of_finrank_eq_three_of_natAbs_discr_le_forty_nine`:
  a cubic field with $`|\operatorname{discr} K| \le 49` has $`\mathcal{O} K` a principal ideal
  domain.
-/

public section

open NumberField NumberField.InfinitePlace Real

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- *Quadratic fields of discriminant at most $`9` in absolute value have class number $`1`.*
Minkowski's bound $`(4/\pi)^{r_2} \cdot \sqrt{|\operatorname{discr} K|} / 2` is below $`2` when
{lean}`|discr K| < 16` for real {lean}`K` and when $`|\operatorname{discr} K| < \pi^2` for imaginary
{lean}`K`; $`9` is below both thresholds. -/
theorem isPrincipalIdealRing_of_finrank_eq_two_of_natAbs_discr_le_nine
    (hfin : Module.finrank ℚ K = 2) (hdisc : (discr K).natAbs ≤ 9) :
    IsPrincipalIdealRing (𝓞 K) := by
  refine NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt ?_
  have h9 : ((|discr K| : ℤ) : ℝ) ≤ 9 := by rw [← Nat.cast_natAbs]; exact_mod_cast hdisc
  have := card_add_two_mul_card_eq_rank K
  obtain hr | hr : nrComplexPlaces K = 0 ∨ nrComplexPlaces K = 1 := by omega
  · rw [hfin, hr]
    exact h9.trans_lt (by norm_num [Nat.factorial])
  · rw [hfin, hr]
    exact h9.trans_lt (by norm_num [Nat.factorial]; nlinarith [pi_gt_three])

/-- *Real quadratic fields of discriminant at most $`15` have class number $`1`.* Minkowski's
bound {lean}`√|discr K| / 2` is below $`2` when {lean}`|discr K| < 16`. -/
theorem isPrincipalIdealRing_of_finrank_eq_two_of_nrComplexPlaces_eq_zero_of_natAbs_discr_le_fifteen
    (hfin : Module.finrank ℚ K = 2) (hr : nrComplexPlaces K = 0)
    (hdisc : (discr K).natAbs ≤ 15) : IsPrincipalIdealRing (𝓞 K) := by
  refine NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt ?_
  have h15 : ((|discr K| : ℤ) : ℝ) ≤ 15 := by rw [← Nat.cast_natAbs]; exact_mod_cast hdisc
  rw [hfin, hr]
  exact h15.trans_lt (by norm_num)

/-- *Cubic fields of discriminant at most $`49` in absolute value have class number $`1`.*
Minkowski's bound $`(4/\pi)^{r_2} \cdot (2/9) \cdot \sqrt{|\operatorname{discr} K|}` is below $`2`
when {lean}`|discr K| < 81` for totally real {lean}`K` and when
$`|\operatorname{discr} K| < (9\pi/4)^2` for {lean}`K` with a complex place; $`49` is below both
thresholds. -/
theorem isPrincipalIdealRing_of_finrank_eq_three_of_natAbs_discr_le_forty_nine
    (hfin : Module.finrank ℚ K = 3) (hdisc : (discr K).natAbs ≤ 49) :
    IsPrincipalIdealRing (𝓞 K) := by
  refine NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt ?_
  have h49 : ((|discr K| : ℤ) : ℝ) ≤ 49 := by rw [← Nat.cast_natAbs]; exact_mod_cast hdisc
  have := card_add_two_mul_card_eq_rank K
  obtain hr | hr : nrComplexPlaces K = 0 ∨ nrComplexPlaces K = 1 := by omega
  · rw [hfin, hr]
    exact h49.trans_lt (by norm_num [Nat.factorial])
  · rw [hfin, hr]
    exact h49.trans_lt (by norm_num [Nat.factorial]; nlinarith [pi_gt_d2])

end TauCeti.NumberField
