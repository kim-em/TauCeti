/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.BigOStar
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Pi.Bounds
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples of the explicit error predicate

These examples pin down the reading of {name}`TauCeti.BigOStar` applied to $`a`, $`b` and $`e`,
written $`a = b + O\cdot(e)`, against nearby readings that would be wrong:

* {forward (full := TauCeti.BigOStarExamples.pi_bigOStar_three)}`pi_bigOStar_three` and
  {forward (full := TauCeti.BigOStarExamples.not_pi_bigOStar_three)}`not_pi_bigOStar_three`:
  $`\pi = 3 + O\cdot(0.1416)` holds and $`\pi = 3 + O\cdot(0.1415)` fails, since
  $`\pi - 3 = 0.14159\ldots`; the displayed error is a two-sided bound on the absolute difference.
* {forward (full := TauCeti.BigOStarExamples.not_pi_bigOStar_four_zero)}`not_pi_bigOStar_four_zero`:
  $`\pi = 4 + O\cdot(0)` fails although $`\pi \le 4 + 0`, so the predicate is not the one-sided
  bound $`a \le b + e`.
* {forward (full := TauCeti.BigOStarExamples.not_one_bigOStar_one_neg_one)}`not_one_bigOStar_one_neg_one`:
  $`1 = 1 + O\cdot(-1)` fails, so a negative error is never admissible, unlike under a reading
  $`\|a - b\| \le |e|`.
* {forward (full := TauCeti.BigOStarExamples.I_bigOStar_zero_one)}`I_bigOStar_zero_one` and
  {forward (full := TauCeti.BigOStarExamples.one_bigOStar_zero_one)}`one_bigOStar_zero_one`:
  $`i = 0 + O\cdot(1)` holds in $`\mathbb{C}`, and $`1 = 0 + O\cdot(1)` holds in $`\mathbb{R}`, so
  the error is absolute: the relative reading $`\|a - b\| \le e \|b\|` would require $`1 \le 0`.
-/

public section

namespace TauCeti.BigOStarExamples

open Real

/-- $`\pi = 3 + O\cdot(0.1416)`. -/
theorem pi_bigOStar_three : BigOStar π 3 0.1416 := by
  rw [bigOStar_iff_sub_le_and_le_add]
  constructor <;> linarith [pi_gt_d4, pi_lt_d4]

/-- $`\pi = 3 + O\cdot(0.1415)` fails, since $`\pi - 3 > 0.1415`. -/
theorem not_pi_bigOStar_three : ¬BigOStar π 3 0.1415 := by
  rw [bigOStar_iff_sub_le_and_le_add]
  rintro ⟨-, h⟩
  linarith [pi_gt_d4]

/-- $`\pi = 4 + O\cdot(0)` fails, although $`\pi \le 4 + 0`. -/
theorem not_pi_bigOStar_four_zero : ¬BigOStar π 4 0 ∧ π ≤ 4 + 0 := by
  rw [bigOStar_zero_iff]
  exact ⟨pi_lt_four.ne, by linarith [pi_lt_four]⟩

/-- $`1 = 1 + O\cdot(-1)` fails: a negative error is never admissible. -/
theorem not_one_bigOStar_one_neg_one : ¬BigOStar (1 : ℝ) 1 (-1) := by
  simp

/-- $`i = 0 + O\cdot(1)` holds in $`\mathbb{C}`, with equality $`\|i\| = 1`. -/
theorem I_bigOStar_zero_one : BigOStar Complex.I 0 1 := by
  simp

/-- $`1 = 0 + O\cdot(1)` holds, while the relative bound $`\|1 - 0\| \le 1 \cdot \|0\|` fails. -/
theorem one_bigOStar_zero_one : BigOStar (1 : ℝ) 0 1 ∧ ¬‖(1 : ℝ) - 0‖ ≤ 1 * ‖(0 : ℝ)‖ := by
  simp

end TauCeti.BigOStarExamples
