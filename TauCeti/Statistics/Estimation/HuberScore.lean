/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import TauCeti.Algebra.Order.Group.MinMax
import scripts.DocRoles

set_option doc.verso true

/-!
# The Huber score

The Huber score $`\psi_k(x) = \max (-k) (\min k x)` is the identity clipped to $`[-k, k]`, the score
of Huber's location M-estimator (van der Vaart, _Asymptotic Statistics_, Examples 5.4 and 5.28).

## Main definitions

* {forward_lean}`TauCeti.huberScore k x`: the Huber score {forward_lean}`max (-k) (min k x)`.

## Main results

* {forward}`TauCeti.abs_huberScore_le`: for $`k \ge 0`, $`|\psi_k(x)| \le k`.
* {forward}`TauCeti.sub_huberScore_mul_huberScore_sub_nonneg`: for $`|y| \le k`,
  $`(y - \psi_k(x)) (\psi_k(x) - x) \ge 0`, the variational inequality of $`\psi_k(x)` as the
  nearest point of $`[-k, k]` to $`x`.

The definition and its basic bounds are adapted from the project lean-CKSD
([https://github.com/bjbraams/lean-CKSD][leanCKSD]), files CKSD/Asymptotics/Basic.lean and
CKSD/Asymptotics/Robustness.lean.

[leanCKSD]: https://github.com/bjbraams/lean-CKSD
-/

public section

namespace TauCeti

/-- The *Huber score* $`\psi_k(x) = \max (-k) (\min k x)`: the identity clipped to $`[-k, k]` when
$`k \ge 0`. For $`k < 0` it is the constant $`-k`. -/
noncomputable def huberScore (k x : ℝ) : ℝ := max (-k) (min k x)

/-- The defining formula of the Huber score. -/
theorem huberScore_def (k x : ℝ) : huberScore k x = max (-k) (min k x) := (rfl)

/-- The Huber score is the identity on $`[-k, k]`. -/
theorem huberScore_of_abs_le {k x : ℝ} (h : |x| ≤ k) : huberScore k x = x := by
  rw [huberScore_def]
  exact max_neg_min_eq_self_of_abs_le h

/-- The Huber score is $`-k` at and below $`-k`. -/
theorem huberScore_of_le_neg {k x : ℝ} (h : x ≤ -k) : huberScore k x = -k :=
  max_eq_left (min_le_of_right_le h)

/-- For $`k \ge 0`, the Huber score is {lean}`k` at and above {lean}`k`. -/
theorem huberScore_of_ge {k x : ℝ} (hk : 0 ≤ k) (h : k ≤ x) : huberScore k x = k := by
  rw [huberScore_def, min_eq_left h, max_eq_right (by linarith)]

/-- The Huber score is bounded by the clipping constant. -/
theorem abs_huberScore_le {k : ℝ} (hk : 0 ≤ k) (x : ℝ) : |huberScore k x| ≤ k :=
  (abs_max_min_le k x).trans_eq (abs_of_nonneg hk)

/-- The Huber score is continuous. -/
@[fun_prop]
theorem continuous_huberScore (k : ℝ) : Continuous (huberScore k) := by
  unfold huberScore
  fun_prop

/-- The Huber score is measurable. -/
@[fun_prop]
theorem measurable_huberScore (k : ℝ) : Measurable (huberScore k) :=
  (continuous_huberScore k).measurable

/-- The variational inequality of the clipping: for every {lean}`y` with $`|y| \le k`,
$`(y - \psi_k(x)) (\psi_k(x) - x) \ge 0`, that is, $`\psi_k(x)` is the nearest point of $`[-k, k]`
to {lean}`x`. -/
theorem sub_huberScore_mul_huberScore_sub_nonneg {k y : ℝ} (hy : |y| ≤ k) (x : ℝ) :
    0 ≤ (y - huberScore k x) * (huberScore k x - x) := by
  have hk : 0 ≤ k := (abs_nonneg y).trans hy
  obtain ⟨hy₁, hy₂⟩ := abs_le.1 hy
  rcases le_total x (-k) with h | h
  · rw [huberScore_of_le_neg h]
    exact mul_nonneg (by linarith) (by linarith)
  rcases le_total x k with h' | h'
  · rw [huberScore_of_abs_le (abs_le.2 ⟨h, h'⟩)]
    simp
  · rw [huberScore_of_ge hk h']
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

end TauCeti
