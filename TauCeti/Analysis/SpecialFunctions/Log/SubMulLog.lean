/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The function $`x \mapsto x - \rho \log x`

For $`\rho \ge 0` the function $`x \mapsto x - \rho \log x` is convex on $`(0, \infty)`, with
derivative $`1 - \rho / x`; for $`\rho > 0` it has its minimum at $`x = \rho`. It is the building
block of the first integrals of the SIR epidemic model and of the Lotka–Volterra equations. This
file proves its tangent line inequality from {name}`Real.log_le_sub_one_of_pos`, that it is strictly
decreasing on $`(0, \rho]` and strictly increasing on $`[\rho, \infty)`, and that for $`\rho > 0`
its sublevel sets in $`(0, \infty)` are compact, since it tends to $`\infty` both at $`0` and at
$`\infty`.

## Main results

* {forward}`Real.sub_mul_one_sub_div_le_sub_mul_log_sub_sub_mul_log`: the tangent line inequality at
  $`a`.
* {forward}`Real.sub_mul_one_sub_div_lt_sub_mul_log_sub_sub_mul_log`: its strict form for
  $`b \ne a`, $`\rho > 0`.
* {forward}`Real.strictAntiOn_sub_mul_log`: $`x \mapsto x - \rho \log x` is strictly decreasing on
  $`(0, \rho]`.
* {forward}`Real.strictMonoOn_sub_mul_log`: for $`\rho \ge 0`, $`x \mapsto x - \rho \log x` is
  strictly increasing on $`[\rho, \infty)`.
* {forward}`Real.sub_mul_log_le_sub_mul_log`: for $`\rho \ge 0`, the value of
  $`x \mapsto x - \rho \log x` at $`\rho` is a lower bound for it on $`(0, \infty)`, and its minimum
  there when $`\rho > 0`.
* {forward}`Real.isCompact_setOf_sub_mul_log_le`: for $`\rho > 0`, the sublevel sets of
  $`x \mapsto x - \rho \log x` in $`(0, \infty)` are compact.
-/

public section

open Set

namespace Real

/-- The tangent line inequality for the convex function $`x \mapsto x - \rho \log x` at {lean}`a`.
-/
theorem sub_mul_one_sub_div_le_sub_mul_log_sub_sub_mul_log {ρ a b : ℝ} (hρ : 0 ≤ ρ) (ha : 0 < a)
    (hb : 0 < b) : (b - a) * (1 - ρ / a) ≤ (b - ρ * log b) - (a - ρ * log a) := by
  have hlog := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne'] at hlog
  have key : ρ * (log b - log a) ≤ ρ * (b / a - 1) := mul_le_mul_of_nonneg_left hlog hρ
  have hexp : (b - a) * (1 - ρ / a) = b - a - ρ * (b / a - 1) := by
    field_simp
  rw [hexp]
  linarith

/-- The strict tangent line inequality for $`x \mapsto x - \rho \log x` at {lean}`a`, for
$`\rho > 0` and $`b \ne a`. -/
theorem sub_mul_one_sub_div_lt_sub_mul_log_sub_sub_mul_log {ρ a b : ℝ} (hρ : 0 < ρ) (ha : 0 < a)
    (hb : 0 < b) (hab : b ≠ a) : (b - a) * (1 - ρ / a) < (b - ρ * log b) - (a - ρ * log a) := by
  have hlog := log_lt_sub_one_of_pos (div_pos hb ha) (mt (div_eq_one_iff_eq ha.ne').1 hab)
  rw [log_div hb.ne' ha.ne'] at hlog
  have key : ρ * (log b - log a) < ρ * (b / a - 1) := mul_lt_mul_of_pos_left hlog hρ
  have hexp : (b - a) * (1 - ρ / a) = b - a - ρ * (b / a - 1) := by
    field_simp
  rw [hexp]
  linarith

/-- The function $`x \mapsto x - \rho \log x` is strictly decreasing on $`(0, \rho]`. -/
theorem strictAntiOn_sub_mul_log (ρ : ℝ) : StrictAntiOn (fun x ↦ x - ρ * log x) (Ioc 0 ρ) := by
  intro x hx y hy hxy
  -- The tangent line at `y` puts the value at `x < y ≤ ρ` strictly above the value at `y`.
  have hnonpos : 1 - ρ / y ≤ 0 := by
    rw [sub_nonpos, one_le_div hy.1]
    exact hy.2
  linarith [sub_mul_one_sub_div_lt_sub_mul_log_sub_sub_mul_log (hy.1.trans_le hy.2) hy.1 hx.1
    hxy.ne, mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hxy.le) hnonpos]

/-- For $`\rho \ge 0`, the function $`x \mapsto x - \rho \log x` is strictly increasing on
$`[\rho, \infty)`. -/
theorem strictMonoOn_sub_mul_log {ρ : ℝ} (hρ : 0 ≤ ρ) :
    StrictMonoOn (fun x ↦ x - ρ * log x) (Ici ρ) := by
  rcases hρ.eq_or_lt with rfl | hρ
  · intro x _ y _ hxy
    simpa using hxy
  intro x hx y _ hxy
  -- The tangent line at `ρ ≤ x < y` puts the value at `y` strictly above the value at `x`.
  have hx₀ : 0 < x := hρ.trans_le hx
  have hnonneg : 0 ≤ 1 - ρ / x := by
    rw [sub_nonneg, div_le_one hx₀]
    exact hx
  linarith [sub_mul_one_sub_div_lt_sub_mul_log_sub_sub_mul_log hρ hx₀ (hx₀.trans hxy) hxy.ne',
    mul_nonneg (sub_nonneg.2 hxy.le) hnonneg]

/-- For $`\rho \ge 0`, the value of $`x \mapsto x - \rho \log x` at {lean}`ρ` is a lower bound for
it on $`(0, \infty)`, and its minimum there when $`\rho > 0`. (For $`\rho = 0` the left side is $`0`
via {lean}`Real.log 0 = 0`, and this bound is not attained on $`(0, \infty)`.) -/
theorem sub_mul_log_le_sub_mul_log {ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : 0 < x) :
    ρ - ρ * log ρ ≤ x - ρ * log x := by
  rcases hρ.eq_or_lt with rfl | hρ
  · simpa using hx.le
  have h := sub_mul_one_sub_div_le_sub_mul_log_sub_sub_mul_log hρ.le hρ hx
  rw [div_self hρ.ne', sub_self, mul_zero] at h
  linarith

/-- For $`\rho > 0`, every sublevel set of $`x \mapsto x - \rho \log x` in $`(0, \infty)` is
compact: it lies in the interval $`[\exp (-A / \rho), 2 A - (2 \rho - 2 \rho \log (2 \rho))]`. -/
theorem isCompact_setOf_sub_mul_log_le {ρ : ℝ} (hρ : 0 < ρ) (A : ℝ) :
    IsCompact {x : ℝ | 0 < x ∧ x - ρ * log x ≤ A} := by
  set I := Icc (exp (-A / ρ)) (2 * A - (2 * ρ - 2 * ρ * log (2 * ρ)))
  have hset : {x : ℝ | 0 < x ∧ x - ρ * log x ≤ A} = I ∩ (fun x ↦ x - ρ * log x) ⁻¹' Iic A := by
    ext x
    refine ⟨fun ⟨hx, h⟩ ↦ ⟨⟨?_, ?_⟩, h⟩, fun ⟨hI, h⟩ ↦ ⟨(exp_pos _).trans_le hI.1, h⟩⟩
    · -- Since `x > 0`, `-ρ log x ≤ A`.
      rw [← exp_log hx, exp_le_exp, div_le_iff₀ hρ]
      linarith
    · -- `x - ρ log x = x / 2 + (x - 2 ρ log x) / 2`, and the second term is at least its minimum.
      linarith [sub_mul_log_le_sub_mul_log (by positivity : 0 ≤ 2 * ρ) hx]
  have hcont : ContinuousOn (fun x ↦ x - ρ * log x) I :=
    continuousOn_id.sub (continuousOn_const.mul
      (continuousOn_log.mono fun x hx ↦ ((exp_pos _).trans_le hx.1).ne'))
  rw [hset]
  exact isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left

end Real
