/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Complex.ExponentialBounds
import scripts.DocRoles

set_option doc.verso true

/-!
# The inverse of the normalized hyperbolic sine

Mathlib's {module}`Mathlib.Analysis.SpecialFunctions.Arsinh` introduces {name}`Real.arsinh`, the
inverse of {name}`Real.sinh`, and proves that it is strictly monotone and smooth, with derivative
$`1 / \sqrt{1 + x^2}`. This file studies the inverse $`\beta` of the _normalized_ hyperbolic sine
$`t \mapsto \operatorname{sinh}(t) / \operatorname{sinh}(1) = (e^t - e^{-t}) / (e - e^{-1})`, which
is the rescaling of {name}`Real.arsinh` that fixes $`0` and $`\pm 1`.

## Main declarations

* {forward}`TauCeti.normalizedArsinh`: the function
  $`\beta(s) = \operatorname{arsinh}(\operatorname{sinh}(1) \cdot s)`, inverse to
  {lean}`fun t : ℝ => Real.sinh t / Real.sinh 1` ({forward}`TauCeti.sinh_normalizedArsinh_div`,
  {forward}`TauCeti.normalizedArsinh_sinh_div`).
* {forward}`TauCeti.normalizedArsinh_strictMono`,
  {forward}`TauCeti.abs_normalizedArsinh_lt_one_iff`: $`\beta` is increasing, odd, fixes $`0` and
  $`\pm 1`, and so maps $`(-1, 1)` onto itself.
* {forward}`TauCeti.analyticAt_normalizedArsinh`: $`\beta` is analytic at every point.
* {forward}`TauCeti.deriv_normalizedArsinh_pos`, {forward}`TauCeti.deriv_normalizedArsinh_le_two`,
  {forward}`TauCeti.abs_mul_deriv_normalizedArsinh_le_one`: the derivative satisfies
  $`0 < \beta' s \le 2` and $`|s| \cdot \beta'(s) \le 1`, that is,
  $`|\beta' s| \le \min 2 (1 / |s|)` for $`s \ne 0`.
* {forward}`TauCeti.lipschitzWith_normalizedArsinh`,
  {forward}`TauCeti.abs_normalizedArsinh_mul_sub_normalizedArsinh_mul_le`: the integrated forms of
  these bounds, $`|\beta(s) - \beta(s')| \le 2 \cdot |s - s'|` and
  $`|\beta(a \cdot s) - \beta(b \cdot s)| \le |\log a - \log b|` for $`a, b > 0`.
* {forward}`Real.cosh_two_mul_arsinh`: $`\cosh(2 \operatorname{arsinh}(x)) = 1 + 2 x^2`.

Where it is used: {module -checked}`TauCeti.Analysis.Analytic.HeightCompression` compresses the
height of a cylinder $`E \times \mathbb{R}` by $`\beta`, following S. Łojasiewicz, _Triangulation of
semi-analytic sets_, Annali della Scuola Normale Superiore di Pisa (3) 18 (1964), 449–474, §2, Lemma
10.
-/

public section

open Real

namespace TauCeti

/-- The inverse $`\beta` of the normalized hyperbolic sine
{lean}`fun t : ℝ => Real.sinh t / Real.sinh 1`, that is, of
$`t \mapsto (e^t - e^{-t}) / (e - e^{-1})`:
$`\beta(s) = \operatorname{arsinh}(\operatorname{sinh}(1) \cdot s)`. It is an increasing analytic
bijection of $`\mathbb{R}` fixing $`0` and $`\pm 1`. -/
noncomputable def normalizedArsinh (s : ℝ) : ℝ :=
  arsinh (sinh 1 * s)

theorem normalizedArsinh_apply (s : ℝ) : normalizedArsinh s = arsinh (sinh 1 * s) :=
  (rfl)

@[simp]
theorem sinh_normalizedArsinh_div (s : ℝ) : sinh (normalizedArsinh s) / sinh 1 = s := by
  rw [normalizedArsinh_apply, sinh_arsinh, mul_div_cancel_left₀ _ (sinh_pos_iff.2 one_pos).ne']

@[simp]
theorem normalizedArsinh_sinh_div (t : ℝ) : normalizedArsinh (sinh t / sinh 1) = t := by
  rw [normalizedArsinh_apply, mul_div_cancel₀ _ (sinh_pos_iff.2 one_pos).ne', arsinh_sinh]

/-- $`\beta` is strictly increasing. -/
theorem normalizedArsinh_strictMono : StrictMono normalizedArsinh := by
  rw [funext normalizedArsinh_apply]
  exact arsinh_strictMono.comp (strictMono_mul_left_of_pos (sinh_pos_iff.2 one_pos))

@[simp]
theorem normalizedArsinh_lt_normalizedArsinh {s s' : ℝ} :
    normalizedArsinh s < normalizedArsinh s' ↔ s < s' :=
  normalizedArsinh_strictMono.lt_iff_lt

@[simp]
theorem normalizedArsinh_le_normalizedArsinh {s s' : ℝ} :
    normalizedArsinh s ≤ normalizedArsinh s' ↔ s ≤ s' :=
  normalizedArsinh_strictMono.le_iff_le

@[simp]
theorem normalizedArsinh_zero : normalizedArsinh 0 = 0 := by
  simp [normalizedArsinh_apply]

@[simp]
theorem normalizedArsinh_one : normalizedArsinh 1 = 1 := by
  simp [normalizedArsinh_apply]

@[simp]
theorem normalizedArsinh_neg (s : ℝ) : normalizedArsinh (-s) = -normalizedArsinh s := by
  simp [normalizedArsinh_apply]

/-- $`\beta` maps the open interval $`(-1, 1)` onto itself, and its complement onto its complement.
-/
@[simp]
theorem abs_normalizedArsinh_lt_one_iff {s : ℝ} : |normalizedArsinh s| < 1 ↔ |s| < 1 := by
  conv_lhs => rw [← normalizedArsinh_one]
  rw [abs_lt, abs_lt, ← normalizedArsinh_neg, normalizedArsinh_lt_normalizedArsinh,
    normalizedArsinh_lt_normalizedArsinh]

/-- $`\beta` is smooth, indeed $`C^n` for every {lean}`n`, including $`n = \omega`. -/
@[fun_prop]
theorem contDiff_normalizedArsinh {n : WithTop ℕ∞} : ContDiff ℝ n normalizedArsinh := by
  rw [funext normalizedArsinh_apply]
  fun_prop

/-- $`\beta` is analytic at every point. -/
@[fun_prop]
theorem analyticAt_normalizedArsinh (s : ℝ) : AnalyticAt ℝ normalizedArsinh s :=
  contDiff_normalizedArsinh.contDiffAt.analyticAt

/-- The derivative of $`\beta` at {lean}`s` is
$`\operatorname{sinh}(1) / \sqrt{1 + (\operatorname{sinh}(1) \cdot s)^2}`. -/
theorem hasDerivAt_normalizedArsinh (s : ℝ) :
    HasDerivAt normalizedArsinh (sinh 1 / √(1 + (sinh 1 * s) ^ 2)) s := by
  rw [funext normalizedArsinh_apply]
  simpa [div_eq_inv_mul] using ((hasDerivAt_id s).const_mul (sinh 1)).arsinh

/-- The derivative of $`\beta` at {lean}`s` is
$`\operatorname{sinh}(1) / \sqrt{1 + (\operatorname{sinh}(1) \cdot s)^2}`. -/
theorem deriv_normalizedArsinh (s : ℝ) :
    deriv normalizedArsinh s = sinh 1 / √(1 + (sinh 1 * s) ^ 2) :=
  (hasDerivAt_normalizedArsinh s).deriv

/-- The derivative of $`\beta` is everywhere positive. -/
theorem deriv_normalizedArsinh_pos (s : ℝ) : 0 < deriv normalizedArsinh s := by
  rw [deriv_normalizedArsinh]
  exact div_pos (sinh_pos_iff.2 one_pos) (sqrt_pos.2 (by positivity))

/-- The derivative of $`\beta` is at most $`2`. -/
theorem deriv_normalizedArsinh_le_two (s : ℝ) : deriv normalizedArsinh s ≤ 2 := by
  have hsinh : sinh 1 < 2 := by
    rw [sinh_eq]
    linarith [exp_pos (-1), exp_one_lt_d9]
  rw [deriv_normalizedArsinh]
  refine (div_le_self (sinh_pos_iff.2 one_pos).le ?_).trans hsinh.le
  exact one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))

/-- For $`s \ne 0`, the derivative of $`\beta` at {lean}`s` is at most $`1 / |s|`. It is stated in
the form $`|s| \cdot \beta'(s) \le 1`, which also holds at $`s = 0`. -/
theorem abs_mul_deriv_normalizedArsinh_le_one (s : ℝ) : |s| * deriv normalizedArsinh s ≤ 1 := by
  have h1 : 0 < sinh 1 := sinh_pos_iff.2 one_pos
  calc |s| * deriv normalizedArsinh s = |sinh 1 * s| / √(1 + (sinh 1 * s) ^ 2) := by
        rw [deriv_normalizedArsinh, abs_mul, abs_of_pos h1]; ring
    _ ≤ 1 := div_le_one_of_le₀ (abs_le_sqrt (le_add_of_nonneg_left zero_le_one)) (sqrt_nonneg _)

/-- $`\beta` is $`2`-Lipschitz, since its derivative is positive and at most $`2`. -/
theorem lipschitzWith_normalizedArsinh : LipschitzWith 2 normalizedArsinh := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun s ↦ (hasDerivAt_normalizedArsinh s).differentiableAt) fun s ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, norm_eq_abs, abs_of_pos (deriv_normalizedArsinh_pos s)]
  exact_mod_cast deriv_normalizedArsinh_le_two s

/-- Rescaling the argument of $`\beta` by positive factors {lean}`a` and {lean}`b` changes its value
by at most {lean}`|log a - log b|`. This is the integrated form of the bound
$`|s| \cdot \beta'(s) \le 1`: the function $`x \mapsto \beta(\exp(x) \cdot s)` is $`1`-Lipschitz. -/
theorem abs_normalizedArsinh_mul_sub_normalizedArsinh_mul_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (s : ℝ) : |normalizedArsinh (a * s) - normalizedArsinh (b * s)| ≤ |log a - log b| := by
  have hd (x : ℝ) : HasDerivAt (fun x ↦ normalizedArsinh (exp x * s))
      (deriv normalizedArsinh (exp x * s) * (exp x * s)) x := by
    rw [deriv_normalizedArsinh]
    exact (hasDerivAt_normalizedArsinh _).comp x ((hasDerivAt_exp x).mul_const s)
  have hL : LipschitzWith 1 fun x ↦ normalizedArsinh (exp x * s) := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hd x).differentiableAt) fun x ↦ ?_
    rw [(hd x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, norm_eq_abs, abs_mul,
      abs_of_pos (deriv_normalizedArsinh_pos _), mul_comm, NNReal.coe_one]
    exact abs_mul_deriv_normalizedArsinh_le_one _
  simpa [Real.dist_eq, exp_log ha, exp_log hb] using hL.dist_le_mul (log a) (log b)

end TauCeti

namespace Real

/-- The hyperbolic cosine of a doubled inverse hyperbolic sine:
$`\cosh(2 \operatorname{arsinh}(x)) = 1 + 2 x^2` for every real {lean}`x`. -/
theorem cosh_two_mul_arsinh (x : ℝ) : cosh (2 * arsinh x) = 1 + 2 * x ^ 2 := by
  rw [cosh_two_mul, cosh_sq', sinh_arsinh]
  ring

end Real
