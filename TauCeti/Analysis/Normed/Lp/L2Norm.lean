/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\mathcal{l}^2` norm of a real function

For a real function $`f` on a type, {forward_lean}`TauCeti.l2Norm f = √(∑' x, f x ^ 2)` is its
$`\mathcal{l}^2` norm. It is $`0` when $`f` is not square summable, since the {name}`tsum` is then
$`0`. For square-summable functions it is the norm of $`f` as an element of Mathlib's Hilbert space
{lean}`lp (fun _ ↦ ℝ) 2`, which gives the norm properties and the Cauchy–Schwarz inequality for the
pairing $`\sum_x f(x) h(x)`.

## Main definitions

* {forward_lean}`TauCeti.l2Norm f`: the $`\mathcal{l}^2` norm $`\sqrt{\sum_x f(x)^2}` of a real
  function.

## Main results

* {forward}`TauCeti.memℓp_two_iff_summable_sq`: $`f` is in $`\mathcal{l}^2` exactly when its squares
  are summable.
* {forward}`TauCeti.l2Norm_eq_norm_lp`: for square-summable $`f`,
  {forward_lean (ns := TauCeti)}`l2Norm f` is the norm in $`lp_2`.
* {forward}`TauCeti.l2Norm_neg`, {forward}`TauCeti.l2Norm_smul`: $`\|-f\|_2 = \|f\|_2` and
  $`\|c \cdot f\|_2 = |c| \, \|f\|_2`.
* {forward}`TauCeti.l2Norm_eq_zero_iff`, {forward}`TauCeti.l2Norm_pos_iff`: for square-summable
  $`f`, $`\|f\|_2 = 0` exactly when $`f = 0`.
* {forward}`TauCeti.l2Norm_finsupp_pos`: a nonzero finitely supported $`f` has $`0 < \|f\|_2`.
* {forward}`TauCeti.summable_mul_of_summable_sq`: the pairing $`\sum_x f(x) h(x)` of square-summable
  functions is over a summable family.
* {forward}`TauCeti.abs_tsum_mul_le_l2Norm_mul_l2Norm`: the Cauchy–Schwarz inequality
  $`\left|\sum_x f(x) h(x)\right| \le \|f\|_2 \, \|h\|_2`.
* {forward}`TauCeti.l2Norm_add_le`: the triangle inequality $`\|f + h\|_2 \le \|f\|_2 + \|h\|_2`.
* {forward}`TauCeti.abs_le_l2Norm`: each value of a square-summable $`f` is at most $`\|f\|_2` in
  absolute value.
* {forward}`TauCeti.l2Norm_le_l2Norm_of_abs_le`: $`\|f\|_2 \le \|h\|_2` when $`|f| \le |h|`
  pointwise and $`h` is square summable.
* {forward}`TauCeti.l2Norm_pi_single`: $`\|\operatorname{Pi.single}(a, c)\|_2 = |c|`.
-/

public section

noncomputable section

namespace TauCeti

variable {α : Type*}

/-- The $`\mathcal{l}^2` norm {lean}`√(∑' x, f x ^ 2)` of a real function {lean}`f`. It is $`0` if
{lean}`f` is not square summable. -/
def l2Norm (f : α → ℝ) : ℝ := √(∑' x, f x ^ 2)

/-- The defining formula of {name}`l2Norm`. -/
theorem l2Norm_def (f : α → ℝ) : l2Norm f = √(∑' x, f x ^ 2) := (rfl)

/-- The $`\mathcal{l}^2` norm is nonnegative. -/
theorem l2Norm_nonneg (f : α → ℝ) : 0 ≤ l2Norm f := by
  rw [l2Norm_def]
  exact Real.sqrt_nonneg _

/-- The square of the $`\mathcal{l}^2` norm is the sum of the squares (both sides are $`0` when the
squares are not summable). -/
theorem sq_l2Norm (f : α → ℝ) : l2Norm f ^ 2 = ∑' x, f x ^ 2 := by
  rw [l2Norm_def]
  exact Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)

/-- The $`\mathcal{l}^2` norm of the zero function is $`0`. -/
@[simp]
theorem l2Norm_zero : l2Norm (0 : α → ℝ) = 0 := by
  simp [l2Norm_def]

/-- The $`\mathcal{l}^2` norm is invariant under negation. -/
@[simp]
theorem l2Norm_neg (f : α → ℝ) : l2Norm (-f) = l2Norm f := by
  simp [l2Norm_def]

/-- The $`\mathcal{l}^2` norm is absolutely homogeneous: $`\|c \cdot f\|_2 = |c| \, \|f\|_2`. -/
theorem l2Norm_smul (c : ℝ) (f : α → ℝ) : l2Norm (c • f) = |c| * l2Norm f := by
  simp only [l2Norm_def, Pi.smul_apply, smul_eq_mul, mul_pow, tsum_mul_left,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- A real function is in $`\mathcal{l}^2` exactly when its squares are summable. -/
theorem memℓp_two_iff_summable_sq {f : α → ℝ} : Memℓp f 2 ↔ Summable fun x ↦ f x ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp [Real.norm_eq_abs, sq_abs]

/-- For a square-summable real function {lean}`f`, {lean}`l2Norm f` is the norm of {lean}`f` in
$`lp_2`. -/
theorem l2Norm_eq_norm_lp {f : α → ℝ} (hf : Summable fun x ↦ f x ^ 2) :
    l2Norm f = ‖(⟨f, memℓp_two_iff_summable_sq.2 hf⟩ : lp (fun _ : α ↦ ℝ) 2)‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num), l2Norm_def, Real.sqrt_eq_rpow]
  simp [Real.norm_eq_abs, sq_abs]

/-- For square-summable {lean}`f`, $`\|f\|_2 = 0` exactly when $`f = 0`. -/
theorem l2Norm_eq_zero_iff {f : α → ℝ} (hf : Summable fun x ↦ f x ^ 2) :
    l2Norm f = 0 ↔ f = 0 := by
  rw [l2Norm_eq_norm_lp hf, norm_eq_zero, lp.eq_zero_iff_coeFn_eq_zero, lp.coe_mk]

/-- For square-summable {lean}`f`, $`\|f\|_2` is positive exactly when $`f \ne 0`. -/
theorem l2Norm_pos_iff {f : α → ℝ} (hf : Summable fun x ↦ f x ^ 2) :
    0 < l2Norm f ↔ f ≠ 0 := by
  rw [(l2Norm_nonneg f).lt_iff_ne', Ne, l2Norm_eq_zero_iff hf]

/-- A nonzero finitely supported real function has positive $`\mathcal{l}^2` norm. -/
theorem l2Norm_finsupp_pos {f : α →₀ ℝ} (hf : f ≠ 0) : 0 < l2Norm ⇑f :=
  (l2Norm_pos_iff (summable_of_ne_finset_zero (s := f.support) fun _ hx ↦ by
    simp [Finsupp.notMem_support_iff.1 hx])).2
    (FunLike.coe_zero_iff.not.2 hf)

/-- The pointwise product of two square-summable real functions is summable, since
{lean}`∀ x, |f x * h x| ≤ f x ^ 2 + h x ^ 2`. -/
theorem summable_mul_of_summable_sq {f h : α → ℝ} (hf : Summable fun x ↦ f x ^ 2)
    (hh : Summable fun x ↦ h x ^ 2) : Summable fun x ↦ f x * h x :=
  (hf.add hh).of_norm_bounded fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|f x| - |h x|), sq_abs (f x), sq_abs (h x)]

/-- *Cauchy–Schwarz inequality* for the $`\mathcal{l}^2` pairing of square-summable real functions:
$`\left|\sum_x f(x) h(x)\right| \le \|f\|_2 \, \|h\|_2`. -/
theorem abs_tsum_mul_le_l2Norm_mul_l2Norm {f h : α → ℝ} (hf : Summable fun x ↦ f x ^ 2)
    (hh : Summable fun x ↦ h x ^ 2) : |∑' x, f x * h x| ≤ l2Norm f * l2Norm h := by
  rw [l2Norm_eq_norm_lp hf, l2Norm_eq_norm_lp hh]
  refine le_of_eq_of_le ?_ (abs_real_inner_le_norm _ _)
  rw [lp.inner_eq_tsum]
  simp [mul_comm]

/-- The *triangle inequality* for the $`\mathcal{l}^2` norm of square-summable real functions. -/
theorem l2Norm_add_le {f h : α → ℝ} (hf : Summable fun x ↦ f x ^ 2)
    (hh : Summable fun x ↦ h x ^ 2) : l2Norm (f + h) ≤ l2Norm f + l2Norm h := by
  have hfh := (memℓp_two_iff_summable_sq.2 hf).add (memℓp_two_iff_summable_sq.2 hh)
  rw [l2Norm_eq_norm_lp hf, l2Norm_eq_norm_lp hh,
    l2Norm_eq_norm_lp (memℓp_two_iff_summable_sq.1 hfh)]
  refine le_of_eq_of_le ?_ (norm_add_le _ _)
  apply congrArg norm
  rw [lp.ext_iff, FunLike.coe_add, lp.coe_mk, lp.coe_mk, lp.coe_mk]

/-- Each value of a square-summable real function is bounded by its $`\mathcal{l}^2` norm:
$`|f(x)| \le \|f\|_2`. -/
theorem abs_le_l2Norm {f : α → ℝ} (hf : Summable fun x ↦ f x ^ 2) (x : α) : |f x| ≤ l2Norm f := by
  rw [l2Norm_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (hf.le_tsum x fun _ _ ↦ sq_nonneg _)

/-- The $`\mathcal{l}^2` norm is monotone in the absolute values: if $`|f x| \le |h x|` for every
$`x` and {lean}`h` is square summable, then $`\|f\|_2 \le \|h\|_2`. -/
theorem l2Norm_le_l2Norm_of_abs_le {f h : α → ℝ} (hh : Summable fun x ↦ h x ^ 2)
    (hfh : ∀ x, |f x| ≤ |h x|) : l2Norm f ≤ l2Norm h := by
  have hle (x : α) : f x ^ 2 ≤ h x ^ 2 := sq_le_sq.2 (hfh x)
  rw [l2Norm_def, l2Norm_def]
  exact Real.sqrt_le_sqrt ((hh.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle).tsum_le_tsum hle hh)

/-- The $`\mathcal{l}^2` norm of {lean}`(Pi.single a c : α → ℝ)`, the function with value {lean}`c`
at {lean}`a` and $`0` elsewhere, is $`|c|`. -/
@[simp]
theorem l2Norm_pi_single [DecidableEq α] (a : α) (c : ℝ) : l2Norm (Pi.single a c) = |c| := by
  have hsq : (fun x ↦ (Pi.single a c : α → ℝ) x ^ 2) = Pi.single a (c ^ 2) := by
    funext x
    by_cases hx : x = a <;> simp [hx]
  rw [l2Norm_def, hsq, tsum_pi_single, Real.sqrt_sq_eq_abs]

end TauCeti
