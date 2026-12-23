/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Matrix.Schatten
import TauCeti.Analysis.Matrix.Trace.Convex
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import TauCeti.Analysis.Matrix.Trace.Superadditive
import scripts.DocRoles

set_option doc.verso true

/-!
# Clarkson's inequalities for the Schatten classes of matrices

For $`x, y` in {forward_lean (ns := TauCeti)}`CStarMatrix n n ℂ` and the Schatten $`p`-gauge
$`\|x\|_p = \operatorname{tr}(|x|^p)^{1/p}` ({name}`TauCeti.matrixLpGauge`, with the unnormalized
trace), Clarkson's inequalities compare $`\|x + y\|_p^p + \|x - y\|_p^p` with
$`\|x\|_p^p + \|y\|_p^p`:

* for $`2 \le p`,
  $`2(\|x\|_p^p + \|y\|_p^p) \le \|x + y\|_p^p + \|x - y\|_p^p \le 2^{p - 1}(\|x\|_p^p + \|y\|_p^p)`;
* for $`p \le 2`,
  $`2^{p - 1}(\|x\|_p^p + \|y\|_p^p) \le \|x + y\|_p^p + \|x - y\|_p^p \le 2(\|x\|_p^p + \|y\|_p^p)`.

At $`p = 2` all four are the parallelogram identity. Each constant is attained: $`2^{p - 1}` at
$`y = x`, and $`2` at orthogonal rank-one projections such as $`x = e_{11}`, $`y = e_{22}`. The
upper bound for $`2 \le p` is the one from which uniform convexity of the Schatten classes for
$`2 \le p` is derived. The bounds for $`p \le 2` hold for every $`0 < p`, where $`\|\cdot\|_p` is
only a quasi-norm, and at $`p = 0` through the convention $`\operatorname{matrixLpGauge}(0, x) = 1`.

## Proof

The upper bound for $`2 \le p` and the lower bound for $`p \le 2` are proved through the trace form
$`\|x\|_p^p = \operatorname{Re} \operatorname{tr}((x^\star x)^{p/2})` of the gauge
({name}`TauCeti.matrixLpGauge_rpow_eq_re_trace_cfc`). Write $`r = p / 2`. The parallelogram identity
$`(x + y)^\star(x + y) + (x - y)^\star(x - y) = 2(x^\star x + y^\star y)` writes the sum of the two
positive matrices on the left as the midpoint of $`(2x)^\star(2x)` and $`(2y)^\star(2y)`. McCarthy's
inequality compares the sum of $`\operatorname{Re} tr a^r` over the two positive matrices with
$`\operatorname{Re} \operatorname{tr}` of the $`r`-th power of their sum (superadditivity for
$`1 \le r`, {name}`Matrix.PosSemidef.re_trace_cfc_add_re_trace_cfc_le_re_trace_cfc_add`;
subadditivity for $`r \le 1`), and convexity (resp. concavity) of the trace function
$`a \mapsto \operatorname{Re} tr a^r` ({name}`Matrix.IsHermitian.re_trace_cfc_smul_add_smul_le`)
compares the midpoint with the average of $`\|2x\|_p^p = 2^p \|x\|_p^p` and $`\|2y\|_p^p`. The two
remaining bounds follow by substituting $`x + y` and $`x - y` for $`x` and $`y`.

## Main statements

* {forward}`TauCeti.matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow_le_two_rpow_mul` and
  {forward}`TauCeti.two_mul_le_matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow`: Clarkson's
  inequalities for $`2 \le p`.
* {forward}`TauCeti.two_rpow_mul_le_matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow` and
  {forward}`TauCeti.matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow_le_two_mul`: Clarkson's
  inequalities for $`p \le 2`.

## References

* J. A. Clarkson, _Uniformly convex spaces_, Trans. Amer. Math. Soc. *40* (1936), 396–414.
* C. A. McCarthy, _cₚ_, Israel J. Math. *5* (1967), 249–271 (Clarkson's inequalities for the
  Schatten classes, and the trace-power inequalities used here).
-/

public section

noncomputable section

open scoped NNReal ComplexOrder MatrixOrder

namespace TauCeti

variable {n : Type*} [Fintype n]

/-! ### Auxiliary identities -/

/-- The parallelogram identity for $`x^\star x`, read as ordinary matrices: the sum of
$`(x + y)^\star(x + y)` and $`(x - y)^\star(x - y)` is the midpoint of $`(x + x)^\star(x + x)` and
$`(y + y)^\star(y + y)`. -/
private theorem ofMatrix_symm_parallelogram (x y : CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm (star (x + y) * (x + y)) +
        CStarMatrix.ofMatrix.symm (star (x - y) * (x - y)) =
      (1 / 2 : ℝ) • CStarMatrix.ofMatrix.symm (star (x + x) * (x + x)) +
        (1 / 2 : ℝ) • CStarMatrix.ofMatrix.symm (star (y + y) * (y + y)) := by
  rw [← CStarMatrix.ofMatrix_symm_add, ← CStarMatrix.ofMatrix_symm_smul,
    ← CStarMatrix.ofMatrix_symm_smul, ← CStarMatrix.ofMatrix_symm_add]
  congr 1
  simp only [star_add, star_sub, add_mul, mul_add, sub_mul, mul_sub]
  module

/-- Doubling multiplies $`\|x\|_p^p` by $`2^p`. -/
private theorem matrixLpGauge_add_self_rpow {p : ℝ≥0} (hp : 0 < p) (x : CStarMatrix n n ℂ) :
    matrixLpGauge p (x + x) ^ (p : ℝ) = 2 ^ (p : ℝ) * matrixLpGauge p x ^ (p : ℝ) := by
  rw [← two_smul ℂ x, matrixLpGauge_smul hp, Complex.norm_ofNat,
    Real.mul_rpow zero_le_two (matrixLpGauge_nonneg p x)]

/-- Substituting $`x + y` and $`x - y` for {lean}`x` and {lean}`y` turns
$`\|x + y\|_p^p + \|x - y\|_p^p` into $`2^{p - 1}(2(\|x\|_p^p + \|y\|_p^p))`, which exchanges the
constants $`2` and $`2^{p - 1}` in Clarkson's inequalities. -/
private theorem matrixLpGauge_add_add_sub_rpow_add_matrixLpGauge_add_sub_sub_rpow {p : ℝ≥0}
    (hp : 0 < p) (x y : CStarMatrix n n ℂ) :
    matrixLpGauge p (x + y + (x - y)) ^ (p : ℝ) + matrixLpGauge p (x + y - (x - y)) ^ (p : ℝ) =
      2 ^ ((p : ℝ) - 1) * (2 * (matrixLpGauge p x ^ (p : ℝ) + matrixLpGauge p y ^ (p : ℝ))) := by
  rw [show x + y + (x - y) = x + x by abel, show x + y - (x - y) = y + y by abel,
    matrixLpGauge_add_self_rpow hp, matrixLpGauge_add_self_rpow hp,
    Real.rpow_sub_one two_ne_zero]
  ring

/-- $`x^\star x`, read as an ordinary matrix, is positive semidefinite. -/
private theorem posSemidef_ofMatrix_symm_star_mul_self (z : CStarMatrix n n ℂ) :
    (CStarMatrix.ofMatrix.symm (star z * z)).PosSemidef :=
  CStarMatrix.nonneg_iff_posSemidef.mp (star_mul_self_nonneg z)

/-- The spectrum of $`x^\star x`, read as an ordinary matrix, is nonnegative. -/
private theorem spectrum_ofMatrix_symm_star_mul_self_subset_Ici [DecidableEq n]
    (z : CStarMatrix n n ℂ) :
    spectrum ℝ (CStarMatrix.ofMatrix.symm (star z * z)) ⊆ Set.Ici 0 :=
  fun _ ht ↦ spectrum_nonneg_of_nonneg (posSemidef_ofMatrix_symm_star_mul_self z).nonneg ht

/-- The common core of Clarkson's inequalities for $`2 \le p`: McCarthy's superadditivity and the
convexity of $`a \mapsto \operatorname{Re} tr a^r` for $`r = p / 2 \ge 1`. -/
private theorem matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow_le {p : ℝ≥0} (hp : 2 ≤ p)
    (x y : CStarMatrix n n ℂ) :
    matrixLpGauge p (x + y) ^ (p : ℝ) + matrixLpGauge p (x - y) ^ (p : ℝ) ≤
      (matrixLpGauge p (x + x) ^ (p : ℝ) + matrixLpGauge p (y + y) ^ (p : ℝ)) / 2 := by
  classical
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have hr : 1 ≤ (p : ℝ) / 2 := by
    rw [le_div_iff₀ zero_lt_two, one_mul]
    exact_mod_cast hp
  have hφ := convexOn_rpow hr
  have hP := posSemidef_ofMatrix_symm_star_mul_self (n := n)
  have hS := spectrum_ofMatrix_symm_star_mul_self_subset_Ici (n := n)
  have hM := (hP (x + y)).re_trace_cfc_add_re_trace_cfc_le_re_trace_cfc_add (hP (x - y)) hφ
    (Real.zero_rpow (by positivity)).le
  have hJ := (hP (x + x)).isHermitian.re_trace_cfc_smul_add_smul_le (hP (y + y)).isHermitian hφ
    (hS _) (hS _)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [ofMatrix_symm_parallelogram] at hM
  simp only [RCLike.re_to_complex] at hM hJ
  simp only [matrixLpGauge_rpow_eq_re_trace_cfc hp0]
  linarith

/-- The common core of Clarkson's inequalities for $`p \le 2`: McCarthy's subadditivity and the
concavity of $`a \mapsto \operatorname{Re} tr a^r` for $`r = p / 2 \le 1`. -/
private theorem le_matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow {p : ℝ≥0} (hp0 : 0 < p)
    (hp : p ≤ 2) (x y : CStarMatrix n n ℂ) :
    (matrixLpGauge p (x + x) ^ (p : ℝ) + matrixLpGauge p (y + y) ^ (p : ℝ)) / 2 ≤
      matrixLpGauge p (x + y) ^ (p : ℝ) + matrixLpGauge p (x - y) ^ (p : ℝ) := by
  classical
  have hr0 : 0 < (p : ℝ) / 2 := by positivity
  have hr : (p : ℝ) / 2 ≤ 1 := by
    rw [div_le_iff₀ zero_lt_two, one_mul]
    exact_mod_cast hp
  have hφ := Real.concaveOn_rpow hr0.le hr
  have hP := posSemidef_ofMatrix_symm_star_mul_self (n := n)
  have hS := spectrum_ofMatrix_symm_star_mul_self_subset_Ici (n := n)
  have hM := (hP (x + y)).re_trace_cfc_add_le_re_trace_cfc_add_re_trace_cfc (hP (x - y)) hφ
    (Real.zero_rpow hr0.ne').ge
  have hJ := (hP (x + x)).isHermitian.le_re_trace_cfc_smul_add_smul (hP (y + y)).isHermitian hφ
    (hS _) (hS _)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [ofMatrix_symm_parallelogram] at hM
  simp only [RCLike.re_to_complex] at hM hJ
  simp only [matrixLpGauge_rpow_eq_re_trace_cfc hp0]
  linarith

/-! ### Clarkson's inequalities -/

/-- *Clarkson's inequality* for the Schatten classes, $`2 \le p`:
$`\|x + y\|_p^p + \|x - y\|_p^p \le 2^{p - 1}(\|x\|_p^p + \|y\|_p^p)`. -/
theorem matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow_le_two_rpow_mul {p : ℝ≥0} (hp : 2 ≤ p)
    (x y : CStarMatrix n n ℂ) :
    matrixLpGauge p (x + y) ^ (p : ℝ) + matrixLpGauge p (x - y) ^ (p : ℝ) ≤
      2 ^ ((p : ℝ) - 1) * (matrixLpGauge p x ^ (p : ℝ) + matrixLpGauge p y ^ (p : ℝ)) := by
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  refine (matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow_le hp x y).trans_eq ?_
  rw [matrixLpGauge_add_self_rpow hp0, matrixLpGauge_add_self_rpow hp0,
    Real.rpow_sub_one two_ne_zero]
  ring

/-- *Clarkson's inequality* for the Schatten classes, $`2 \le p`, lower bound:
$`2(\|x\|_p^p + \|y\|_p^p) \le \|x + y\|_p^p + \|x - y\|_p^p`. -/
theorem two_mul_le_matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow {p : ℝ≥0} (hp : 2 ≤ p)
    (x y : CStarMatrix n n ℂ) :
    2 * (matrixLpGauge p x ^ (p : ℝ) + matrixLpGauge p y ^ (p : ℝ)) ≤
      matrixLpGauge p (x + y) ^ (p : ℝ) + matrixLpGauge p (x - y) ^ (p : ℝ) := by
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  -- Apply the upper bound to `x + y` and `x - y`, whose sum and difference are `x + x`, `y + y`.
  have h := matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow_le_two_rpow_mul hp (x + y) (x - y)
  rw [matrixLpGauge_add_add_sub_rpow_add_matrixLpGauge_add_sub_sub_rpow hp0] at h
  exact le_of_mul_le_mul_left h (by positivity)

/-- *Clarkson's inequality* for the Schatten classes, $`p \le 2`:
$`2^{p - 1}(\|x\|_p^p + \|y\|_p^p) \le \|x + y\|_p^p + \|x - y\|_p^p`. For $`p < 1` the gauge
$`\|\cdot\|_p` is only a quasi-norm; at $`p = 0` the inequality reads $`1 \le 2` through the
convention {lean}`matrixLpGauge 0 x = 1`. -/
theorem two_rpow_mul_le_matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow {p : ℝ≥0} (hp : p ≤ 2)
    (x y : CStarMatrix n n ℂ) :
    2 ^ ((p : ℝ) - 1) * (matrixLpGauge p x ^ (p : ℝ) + matrixLpGauge p y ^ (p : ℝ)) ≤
      matrixLpGauge p (x + y) ^ (p : ℝ) + matrixLpGauge p (x - y) ^ (p : ℝ) := by
  rcases eq_zero_or_pos p with rfl | hp0
  · norm_num
  refine le_of_eq_of_le ?_ (le_matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow hp0 hp x y)
  rw [matrixLpGauge_add_self_rpow hp0, matrixLpGauge_add_self_rpow hp0,
    Real.rpow_sub_one two_ne_zero]
  ring

/-- *Clarkson's inequality* for the Schatten classes, $`p \le 2`, upper bound:
$`\|x + y\|_p^p + \|x - y\|_p^p \le 2(\|x\|_p^p + \|y\|_p^p)`. At $`p = 0` it reads $`2 \le 4`
through the convention {lean}`matrixLpGauge 0 x = 1`. -/
theorem matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow_le_two_mul {p : ℝ≥0} (hp : p ≤ 2)
    (x y : CStarMatrix n n ℂ) :
    matrixLpGauge p (x + y) ^ (p : ℝ) + matrixLpGauge p (x - y) ^ (p : ℝ) ≤
      2 * (matrixLpGauge p x ^ (p : ℝ) + matrixLpGauge p y ^ (p : ℝ)) := by
  rcases eq_zero_or_pos p with rfl | hp0
  · norm_num
  -- Apply the lower bound to `x + y` and `x - y`, whose sum and difference are `x + x`, `y + y`.
  have h := two_rpow_mul_le_matrixLpGauge_add_rpow_add_matrixLpGauge_sub_rpow hp (x + y) (x - y)
  rw [matrixLpGauge_add_add_sub_rpow_add_matrixLpGauge_add_sub_sub_rpow hp0] at h
  exact le_of_mul_le_mul_left h (by positivity)

end TauCeti
