/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# Norms of real numbers

{forward}`Real.enorm_sq_eq_ofReal_sq` converts a squared extended norm into the nonnegative real
square embedded in $`\mathbb{R}\ge0\infty`, for use in lower-integral energy identities, and
{forward}`Real.coe_nnNorm_sq` and {forward}`Real.nnNorm_sq` write a squared nonnegative norm as the
square, in $`\mathbb{R}` and in $`\mathbb{R}\ge0`. {forward}`Real.eNorm_ofNat` evaluates the
extended norm of a numeral, as a simp lemma. {forward}`Filter.Eventually.norm_inv_le_inv` bounds the
reciprocal of a real function that is eventually bounded below by a positive constant.
-/

public section

open scoped ENNReal NNReal

namespace Real

/-- The extended norm of a numeral $`n \ge 2` in $`\mathbb{R}` is that numeral in
$`\mathbb{R}\ge0\infty`. -/
@[simp 1100] theorem eNorm_ofNat (n : ℕ) [n.AtLeastTwo] : ‖(ofNat(n) : ℝ)‖ₑ = ofNat(n) :=
  eNorm_natCast n

/-- The squared extended norm of a real number is its square embedded in $`\mathbb{R}\ge0\infty`. -/
theorem enorm_sq_eq_ofReal_sq (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]

/-- The squared nonnegative norm of a real number, cast to $`\mathbb{R}`, is its square. -/
theorem coe_nnNorm_sq (x : ℝ) : ((‖x‖₊ ^ 2 : ℝ≥0) : ℝ) = x ^ 2 := by
  simp

/-- The squared nonnegative norm of a real number is its square, as an element of $`\mathbb{R}\ge0`.
This is the form in which
{name (scope := "Mathlib.Probability.Moments.SubGaussian")}`ProbabilityTheory.HasSubgaussianMGF.const_mul`
scales a variance proxy. -/
theorem nnNorm_sq (x : ℝ) : ‖x‖₊ ^ 2 = ⟨x ^ 2, sq_nonneg x⟩ :=
  NNReal.eq (coe_nnNorm_sq x)

end Real

namespace Filter.Eventually

/-- If $`\lambda \le a` eventually along a filter, with $`\lambda > 0`, then
$`\|a^{-1}\| \le \lambda^{-1}` eventually. -/
theorem norm_inv_le_inv {α : Type*} {l : Filter α} {a : α → ℝ} {lam : ℝ}
    (ha : ∀ᶠ t in l, lam ≤ a t) (hlam : 0 < lam) : ∀ᶠ t in l, ‖(a t)⁻¹‖ ≤ lam⁻¹ :=
  ha.mono fun t ht => by
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos (hlam.trans_le ht)]
    exact inv_anti₀ hlam ht

end Filter.Eventually
