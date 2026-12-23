/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The defect form of a bounded operator

For a bounded operator $`X`, a continuous $`\Bbbk`-linear map from $`F` to $`E`, between seminormed
inner product spaces and a real $`c` with $`\|X\| \le c`, the real form
$`(v, w) \mapsto c^2 \operatorname{re}\langle v, w\rangle - \operatorname{re}\langle X(v), X(w)\rangle`
is positive semidefinite, since its diagonal value $`c^2 \|v\|^2 - \|X(v)\|^2` is nonnegative by the
definition of the operator norm. It therefore satisfies the Cauchy–Schwarz inequality. For
$`c = \|X\|`, if a unit vector $`v` nearly attains the norm of $`X`, this makes
$`\operatorname{re}\langle X(w), X(v)\rangle` close to
$`\|X\|^2 \operatorname{re}\langle w, v\rangle`, with an error of at most
$`\|X\| \|w\| \sqrt{\|X\|^2 - \|X(v)\|^2}`.

## Main statements

* {forward}`ContinuousLinearMap.sq_mul_re_inner_sub_re_inner_sq_le_of_opNorm_le`: the Cauchy–Schwarz
  inequality for the defect form of an operator.
-/

public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] [SeminormedAddCommGroup F]
  [InnerProductSpace 𝕜 F]

/-- *Cauchy–Schwarz for the defect form of an operator.* For {lean}`X : F →L[𝕜] E` and a real
{lean}`c` with $`\|X\| \le c`, the real form
$`(v, w) \mapsto c^2 \operatorname{re}\langle v, w\rangle - \operatorname{re}\langle X(v), X(w)\rangle`
is positive semidefinite, so it satisfies the Cauchy–Schwarz inequality. In particular, for
$`c = \|X\|` and a unit vector {lean}`v`, $`\operatorname{re}\langle X(w), X(v)\rangle` differs from
$`\|X\|^2 \operatorname{re}\langle w, v\rangle` by at most
$`\|X\| \|w\| \sqrt{\|X\|^2 - \|X(v)\|^2}`. -/
theorem sq_mul_re_inner_sub_re_inner_sq_le_of_opNorm_le (X : F →L[𝕜] E) {c : ℝ} (hc : ‖X‖ ≤ c)
    (v w : F) :
    (c ^ 2 * RCLike.re ⟪v, w⟫_𝕜 - RCLike.re ⟪X v, X w⟫_𝕜) ^ 2 ≤
      (c ^ 2 * ‖v‖ ^ 2 - ‖X v‖ ^ 2) * (c ^ 2 * ‖w‖ ^ 2 - ‖X w‖ ^ 2) := by
  -- The defect form is nonnegative on `v + t w`, a quadratic in `t : ℝ`.
  have h (t : ℝ) : 0 ≤ (c ^ 2 * ‖w‖ ^ 2 - ‖X w‖ ^ 2) * (t * t) +
      2 * (c ^ 2 * RCLike.re ⟪v, w⟫_𝕜 - RCLike.re ⟪X v, X w⟫_𝕜) * t +
      (c ^ 2 * ‖v‖ ^ 2 - ‖X v‖ ^ 2) := by
    have h₁ : ‖X (v + (t : 𝕜) • w)‖ ^ 2 ≤ (c * ‖v + (t : 𝕜) • w‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (X.le_of_opNorm_le hc _) 2
    simp only [map_add, map_smul, mul_pow, norm_add_sq (𝕜 := 𝕜), inner_smul_real_right, norm_smul,
      RCLike.norm_ofReal, sq_abs, RCLike.smul_re] at h₁
    nlinarith
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith

end ContinuousLinearMap
