/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Normed.Algebra.Reusken
import scripts.DocRoles

set_option doc.verso true

/-!
# Reusken's smoothing bound for matrix iterations

For an invertible matrix $`W` and a matrix $`A`, the damped iteration
$`x \mapsto x - W^{-1} (A x - b)` has iteration matrix $`I - W^{-1} A`. In the spectral norm, if
$`\|I - 2 W^{-1} A\| \le 1` and $`\|W\| \le C \|A\|`, then
$`\|A (I - W^{-1} A)^{\nu}\| \le C \sqrt{2 / (\pi \nu)} \|A\|` for $`\nu \ge 1`
({forward}`TauCeti.norm_mul_smoother_pow_le_reusken`). This is the smoothing property, with
smoothing function $`\nu \mapsto C \sqrt{2 / (\pi \nu)}`, of smoothers that need not be symmetric,
such as damped Jacobi or Gauss–Seidel iterations.

The bound follows from Reusken's lemma
{name}`TauCeti.norm_mul_one_sub_pow_le_of_norm_one_sub_two_mul_le` applied to $`X = W^{-1} A`, since
$`A (I - W^{-1} A)^{\nu} = W (X (I - X)^{\nu})`.

## References

* W. Hackbusch, _Iterative Solution of Large Sparse Systems of Equations_, 2nd ed., Springer,
  2016, Theorem 11.30, stated there for any operator norm.
* A. Reusken, _A new lemma in multigrid convergence theory_, Report RANA 91-07, Eindhoven
  University of Technology, 1991.
-/

public section

open Real
open scoped Matrix.Norms.L2Operator

namespace TauCeti

variable {m 𝕜 : Type*} [Fintype m] [DecidableEq m] [RCLike 𝕜]

/-- *Reusken's smoothing bound* in the spectral norm: if {lean}`W` is invertible,
$`\|I - 2 W^{-1} A\| \le 1` and $`\|W\| \le C \|A\|`, then
$`\|A (I - W^{-1} A)^{\nu}\| \le C \sqrt{2 / (\pi \nu)} \|A\|` for every $`\nu \ge 1`. -/
theorem norm_mul_smoother_pow_le_reusken {A W : Matrix m m 𝕜} {C : ℝ} (hW : IsUnit W)
    (h1 : ‖1 - (2 : 𝕜) • (W⁻¹ * A)‖ ≤ 1) (h2 : ‖W‖ ≤ C * ‖A‖) {ν : ℕ} (hν : 1 ≤ ν) :
    ‖A * (1 - W⁻¹ * A) ^ ν‖ ≤ C * √(2 / (π * ν)) * ‖A‖ := by
  cases isEmpty_or_nonempty m
  · simp [Subsingleton.elim A 0]
  -- The spectral norm makes `Matrix m m 𝕜` a normed `𝕜`-algebra; Reusken's lemma is stated for
  -- normed real algebras, so we restrict scalars from `𝕜` to `ℝ` for this proof only.
  let : NormedAlgebra ℝ (Matrix m m 𝕜) := NormedAlgebra.restrictScalars ℝ 𝕜 _
  have hX : ‖1 - 2 * (W⁻¹ * A)‖ ≤ 1 := by rwa [two_mul, ← two_smul 𝕜]
  have hA : A * (1 - W⁻¹ * A) ^ ν = W * (W⁻¹ * A * (1 - W⁻¹ * A) ^ ν) := by
    rw [← mul_assoc, ← mul_assoc, Matrix.mul_nonsing_inv _ ((W.isUnit_iff_isUnit_det).1 hW),
      one_mul]
  calc ‖A * (1 - W⁻¹ * A) ^ ν‖ ≤ ‖W‖ * ‖W⁻¹ * A * (1 - W⁻¹ * A) ^ ν‖ := hA ▸ norm_mul_le _ _
    _ ≤ C * ‖A‖ * √(2 / (π * ν)) :=
      mul_le_mul h2 (norm_mul_one_sub_pow_le_of_norm_one_sub_two_mul_le hX (by omega))
        (norm_nonneg _) ((norm_nonneg W).trans h2)
    _ = C * √(2 / (π * ν)) * ‖A‖ := mul_right_comm _ _ _

end TauCeti
