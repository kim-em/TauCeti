/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
import TauCeti.Analysis.Normed.Operator.RingOpNorm
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Functionals on sup-normed coordinate spaces

The dual norm of the sup norm on a finite coordinate space $`\iota \to \mathbb{k}` is the
$`\mathcal{l}^1` norm: a continuous linear functional $`f` has operator norm
$`\sum_i \|f(e_i)\|`, the $`\mathcal{l}^1` norm of its values on the standard basis vectors
$`e_i` ({name}`Pi.single` $`i` $`1`). The upper bound is {name}`LinearMap.norm_pi_apply_le_sum`;
the lower bound evaluates $`f` at a vector of sup norm at most $`1` whose coordinates rotate each
value $`f(e_i)` to its norm.
This is the finite-dimensional case of the duality between $`\mathcal{l}^{\infty}` and
$`\mathcal{l}^1`, and computes, for instance, the dual norm of a row of a matrix acting on
sup-normed vectors.

## Main results

* {forward}`StrongDual.norm_eq_sum_norm_apply_single`: on the sup-normed space
  $`\iota \to \mathbb{k}`, the operator norm of a functional is the $`\mathcal{l}^1` norm of its
  values on the standard basis vectors.
-/

public section

open RCLike

namespace StrongDual

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- On the coordinate space $`\iota \to \mathbb{k}` with its sup norm, the operator norm of a
functional is the $`\mathcal{l}^1` norm of its values on the standard basis vectors. -/
theorem norm_eq_sum_norm_apply_single (f : StrongDual 𝕜 (ι → 𝕜)) :
    ‖f‖ = ∑ i, ‖f (Pi.single i 1)‖ := by
  refine le_antisymm (f.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (f : (ι → 𝕜) →ₗ[𝕜] 𝕜).norm_pi_apply_le_sum) ?_
  -- Rotate each coordinate so that `f` takes the value `∑ i, ‖f (Pi.single i 1)‖` on a vector of
  -- sup norm at most `1`.
  choose a ha hfa using fun i ↦ exists_norm_eq_mul_self (f (Pi.single i 1))
  have hval : f a = ((∑ i, ‖f (Pi.single i 1)‖ : ℝ) : 𝕜) := by
    rw [f.apply_eq_sum_smul_single, ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (smul_eq_mul _ _).trans (hfa i).symm
  have hle : ‖a‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ (ha i).le
  calc ∑ i, ‖f (Pi.single i 1)‖ = ‖f a‖ := by
        rw [hval, norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    _ ≤ ‖f‖ := f.unit_le_opNorm a hle

end StrongDual
