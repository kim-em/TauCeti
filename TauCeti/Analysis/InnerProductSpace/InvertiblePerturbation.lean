/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
import scripts.DocRoles

set_option doc.verso true

/-!
# Perturbations of scalar multiples of unitaries

An operator $`T` between Hilbert spaces with $`T^\dagger T = T T^\dagger = c` for a real scalar
$`c > 0` is $`\sqrt{c}` times a unitary: it multiplies norms by $`\sqrt{c}` and is onto. Every
operator within $`\sqrt{c}` of $`T` in operator norm is therefore invertible, by the perturbation
criterion {name}`ContinuousLinearMap.isInvertible_of_mul_norm_sub_lt`.

## Main statements

* {forward}`ContinuousLinearMap.isInvertible_of_norm_sub_lt_sqrt`: if
  $`T^\dagger T = T T^\dagger = c` for a real scalar $`c`, every operator within $`\sqrt{c}` of $`T`
  is invertible.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- *Operators close to a scalar multiple of a unitary are invertible.* If
$`T^\dagger T = T T^\dagger = c` for a real scalar {lean}`c`, then every operator within $`\sqrt{c}`
of {lean}`T` in operator norm is invertible. The hypothesis $`\|S - T\| < \sqrt{c}` forces $`c > 0`,
so {lean}`T` multiplies norms by $`\sqrt{c}` and is onto. -/
theorem isInvertible_of_norm_sub_lt_sqrt {T S : E →L[𝕜] F} {c : ℝ}
    (hT : T.adjoint ∘L T = (c : 𝕜) • 1) (hT' : T ∘L T.adjoint = (c : 𝕜) • 1)
    (hS : ‖S - T‖ < √c) : S.IsInvertible := by
  have hρ : 0 < √c := (norm_nonneg _).trans_lt hS
  have hc : 0 < c := Real.sqrt_pos.1 hρ
  refine isInvertible_of_mul_norm_sub_lt (L := T) (C := (√c)⁻¹) (fun y ↦ ?_) (fun x ↦ ?_) ?_
  · -- `T` is onto, since `T T†` is the nonzero scalar `c`.
    refine ⟨T.adjoint ((c : 𝕜)⁻¹ • y), ?_⟩
    rw [← comp_apply, hT']
    simp [smul_smul, RCLike.ofReal_ne_zero.2 hc.ne']
  · -- `T` multiplies norms by `√c`.
    have h := norm_apply_sq_of_adjoint_comp_eq_smul hT x
    rw [← Real.sq_sqrt hc.le, ← mul_pow] at h
    rw [(pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h,
      inv_mul_cancel_left₀ hρ.ne']
  · rwa [inv_mul_lt_iff₀ hρ, mul_one]

end ContinuousLinearMap
