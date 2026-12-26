/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.Norm.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The real field norm of an {name}`RCLike` field

For $`z` in an {name}`RCLike` field $`\mathbb{k}`, the field norm $`N_{\mathbb{k}/\mathbb{R}}(z)`
({name}`Algebra.norm`) has absolute value
$`\|z\|^{\operatorname{finrank}_{\mathbb{R}}(\mathbb{k})}`. This is the {name}`RCLike` counterpart
of Mathlib's
{name (scope := "Mathlib.RingTheory.Complex")}`Algebra.norm_complex_apply`.

Its purpose is to move determinant estimates between $`\mathbb{k}` and $`\mathbb{R}`. By
{name (scope := "Mathlib.RingTheory.Norm.Transitivity")}`LinearMap.det_restrictScalars`, the real
determinant of a $`\mathbb{k}`-linear map, viewed as an $`\mathbb{R}`-linear map, is the field norm
of its $`\mathbb{k}`-determinant. This identity turns that field norm into a power of the scalar
norm, so real determinant bounds (for instance in terms of operator norms) give the corresponding
bounds over any {name}`RCLike` field.

## Main results

* {forward}`TauCeti.RCLike.abs_algebraNorm_eq_norm_pow`:
  $`|N_{\mathbb{k}/\mathbb{R}}(z)| = \|z\|^{\operatorname{finrank}_{\mathbb{R}}(\mathbb{k})}`.
-/

public section

open Module

namespace TauCeti

/-- The real field norm of {lean}`z` in an {name}`RCLike` field {lean}`𝕜` has absolute value
{lean}`‖z‖ ^ finrank ℝ 𝕜`. -/
theorem RCLike.abs_algebraNorm_eq_norm_pow {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    |Algebra.norm ℝ z| = ‖z‖ ^ finrank ℝ 𝕜 := by
  -- Conjugation is an `ℝ`-algebra automorphism, so `N z ^ 2 = N (z * conj z)`, which is the
  -- norm of the real number `‖z‖ ^ 2`.
  have h : Algebra.norm ℝ z ^ 2 = (‖z‖ ^ finrank ℝ 𝕜) ^ 2 := by
    calc Algebra.norm ℝ z ^ 2
        = Algebra.norm ℝ z * Algebra.norm ℝ (RCLike.conjAe z) := by
          rw [Algebra.norm_eq_of_algEquiv, sq]
      _ = Algebra.norm ℝ (algebraMap ℝ 𝕜 (‖z‖ ^ 2)) := by
          rw [← map_mul, RCLike.conjAe_coe, RCLike.mul_conj, RCLike.algebraMap_eq_ofReal,
            RCLike.ofReal_pow]
      _ = (‖z‖ ^ finrank ℝ 𝕜) ^ 2 := by
          rw [Algebra.norm_algebraMap, ← pow_mul, ← pow_mul, mul_comm]
  rw [← sq_abs] at h
  exact (pow_left_inj₀ (abs_nonneg _) (by positivity) two_ne_zero).1 h

end TauCeti
