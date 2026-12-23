/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import scripts.DocRoles

set_option doc.verso true

/-!
# The sign of the determinant of a family of endomorphisms vanishing to first order

If a family $`A(t)` of continuous endomorphisms of a finite-dimensional real normed space $`V`
vanishes at $`t_0` and has there a derivative $`B` with $`\det B \ne 0`, then
$`A(t) = (t - t_0) (B + o(1))`, so for $`t \ne t_0` near $`t_0` the determinant of $`A(t)` has the
sign of $`(t - t_0)^{\dim V} \cdot \det B`
({forward}`TauCeti.eventually_sign_det_eq_of_hasDerivAt`). In particular $`A(t)` is invertible for
$`t \ne t_0` near $`t_0`, and $`\det A(t)` changes sign at $`t_0` exactly when $`\dim V` is odd.
This is the finite-dimensional model of a regular crossing of a path of Fredholm operators
({module -checked}`TauCeti.Analysis.Fredholm.DeterminantLine.Crossing`).

## Main results

* {forward}`TauCeti.eventually_sign_det_eq_of_hasDerivAt`: the sign of $`\det A(t)` near a
  first-order zero.
-/

public section

open Filter Module Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- *The determinant of a family of endomorphisms vanishing to first order.* If a family $`A(t)` of
continuous endomorphisms of a real normed space {lean}`V` vanishes at {lean}`t₀` and has there a
derivative {lean}`B` with $`\det B \ne 0`, then for $`t \ne t_0` near {lean}`t₀` the determinant of
$`A(t)` has the sign of $`(t - t_0)^{\dim V} \cdot \det B`. (In infinite dimensions
{name}`LinearMap.det` is $`1` and {name}`finrank` is $`0`, so the statement has content only for
finite-dimensional {lean}`V`.) -/
theorem eventually_sign_det_eq_of_hasDerivAt {A : ℝ → V →L[ℝ] V} {B : V →L[ℝ] V} {t₀ : ℝ}
    (hA : HasDerivAt A B t₀) (h₀ : A t₀ = 0) (hB : LinearMap.det (B : V →ₗ[ℝ] V) ≠ 0) :
    ∀ᶠ t in 𝓝[≠] t₀, SignType.sign (LinearMap.det (A t : V →ₗ[ℝ] V)) =
      SignType.sign (t - t₀) ^ finrank ℝ V * SignType.sign (LinearMap.det (B : V →ₗ[ℝ] V)) := by
  -- The slopes `(t - t₀)⁻¹ • A(t)` tend to `B`, so their determinants eventually have its sign.
  have hd : Tendsto (fun t ↦ (slope A t₀ t).det) (𝓝[≠] t₀) (𝓝 B.det) :=
    (ContinuousLinearMap.continuous_det.tendsto B).comp (hasDerivAt_iff_tendsto_slope.1 hA)
  have hsign : ∀ᶠ t in 𝓝[≠] t₀, SignType.sign (slope A t₀ t).det = SignType.sign B.det := by
    rcases hB.lt_or_gt with h | h
    · filter_upwards [hd.eventually (gt_mem_nhds h)] with t ht
      rw [sign_neg ht, sign_neg h]
    · filter_upwards [hd.eventually (lt_mem_nhds h)] with t ht
      rw [sign_pos ht, sign_pos h]
  filter_upwards [hsign, self_mem_nhdsWithin] with t ht hne
  -- `A(t) = (t - t₀) • slope`, and the determinant of a multiple scales by `(t - t₀) ^ dim V`.
  have hAt : A t = (t - t₀) • slope A t₀ t := by
    rw [slope_def_module, h₀, sub_zero, smul_smul, mul_inv_cancel₀ (sub_ne_zero.2 hne), one_smul]
  rw [hAt, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, sign_mul, sign_pow]
  exact congrArg _ ht

end TauCeti
