/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.LineDeriv.Divergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Topology.Algebra.Support
import scripts.DocRoles

set_option doc.verso true

/-!
# The ground state identity for Hardy's inequality

Let $`E` be a real inner product space of dimension $`n` and $`b = (n - 2) / 2`. Away from the
origin the function $`\omega = \|x\|^{-b}` solves $`-\Delta\omega = b^2 \omega / \|x\|^2`: it is the
ground state of the Hardy operator $`-\Delta - b^2 / \|x\|^2`. Writing a function $`u` with compact
support away from the origin as $`u = \|x\|^{-b} v` and integrating the cross term by parts gives
the _ground state identity_

$`\int \|\nabla u\|^2 - b^2 \int u^2 / \|x\|^2 = \int \|x\|^{2 - n} \|\nabla(\|x\|^{b} u)\|^2`

against every additive Haar measure ({forward}`TauCeti.groundState_identity`). Its right-hand side
is nonnegative, so it is an identity form of Hardy's inequality
$`b^2 \int u^2 / \|x\|^2 \le \int \|\nabla u\|^2` with an explicit remainder.

The proof is pointwise followed by one integration by parts. For every real $`b` and $`x \ne 0`,

$`\|x\|^{-2b} \|D(\|x\|^{b} u)\|^2 = \|Du\|^2 + b \|x\|^{-2} D(u^2)(x)(x) + b^2 \|x\|^{-2} u^2`,

and the divergence of the field $`\|x\|^{-2} x` is $`(n - 2) \|x\|^{-2}`, so the middle term
integrates to $`-(n - 2) b \int u^2 / \|x\|^2 = -2b^2 \int u^2 / \|x\|^2`
({name}`TauCeti.integral_norm_rpow_mul_fderiv_apply_self`).

## Main results

* {forward}`TauCeti.norm_rpow_mul_sq_norm_fderiv_norm_rpow_mul`: the pointwise identity above.
* {forward}`TauCeti.groundState_identity`: the ground state identity.

## References

* R. L. Frank, _Sobolev inequalities and uncertainty principles in mathematical physics, part I_,
  lecture notes, LMU Munich, 2011, Lemma 1.5 and the proof of Theorem 1.4: the ground state
  substitution $`u = \omega v` for a positive solution $`\omega` of $`-\Delta\omega + V\omega = 0`,
  here $`\omega = \|x\|^{-(n - 2) / 2}` and $`V = -((n - 2) / 2)^2 / \|x\|^2`.
-/

public section

namespace TauCeti

open MeasureTheory Module InnerProductSpace
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- *The pointwise ground state identity.* For every real {lean}`b`, a function {lean}`u`
differentiable at a point $`x \ne 0` satisfies
$`\|x\|^{-2b} \|D(\|x\|^{b} u)(x)\|^2 = \|Du(x)\|^2 + b \|x\|^{-2} D(u^2)(x)(x) + b^2 \|x\|^{-2} u(x)^2`.
-/
theorem norm_rpow_mul_sq_norm_fderiv_norm_rpow_mul [CompleteSpace E] {u : E → ℝ} {x : E}
    (hu : DifferentiableAt ℝ u x) (hx : x ≠ 0) (b : ℝ) :
    ‖x‖ ^ (-(2 * b)) * ‖fderiv ℝ (fun y ↦ ‖y‖ ^ b * u y) x‖ ^ 2 =
      ‖fderiv ℝ u x‖ ^ 2 + b * (‖x‖ ^ (-2 : ℝ) * fderiv ℝ (fun y ↦ u y ^ 2) x x) +
        b ^ 2 * (‖x‖ ^ (-2 : ℝ) * u x ^ 2) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  -- the gradient of `u` at `x`, and that of `‖x‖ ^ b u` in terms of it
  set g := (toDual ℝ E).symm (fderiv ℝ u x)
  have hgv (v : E) : ⟪g, v⟫ = fderiv ℝ u x v := toDual_symm_apply
  have hL : fderiv ℝ (fun y ↦ ‖y‖ ^ b * u y) x =
      toDual ℝ E (‖x‖ ^ b • g + (u x * (b * ‖x‖ ^ (b - 2))) • x) := by
    rw [fderiv_fun_mul (hasFDerivAt_norm_rpow_of_ne b hx).differentiableAt hu,
      (hasFDerivAt_norm_rpow_of_ne b hx).fderiv]
    ext v
    simp [hgv, mul_comm, mul_left_comm]
  have hsq : fderiv ℝ (fun y ↦ u y ^ 2) x x = 2 * u x * fderiv ℝ u x x := by
    rw [(hu.hasFDerivAt.pow 2).fderiv]
    simp
  have h₁ : ‖x‖ ^ (-(2 * b)) = ((‖x‖ ^ b) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hr.le, mul_comm, Real.rpow_mul hr.le, Real.rpow_two]
  have h₂ : ‖x‖ ^ (b - 2) = ‖x‖ ^ b / ‖x‖ ^ 2 := by rw [Real.rpow_sub hr, Real.rpow_two]
  have h₃ : ‖x‖ ^ (-2 : ℝ) = (‖x‖ ^ 2)⁻¹ := by rw [Real.rpow_neg hr.le, Real.rpow_two]
  have hgn : ‖g‖ = ‖fderiv ℝ u x‖ := LinearIsometryEquiv.norm_map _ _
  -- expand the squared norm of the sum
  rw [hL, LinearIsometryEquiv.norm_map, hsq, norm_add_sq_real, h₁, h₂, h₃]
  simp only [norm_smul, real_inner_smul_left, real_inner_smul_right, hgv, hgn, mul_pow,
    Real.norm_eq_abs, sq_abs]
  field_simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- *The ground state identity.* For a real $`C^1` function {lean}`u` with compact support away from
the origin of an inner product space of dimension $`n`,
$`\int \|\nabla u\|^2 - ((n - 2) / 2)^2 \int u^2 / \|x\|^2 = \int \|x\|^{2 - n} \|\nabla(\|x\|^{(n - 2) / 2} u)\|^2`
against every additive Haar measure. -/
theorem groundState_identity {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (h0 : (0 : E) ∉ tsupport u) :
    (∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ) -
        (((finrank ℝ E : ℝ) - 2) / 2) ^ 2 * ∫ x, u x ^ 2 / ‖x‖ ^ 2 ∂μ =
      ∫ x, ‖x‖ ^ (2 - (finrank ℝ E : ℝ)) *
        ‖fderiv ℝ (fun y ↦ ‖y‖ ^ (((finrank ℝ E : ℝ) - 2) / 2) * u y) x‖ ^ 2 ∂μ := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set b : ℝ := (n - 2) / 2 with hb
  have hne {x : E} (hx : x ∈ tsupport u) : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
  have hdu := hu.differentiable one_ne_zero
  have hsub : tsupport (fun y ↦ u y ^ 2) ⊆ tsupport u :=
    tsupport_comp_subset (g := fun t : ℝ ↦ t ^ 2) (by simp) u
  have hpt (x : E) : ‖x‖ ^ (2 - n) * ‖fderiv ℝ (fun y ↦ ‖y‖ ^ b * u y) x‖ ^ 2 =
      ‖fderiv ℝ u x‖ ^ 2 + b * (‖x‖ ^ (-2 : ℝ) * fderiv ℝ (fun y ↦ u y ^ 2) x x) +
        b ^ 2 * (‖x‖ ^ (-2 : ℝ) * u x ^ 2) := by
    by_cases hx : x ∈ tsupport u
    · rw [show 2 - n = -(2 * b) by rw [hb]; ring]
      exact norm_rpow_mul_sq_norm_fderiv_norm_rpow_mul (hdu x) (hne hx) b
    · have h₁ : x ∉ tsupport fun y ↦ ‖y‖ ^ b * u y := fun h ↦ hx (tsupport_mul_subset_right h)
      simp [fderiv_of_notMem_tsupport ℝ h₁, fderiv_of_notMem_tsupport ℝ hx,
        fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hsub h), image_eq_zero_of_notMem_tsupport hx]
  -- integrability of the three terms
  have hint (s : ℝ) {g : E → ℝ} (hg : Continuous g) (hgu : ∀ x ∉ tsupport u, g x = 0) :
      Integrable (fun x ↦ ‖x‖ ^ s * g x) μ := by
    have hgs : tsupport g ⊆ {0}ᶜ := fun x hx ↦ hne <|
      closure_minimal (fun y hy ↦ not_imp_comm.1 (hgu y) hy) (isClosed_tsupport u) hx
    have hcont : Continuous fun x ↦ ‖x‖ ^ s * g x := by
      simpa only [smul_eq_mul] using hg.smul_of_continuousOn_of_tsupport_subset hgs
        fun x hx ↦ (contDiffAt_norm_rpow_of_ne (n := 0) s hx).continuousAt.continuousWithinAt
    exact hcont.integrable_of_hasCompactSupport
      (hc.mono' (Function.support_subset_iff'.2 fun x hx ↦ by simp [hgu x hx]))
  have hA : Integrable (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) μ :=
    ((hu.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
      (hc.mono' (Function.support_subset_iff'.2 fun x hx ↦ by
        simp [fderiv_of_notMem_tsupport ℝ hx]))
  have hu2 : ContDiff ℝ 1 fun y ↦ u y ^ 2 := hu.pow 2
  have hB : Integrable (fun x ↦ ‖x‖ ^ (-2 : ℝ) * fderiv ℝ (fun y ↦ u y ^ 2) x x) μ :=
    hint (-2) ((hu2.continuous_fderiv one_ne_zero).clm_apply continuous_id)
    fun x hx ↦ by simp [fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hsub h)]
  have hC : Integrable (fun x ↦ ‖x‖ ^ (-2 : ℝ) * u x ^ 2) μ :=
    hint (-2) (hu.continuous.pow 2) fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
  -- the cross term integrates by parts against the field `‖x‖ ^ (-2) x`
  have hrad := integral_norm_rpow_mul_fderiv_apply_self (μ := μ) (-2) hu2
    (hc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)) fun h ↦ h0 (hsub h)
  have hC' : ∫ x, u x ^ 2 / ‖x‖ ^ 2 ∂μ = ∫ x, ‖x‖ ^ (-2 : ℝ) * u x ^ 2 ∂μ :=
    integral_congr_ae (.of_forall fun x ↦ by
      simp [Real.rpow_neg (norm_nonneg x), div_eq_inv_mul])
  have hAB : Integrable (fun x ↦ ‖fderiv ℝ u x‖ ^ 2 +
      b * (‖x‖ ^ (-2 : ℝ) * fderiv ℝ (fun y ↦ u y ^ 2) x x)) μ := hA.add (hB.const_mul b)
  simp_rw [hpt]
  rw [integral_add hAB (hC.const_mul _), integral_add hA (hB.const_mul b),
    integral_const_mul, integral_const_mul, hrad, hC', hb]
  ring

end TauCeti
