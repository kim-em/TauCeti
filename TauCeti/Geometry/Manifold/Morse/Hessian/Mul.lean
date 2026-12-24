/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Hessian
import TauCeti.Analysis.Calculus.SecondDerivative.Mul
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Critical Hessians of products at second-order zeros

Let $`g` be a $`C^2` function on a manifold without boundary which vanishes at $`x` together with
its differential, and let $`\varphi` be any $`C^2` function. Multiplying $`g` by $`\varphi`
multiplies its critical Hessian at $`x` by $`\varphi x` and keeps $`x` a critical point: in the
product rule

$`d^2(\varphi g) = \varphi\, d^2 g + d\varphi \otimes dg + dg \otimes d\varphi + g\, d^2\varphi`

every term but the first vanishes at $`x` ({name}`TauCeti.fderiv_fderiv_sum_mul_of_eq_zero`, read in
a chart). For a finite sum $`\sum_k \varphi_k g_k` of such products the critical Hessian at $`x` is
therefore $`\sum_k \varphi_k(x) \operatorname{Hess} g_k(x)`
({forward}`TauCeti.criticalHessian_sum_mul_of_eq_zero`). This is how Hessians prescribed in local
trivializations are glued by a partition of unity: the partition functions enter only through their
values at $`x`. That $`x` stays a critical point needs only first derivatives
({forward}`TauCeti.mvfderiv_sum_mul_of_eq_zero`).

## Main results

* {forward}`TauCeti.mvfderiv_sum_mul_of_eq_zero`: $`x` is a critical point of
  $`\sum_k \varphi_k g_k`.
* {forward}`TauCeti.criticalHessian_sum_mul_of_eq_zero`: its critical Hessian is
  $`\sum_k \varphi_k(x) \operatorname{Hess} g_k(x)`.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*} (s : Finset ι)
  {φ g : ι → M → ℝ} {x : M}

/-- *A finite sum of products with first-order zeros has a critical point.* If every $`g(k)` is
differentiable at {lean}`x` and vanishes there together with its differential, and every
$`\varphi k` is differentiable at {lean}`x`, then the differential of $`\sum_k \varphi_k g_k`
vanishes at {lean}`x`. -/
theorem mvfderiv_sum_mul_of_eq_zero (hφ : ∀ k ∈ s, MDifferentiableAt I 𝓘(ℝ) (φ k) x)
    (hg : ∀ k ∈ s, MDifferentiableAt I 𝓘(ℝ) (g k) x) (hg0 : ∀ k ∈ s, g k x = 0)
    (hdg : ∀ k ∈ s, mvfderiv I (g k) x = 0) :
    mvfderiv I (fun y ↦ ∑ k ∈ s, φ k y * g k y) x = 0 := by
  rw [mvfderiv_fun_sum (f := fun k y ↦ φ k y * g k y) fun k hk ↦ (hφ k hk).mul (hg k hk)]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [mvfderiv_fun_mul (hφ k hk) (hg k hk), hg0 k hk, hdg k hk]
  simp

/-- *The critical Hessian of a finite sum of products with second-order zeros.* If every $`g(k)` is
$`C^2` at {lean}`x` and vanishes there together with its differential, and every $`\varphi k` is
$`C^2` at {lean}`x`, then the critical Hessian of $`\sum_k \varphi_k g_k` at {lean}`x` is
$`\sum_k \varphi_k(x) \operatorname{Hess} g_k(x)`: the derivatives of the factors $`\varphi_k` do
not contribute. -/
theorem criticalHessian_sum_mul_of_eq_zero [I.Boundaryless]
    (hφ : ∀ k ∈ s, ContMDiffAt I 𝓘(ℝ) 2 (φ k) x) (hg : ∀ k ∈ s, ContMDiffAt I 𝓘(ℝ) 2 (g k) x)
    (hg0 : ∀ k ∈ s, g k x = 0) (hdg : ∀ k ∈ s, mvfderiv I (g k) x = 0) :
    criticalHessian I (fun y ↦ ∑ k ∈ s, φ k y * g k y) x =
      ∑ k ∈ s, φ k x • criticalHessian I (g k) x := by
  have h := fderiv_fderiv_sum_mul_of_eq_zero s
    (fun k hk ↦ (hφ k hk).contDiffAt_comp_extChartAt_symm)
    (fun k hk ↦ (hg k hk).contDiffAt_comp_extChartAt_symm)
    (fun k hk ↦ by simpa using hg0 k hk)
    fun k hk ↦ by rw [← TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]; exact hdg k hk
  rw [criticalHessian_def]
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [criticalHessian_def, Function.comp_apply, extChartAt_to_inv]
  -- The two sides differ only in reading the model space `E` as `TangentSpace I x`.
  rfl

end TauCeti
