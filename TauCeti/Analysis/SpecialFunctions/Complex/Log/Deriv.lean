/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Complex.IteratedDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Derivatives of the complex logarithm

This file records the derivative of a logarithm with a scaled argument on its slit domain, the
holomorphy of the branch $`\log z_0 + \log (t / z_0)` of the logarithm at $`z_0 \ne 0`, the first
two derivatives of $`u \cdot \log` on {name}`Complex.slitPlane`, and the smoothness and higher
derivatives along the real parameter $`t : \mathbb{R}` of the shifted principal complex logarithm
{forward_lean}`fun t : ℝ ↦ Complex.log ((t : ℂ) + z)` whenever $`(u : \mathbb{C}) + z` lies in
{name}`Complex.slitPlane`.

## Main results

* {forward}`Complex.hasDerivAt_log_div_const`: the derivative of $`w \mapsto \log (w / c)` is
  $`z^{-1}` on the resulting slit domain.
* {forward}`Complex.contDiffAt_log_add_log_div`: the branch $`t \mapsto \log z_0 + \log (t / z_0)`
  of the logarithm is holomorphic at $`z_0 \ne 0`.
* {forward}`Complex.deriv_mul_log`, {forward}`Complex.deriv_deriv_mul_log`: at a point of
  {name}`Complex.slitPlane`, the first two derivatives of $`u \cdot \log` are $`u' \log + u / z` and
  $`u'' \log + 2 u' / z - u / z^2`.
* {forward}`Complex.contDiffAt_log_ofReal_add`: arbitrary-order real smoothness of
  {forward_lean}`fun t : ℝ ↦ Complex.log (t + z)` at $`u : \mathbb{R}` when
  {forward_lean}`(u : ℂ) + z ∈ Complex.slitPlane`.
* {forward}`Complex.iteratedDeriv_log_ofReal_add`: for $`k \ge 1` and
  {forward_lean}`(u : ℂ) + z ∈ Complex.slitPlane`,
  $`\operatorname{iteratedDeriv}(k, t \mapsto \log((t : \mathbb{C}) + z))(u) = (-1)^{k - 1} (k - 1)! / (u + z)^k`.
-/

public section

open Filter Topology
open scoped ContDiff Nat

namespace Complex

/-- The derivative of the logarithm of $`z / c` is $`z^{-1}` on the resulting slit domain. -/
theorem hasDerivAt_log_div_const (z : ℂ) {c : ℂ} (hz : z / c ∈ slitPlane) :
    HasDerivAt (fun w : ℂ ↦ log (w / c)) z⁻¹ z := by
  obtain ⟨hz0, hc⟩ := div_ne_zero_iff.mp (slitPlane_ne_zero hz)
  have h : HasDerivAt (fun w : ℂ ↦ w / c) (1 / c) z :=
    (hasDerivAt_id z).div_const c
  convert h.clog hz using 1
  field_simp [hc, hz0]

/-- The branch $`t \mapsto \log z_0 + \log (t / z_0)` of the logarithm is holomorphic, of every
order, at $`z_0 \ne 0`, even when {lean}`z₀` lies on the branch cut of the principal logarithm. It
is a logarithm of every $`t \ne 0`
({name (scope := "TauCeti.Analysis.SpecialFunctions.Exp.Periodic")}`Complex.exp_log_add_log_div`).
-/
theorem contDiffAt_log_add_log_div {z₀ : ℂ} (hz₀ : z₀ ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℂ n (fun t ↦ log z₀ + log (t / z₀)) z₀ :=
  contDiffAt_const.add <| (contDiffAt_log (by simp [hz₀])).comp z₀
    (contDiff_id.div_const z₀).contDiffAt

/-- At a point {lean}`z` of the slit plane at which {lean}`u` is differentiable, the derivative of
$`u \cdot \log` is $`u' \log + u / z`. -/
theorem deriv_mul_log {u : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℂ u z) (hz : z ∈ slitPlane) :
    deriv (fun y ↦ u y * log y) z = deriv u z * log z + u z * z⁻¹ :=
  (hu.hasDerivAt.mul (hasDerivAt_log hz)).deriv

/-- At a point {lean}`z` of the slit plane near which {lean}`u` is differentiable and at which $`u'`
is differentiable, the second derivative of $`u \cdot \log` is $`u'' \log + 2 u' / z - u / z^2`. -/
theorem deriv_deriv_mul_log {u : ℂ → ℂ} {z : ℂ} (hu : ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ u y)
    (hu' : DifferentiableAt ℂ (deriv u) z) (hz : z ∈ slitPlane) :
    deriv (deriv fun y ↦ u y * log y) z =
      deriv (deriv u) z * log z + 2 * deriv u z * z⁻¹ - u z * (z ^ 2)⁻¹ := by
  have hev : deriv (fun y ↦ u y * log y) =ᶠ[𝓝 z] fun y ↦ deriv u y * log y + u y * y⁻¹ :=
    (hu.and (isOpen_slitPlane.mem_nhds hz)).mono fun y hy ↦ deriv_mul_log hy.1 hy.2
  have hd := (hu'.hasDerivAt.fun_mul (hasDerivAt_log hz)).fun_add
    (hu.self_of_nhds.hasDerivAt.fun_mul (hasDerivAt_inv (slitPlane_ne_zero hz)))
  rw [hev.deriv_eq, hd.deriv]
  ring

/-- For {lean}`(u : ℂ) + z ∈ Complex.slitPlane`, the shifted principal logarithm
$`t \mapsto \log (t + z)` is smooth of arbitrary order at $`u : \mathbb{R}`. -/
theorem contDiffAt_log_ofReal_add {u : ℝ} {z : ℂ} (h : (u : ℂ) + z ∈ slitPlane)
    (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun t : ℝ ↦ log ((t : ℂ) + z)) u := by
  have hlin : ContDiffAt ℝ n (fun t : ℝ ↦ (t : ℂ) + z) u :=
    ofRealCLM.contDiff.contDiffAt.add contDiffAt_const
  exact ((contDiffAt_log h).restrict_scalars ℝ).comp u hlin

/-- For $`k \ge 1` and {lean}`(u : ℂ) + z ∈ Complex.slitPlane`, the {lean}`k`-th derivative of
$`t \mapsto \log (t + z)` at $`u : \mathbb{R}` is $`(-1)^{k - 1} \cdot (k - 1)! / (u + z)^k`. -/
theorem iteratedDeriv_log_ofReal_add {k : ℕ} (hk : 1 ≤ k) {u : ℝ} {z : ℂ}
    (h : (u : ℂ) + z ∈ slitPlane) :
    iteratedDeriv k (fun t : ℝ ↦ log ((t : ℂ) + z)) u =
      (-1 : ℂ) ^ (k - 1) * ((k - 1)! : ℂ) / ((u : ℂ) + z) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hU : IsOpen {w : ℂ | w + z ∈ slitPlane} :=
    isOpen_slitPlane.preimage (continuous_id.add continuous_const)
  have hf : DifferentiableOn ℂ (fun w : ℂ ↦ log (w + z)) {w : ℂ | w + z ∈ slitPlane} :=
    fun w hw ↦ ((hasDerivAt_log hw).comp_add_const w z).differentiableAt.differentiableWithinAt
  simp only [hf.iteratedDeriv_comp_ofReal hU (m + 1) h, iteratedDeriv_comp_add_const,
    _root_.iteratedDeriv_succ_log h, Nat.add_sub_cancel]
  have hexp : -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_neg, zpow_natCast, div_eq_mul_inv]

end Complex
