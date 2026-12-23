/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.FourierMultiplier
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Potential
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import scripts.DocRoles

set_option doc.verso true

/-!
# Second derivatives of the planar Newtonian potential as Riesz transforms

For $`\varphi : \mathbb{C} \to F` smooth with compact support, the planar Newtonian potential
$`u = G \star \varphi`, $`G z = -(2\pi)^{-1} \log \|z\|` ({name}`TauCeti.planarNewtonianKernel`),
solves $`-\Delta u = \varphi`. This file shows that its second derivatives are compositions of Riesz
transforms of $`\varphi`:

$`D^2u(v, w) = R_v R_w \varphi` almost everywhere
({forward}`TauCeti.coeFn_rieszTransform_rieszTransform_toLp_planarNewtonianKernel`).

This is the planar case of the identity
$`\partial_i \partial_j (\Phi \star \varphi) = R_i R_j \varphi` for the fundamental solution $`\Phi`
of $`-\Delta`; for $`n = 1` and $`n \ge 3` it is
{name (scope := "TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.FourierMultiplier")}`TauCeti.coeFn_rieszTransform_rieszTransform_toLp_newtonianKernel`.
On the Fourier side both sides have symbol
$`-\langle \xi, v \rangle \langle \xi, w \rangle / \|\xi\|^2` times that of $`\varphi`, but in the
plane the potential does not decay: it grows like $`G(z) \cdot \int \varphi`
({name}`TauCeti.tendsto_planarNewtonianKernel_convolution_sub_cocompact`). The identity holds
because this growth is slow enough for
{name}`TauCeti.coeFn_rieszTransform_rieszTransform_toLp_of_laplacian_eq_neg`, which asks in
dimension two for $`u z / \|z\| \to 0` and $`Du(z) \to 0` at infinity:

* $`\|u(z)\| \le \|u(z) - G(z) \cdot \int \varphi\| + (2\pi)^{-1} |\log \|z\|| \, \|\int \varphi\|`,
  and $`\log \|z\| / \|z\| \to 0`;
* $`Du = G \star D\varphi`, and $`D\varphi` has integral zero, so
  $`Du(z) = (G \star D\varphi)(z) - G(z) \cdot \int D\varphi \to 0`
  ({name}`TauCeti.tendsto_fderiv_planarNewtonianKernel_convolution_cocompact`).

The identity holds on every two-dimensional real inner product space $`E`, such as
{lean}`EuclideanSpace ℝ (Fin 2)`, and not only on $`\mathbb{C}`. For a linear isometry
$`e : E \simeq \mathbb{C}` the Newtonian potential on $`E` is $`u = (G \circ e) \star \varphi`, with
kernel $`(G \circ e) x = -(2\pi)^{-1} \log \|x\|`; it is the planar potential of
$`\varphi \circ e^{-1}` read in the coordinates $`e`
({name}`TauCeti.planarNewtonianKernel_comp_convolution`), so it has the same growth at infinity, and
$`D^2u(v, w) = R_v R_w \varphi` on $`E`
({forward}`TauCeti.coeFn_rieszTransform_rieszTransform_toLp_planarNewtonianKernel_comp`). In the
form $`T_{m_{v,w}} \varphi = -D^2u(v, w)` for the Hessian multiplier with symbol
$`\langle \xi, v \rangle \langle \xi, w \rangle / \|\xi\|^2` this is
{forward}`TauCeti.coeFn_fourierMultiplierCLM_hessianSymbolLp_toLp_planarNewtonianKernel_comp`.

## Main declarations

* {forward}`TauCeti.coeFn_rieszTransform_rieszTransform_toLp_planarNewtonianKernel_comp`:
  $`D^2((G \circ e) \star \varphi)(v, w) = R_v R_w \varphi` on a two-dimensional space $`E`, for a
  linear isometry $`e : E \simeq \mathbb{C}`.
* {forward}`TauCeti.coeFn_fourierMultiplierCLM_hessianSymbolLp_toLp_planarNewtonianKernel_comp`:
  $`T_{m_{v,w}} \varphi = -D^2((G \circ e) \star \varphi)(v, w)`.
* {forward}`TauCeti.coeFn_rieszTransform_rieszTransform_toLp_planarNewtonianKernel`:
  $`D^2(G \star \varphi)(v, w) = R_v R_w \varphi` on $`\mathbb{C}`.

## References

* E. M. Stein, _Singular Integrals and Differentiability Properties of Functions_, Chapter III,
  §1.
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Section 9.4.
-/

public section

noncomputable section

namespace TauCeti

open ContinuousLinearMap Filter MeasureTheory Module Topology
open scoped Convolution ContDiff Laplacian

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {φ : ℂ → F}

/-- The planar Newtonian potential grows sublinearly: $`\|G \star \varphi\| / \|z\| \to 0` at
infinity, because it differs from $`G(z) \cdot \int \varphi` by a function tending to zero and
$`\log \|z\| / \|z\| \to 0`. -/
private theorem tendsto_rpow_mul_norm_planarNewtonianKernel_convolution
    (hc : HasCompactSupport φ) :
    Tendsto (fun z => ‖z‖ ^ ((finrank ℝ ℂ : ℝ) / 2 - 2) * ‖(planarNewtonianKernel ⋆ φ) z‖)
      (cocompact ℂ) (𝓝 0) := by
  have hexp : ((finrank ℝ ℂ : ℕ) : ℝ) / 2 - 2 = -1 := by
    rw [Complex.finrank_real_complex]
    norm_num
  rw [hexp]
  set u := planarNewtonianKernel ⋆ φ
  set M := ‖∫ w, φ w‖
  have hinv : Tendsto (fun z : ℂ => ‖z‖⁻¹) (cocompact ℂ) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop
  have hlog : Tendsto (fun z : ℂ => |Real.log ‖z‖ / ‖z‖|) (cocompact ℂ) (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_norm_cocompact_atTop (E := ℂ))
    simpa [Function.comp_def] using h.abs
  have hlim := (hinv.mul (tendsto_planarNewtonianKernel_convolution_sub_cocompact hc).norm).add
    ((hlog.const_mul (2 * Real.pi)⁻¹).mul_const M)
  simp only [norm_zero, mul_zero, zero_mul, add_zero] at hlim
  refine squeeze_zero (fun z => by positivity) (fun z => ?_) hlim
  rw [Real.rpow_neg_one]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  calc ‖z‖⁻¹ * ‖u z‖
      ≤ ‖z‖⁻¹ * (‖u z - planarNewtonianKernel z • ∫ w, φ w‖ +
          ‖planarNewtonianKernel z • ∫ w, φ w‖) :=
        mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ _) (by positivity)
    _ = ‖z‖⁻¹ * ‖u z - planarNewtonianKernel z • ∫ w, φ w‖ +
          (2 * Real.pi)⁻¹ * |Real.log ‖z‖ / ‖z‖| * M := by
        rw [norm_smul, norm_planarNewtonianKernel, abs_div, abs_of_pos hz0]
        ring

/-! ### In the coordinates of a linear isometry -/

section LinearIsometryEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (e : E ≃ₗᵢ[ℝ] ℂ) {g : E → F}

/-- On a two-dimensional space identified with $`\mathbb{C}` by {lean}`e`, the potential
$`(G \circ e) \star g` grows sublinearly, since it is the planar potential of $`g \circ e^{-1}` read
in the coordinates {lean}`e`. -/
private theorem tendsto_rpow_mul_norm_planarNewtonianKernel_comp_convolution
    (hc : HasCompactSupport g) :
    Tendsto (fun x => ‖x‖ ^ ((finrank ℝ E : ℝ) / 2 - 2) * ‖((planarNewtonianKernel ∘ e) ⋆ g) x‖)
      (cocompact E) (𝓝 0) := by
  rw [planarNewtonianKernel_comp_convolution, e.toLinearEquiv.finrank_eq]
  refine ((tendsto_rpow_mul_norm_planarNewtonianKernel_convolution
    (hc.comp_homeomorph e.symm.toHomeomorph)).comp e.toHomeomorph.map_cocompact.le).congr
    fun x => ?_
  simp

/-- On a two-dimensional space identified with $`\mathbb{C}` by {lean}`e`, the derivative of the
potential $`(G \circ e) \star g` tends to zero at infinity. -/
private theorem tendsto_norm_fderiv_planarNewtonianKernel_comp_convolution
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    Tendsto (fun x => ‖x‖ ^ ((finrank ℝ E : ℝ) / 2 - 1) *
        ‖fderiv ℝ ((planarNewtonianKernel ∘ e) ⋆ g) x‖) (cocompact E) (𝓝 0) := by
  have h := ((tendsto_fderiv_planarNewtonianKernel_convolution_cocompact
    (hg.comp e.symm.contDiff) (hc.comp_homeomorph e.symm.toHomeomorph)).norm.comp
      e.toHomeomorph.map_cocompact.le)
  rw [norm_zero] at h
  refine h.congr fun x => ?_
  rw [e.toLinearEquiv.finrank_eq, Complex.finrank_real_complex,
    planarNewtonianKernel_comp_convolution, ← LinearIsometryEquiv.coe_toContinuousLinearEquiv e,
    ContinuousLinearEquiv.comp_right_fderiv]
  norm_num

variable [CompleteSpace F]

/-- *The Hessian multiplier on the planar Newtonian potential.* On a real inner product space
{lean}`E` identified with $`\mathbb{C}` by a linear isometry {lean}`e`, such as
{lean}`EuclideanSpace ℝ (Fin 2)`, let $`\varphi` be smooth with compact support. The Fourier
multiplier $`T_{m_{v,w}}` with symbol $`\langle \xi, v \rangle \langle \xi, w \rangle / \|\xi\|^2`
sends $`\varphi` to $`-D^2u(v, w)` almost everywhere, where $`u = (G \circ e) \star \varphi` is the
Newtonian potential with kernel $`(G \circ e) x = -(2\pi)^{-1} \log \|x\|`, the solution of
$`-\Delta u = \varphi`. -/
theorem coeFn_fourierMultiplierCLM_hessianSymbolLp_toLp_planarNewtonianKernel_comp
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (v w : E) :
    Lp.fourierMultiplierCLM F (hessianSymbolLp v w)
        ((hg.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc).toLp g) =ᵐ[volume]
      fun x => -iteratedFDeriv ℝ 2 ((planarNewtonianKernel ∘ e) ⋆ g) x ![v, w] :=
  coeFn_fourierMultiplierCLM_hessianSymbolLp_toLp_of_laplacian_eq_neg
    (contDiff_planarNewtonianKernel_comp_convolution e hg hc)
    (laplacian_planarNewtonianKernel_comp_convolution e (hg.of_le (by simp)) hc) _ hc
    (tendsto_rpow_mul_norm_planarNewtonianKernel_comp_convolution e hc)
    (tendsto_norm_fderiv_planarNewtonianKernel_comp_convolution e (hg.of_le (by simp)) hc) v w

/-- *Second derivatives of the planar Newtonian potential are Riesz transforms*, on every real inner
product space {lean}`E` identified with $`\mathbb{C}` by a linear isometry {lean}`e`, such as
{lean}`EuclideanSpace ℝ (Fin 2)`. For $`\varphi` smooth with compact support on {lean}`E`, the
Newtonian potential $`u = (G \circ e) \star \varphi`, with kernel
$`(G \circ e) x = -(2\pi)^{-1} \log \|x\|`, has second derivatives

$`D^2u(v, w) = R_v R_w \varphi`

almost everywhere, where $`R_v` is the Riesz transform with symbol
$`-i \langle \xi, v \rangle / \|\xi\|`. -/
theorem coeFn_rieszTransform_rieszTransform_toLp_planarNewtonianKernel_comp
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (v w : E) :
    rieszTransform F v (rieszTransform F w
        ((hg.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc).toLp g)) =ᵐ[volume]
      fun x => iteratedFDeriv ℝ 2 ((planarNewtonianKernel ∘ e) ⋆ g) x ![v, w] :=
  coeFn_rieszTransform_rieszTransform_toLp_of_laplacian_eq_neg
    (contDiff_planarNewtonianKernel_comp_convolution e hg hc)
    (laplacian_planarNewtonianKernel_comp_convolution e (hg.of_le (by simp)) hc) _ hc
    (tendsto_rpow_mul_norm_planarNewtonianKernel_comp_convolution e hc)
    (tendsto_norm_fderiv_planarNewtonianKernel_comp_convolution e (hg.of_le (by simp)) hc) v w

end LinearIsometryEquiv

variable [CompleteSpace F]

/-- *Second derivatives of the planar Newtonian potential are Riesz transforms.* For {lean}`φ`
smooth with compact support on $`\mathbb{C}`, the Newtonian potential $`u = G \star \varphi`, the
solution of $`-\Delta u = \varphi` with the logarithmic kernel $`G z = -(2\pi)^{-1} \log \|z\|`, has
second derivatives

$`D^2u(v, w) = R_v R_w \varphi`

almost everywhere, where $`R_v` is the Riesz transform with symbol
$`-i \langle \xi, v \rangle / \|\xi\|`. -/
theorem coeFn_rieszTransform_rieszTransform_toLp_planarNewtonianKernel (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (v w : ℂ) :
    rieszTransform F v (rieszTransform F w
        ((hφ.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc).toLp φ)) =ᵐ[volume]
      fun z => iteratedFDeriv ℝ 2 (planarNewtonianKernel ⋆ φ) z ![v, w] := by
  have h := coeFn_rieszTransform_rieszTransform_toLp_planarNewtonianKernel_comp
    (LinearIsometryEquiv.refl ℝ ℂ) hφ hc v w
  rwa [LinearIsometryEquiv.coe_refl, Function.comp_id] at h

end TauCeti
