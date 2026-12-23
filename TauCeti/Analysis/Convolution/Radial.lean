/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Normed.Group.RadialFunction
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import scripts.DocRoles

set_option doc.verso true

/-!
# Convolution with radial kernels

Let $`E` be a finite-dimensional real normed space with an additive Haar measure $`\mu`, and let
$`\rho` be a *radial mollifier*: a nonnegative kernel of integral $`1`, supported in
$`\operatorname{ball}(0, R)`, whose value $`\rho y` depends only on $`\|y\|`. In polar coordinates
the mollification $`(\rho \star f)(x) = \int \rho(y) f(x - y)\, dy` is an average over $`r` of the
means of $`f` over the spheres $`\operatorname{sphere}(x, r)`, $`0 < r < R`, weighted by the radial
profile of $`\rho`. So if every such sphere mean is at least $`a`, then $`a \le (\rho \star f)(x)`.

## Main declarations

* {forward}`Function.IsRadial.le_convolution_lsmul_of_mul_le_integral_toSphere`: a lower bound for
  the means of $`f` over the spheres about $`x` of radius less than $`R` bounds the mollification
  $`(\rho \star f)(x)` by a radial mollifier supported in $`\operatorname{ball}(0, R)`.
-/

public section

namespace Function.IsRadial

open MeasureTheory Metric Set ContinuousLinearMap TauCeti
open scoped Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {ρ f : E → ℝ} {x : E}
  {R a : ℝ}

/-- *Sphere means bound radial mollifications.* Let {lean}`ρ` be a nonnegative radial kernel of
integral $`1` supported in {lean}`ball 0 R`. If
$`|S|\, a \le \int_S f(x + r\theta)\, d\sigma(\theta)` for every radius $`0 < r < R` at which
$`\theta \mapsto f(x + r\theta)` is integrable over the unit sphere $`S` (with its surface measure
{lean}`μ.toSphere`), and $`(\rho \star f)(x)` exists, then $`a \le (\rho \star f)(x)`. -/
theorem le_convolution_lsmul_of_mul_le_integral_toSphere [Nontrivial E]
    (hρr : ρ.IsRadial) (hρs : Function.support ρ ⊆ ball 0 R)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y ∂μ = 1) (hf : ConvolutionExistsAt ρ f x (lsmul ℝ ℝ) μ)
    (ha : ∀ r ∈ Ioo 0 R, Integrable (fun θ : sphere (0 : E) 1 ↦ f (x + r • (θ : E))) μ.toSphere →
      μ.toSphere.real univ * a ≤ ∫ θ : sphere (0 : E) 1, f (x + r • (θ : E)) ∂μ.toSphere) :
    a ≤ (ρ ⋆[lsmul ℝ ℝ, μ] f) x := by
  obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 := exists_norm_eq E zero_le_one
  have hρneg : ∀ y, ρ (-y) = ρ y := hρr.even
  -- Reflecting the variable of integration, `(ρ ⋆ f) x = ∫ ρ y f (x + y) dy`.
  have hint : Integrable (fun y ↦ ρ y * f (x + y)) μ := by
    simpa [hρneg, sub_eq_add_neg] using hf.integrable.comp_neg
  have hconv : (ρ ⋆[lsmul ℝ ℝ, μ] f) x = ∫ y, ρ y * f (x + y) ∂μ := by
    rw [convolution_def, ← integral_neg_eq_self]
    simp [hρneg, sub_eq_add_neg]
  obtain ⟨hP, hE⟩ := integrable_and_integral_eq_integral_prod_toSphere _ hint
  obtain ⟨hPa, hEa⟩ := integrable_and_integral_eq_integral_prod_toSphere _
    ((integrable_of_integral_eq_one hρ1).mul_const a)
  -- In polar coordinates, compare the integrals over each sphere `sphere 0 r`.
  calc a = ∫ y, ρ y * a ∂μ := by rw [integral_mul_const, hρ1, one_mul]
    _ ≤ ∫ y, ρ y * f (x + y) ∂μ := by
      rw [hEa, hE, integral_prod_symm _ hPa, integral_prod_symm _ hP]
      refine integral_mono_ae hPa.integral_prod_right hP.integral_prod_right ?_
      filter_upwards [hP.prod_left_ae] with r hr
      -- On the sphere of radius `r` the kernel is the constant `ρ (r • e)`.
      have hρr' (θ : sphere (0 : E) 1) : ρ ((r : ℝ) • (θ : E)) = ρ ((r : ℝ) • e) :=
        hρr (by simp [norm_smul, he, abs_of_pos r.property])
      simp only [hρr'] at hr ⊢
      rw [integral_const, integral_const_mul, smul_eq_mul]
      by_cases hc : ρ ((r : ℝ) • e) = 0
      · simp [hc]
      have hrR : (r : ℝ) < R := by
        simpa [norm_smul, he, abs_of_pos r.property] using hρs (Function.mem_support.2 hc)
      have hfr := ha r ⟨r.property, hrR⟩ ((integrable_const_mul_iff (IsUnit.mk0 _ hc) _).1 hr)
      calc μ.toSphere.real univ * (ρ ((r : ℝ) • e) * a)
          = ρ ((r : ℝ) • e) * (μ.toSphere.real univ * a) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hfr (hρ0 _)
    _ = (ρ ⋆[lsmul ℝ ℝ, μ] f) x := hconv.symm

end Function.IsRadial
