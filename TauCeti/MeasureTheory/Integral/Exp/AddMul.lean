/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import scripts.DocRoles

set_option doc.verso true

/-!
# Derivative of the integral of $`\exp(u + t(v))`

For functions $`u` and $`v` such that $`\exp(u + s(v))` is integrable for every real $`s` near
$`t_0`, this file differentiates $`t \mapsto \int \exp(u + t v)\, d\mu` under the integral sign:

$`\frac{d}{dt} \int \exp(u + t v)\, d\mu = \int v \exp(u + t v)\, d\mu`.

This is the directional derivative of the exponential integral $`\int e^u\, d\mu` at $`u` in the
direction $`v`, the derivative of the exponential term in Liouville-type energies such as
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.LiouvilleEnergy.Basic")}`TauCeti.Manifold.liouvilleEnergy`.
The integrability hypothesis holds for continuous $`u` and $`v` on a compact space with a finite
measure, and, by Trudinger's inequality, for the values of $`H^1` functions on a closed surface.

## Main declarations

* {forward}`TauCeti.hasDerivAt_integral_exp_add_mul`: the derivative of
  $`t \mapsto \int \exp(u + t v)\, d\mu`.
-/

public section

open MeasureTheory

open scoped Topology

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- *Differentiating $`\int \exp(u + t v)\, d\mu`.* Let $`\exp(u + s(v))` be integrable for every
real $`s` near {lean}`t₀`. Then the derivative of $`t \mapsto \int \exp(u + t v)\, d\mu` at
{lean}`t₀` is $`\int v \exp(u + t_0 v)\, d\mu`. -/
theorem hasDerivAt_integral_exp_add_mul {u v : X → ℝ} {t₀ : ℝ}
    (hint : ∀ᶠ s in 𝓝 t₀, Integrable (fun x ↦ Real.exp (u x + s * v x)) μ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x, Real.exp (u x + t * v x) ∂μ)
      (∫ x, v x * Real.exp (u x + t₀ * v x) ∂μ) t₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hint
  set δ := ε / 3 with hδ
  have hδ0 : 0 < δ := by positivity
  have hint₀ := hball t₀ (Metric.mem_ball_self hε)
  have hint_add := hball (t₀ + 2 * δ) (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hint_sub := hball (t₀ - 2 * δ) (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  -- `v` is measurable, as the difference quotient of the exponents at `t₀ + 2δ` and `t₀`.
  have hv : AEStronglyMeasurable v μ := by
    have h := ((Real.aemeasurable_of_aemeasurable_exp hint_add.aemeasurable).sub
      (Real.aemeasurable_of_aemeasurable_exp hint₀.aemeasurable)).const_mul (2 * δ)⁻¹
    refine (h.congr (ae_of_all _ fun x ↦ ?_)).aestronglyMeasurable
    simp only [Pi.sub_apply]
    field_simp
    ring
  have hbound (x : X) (t : ℝ) (ht : t ∈ Metric.ball t₀ δ) :
      ‖v x * Real.exp (u x + t * v x)‖ ≤
        δ⁻¹ * (Real.exp (u x + (t₀ + 2 * δ) * v x) + Real.exp (u x + (t₀ - 2 * δ) * v x)) := by
    rw [Real.norm_eq_abs]
    exact TauCeti.abs_mul_exp_add_mul_le hδ0 (Real.dist_eq t t₀ ▸ Metric.mem_ball.1 ht).le
  have hderiv (x : X) (t : ℝ) :
      HasDerivAt (fun t ↦ Real.exp (u x + t * v x)) (v x * Real.exp (u x + t * v x)) t := by
    have := (((hasDerivAt_id' t).mul_const (v x)).const_add (u x)).exp
    convert this using 1
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F' := fun t x ↦ v x * Real.exp (u x + t * v x))
    (bound := fun x ↦
      δ⁻¹ * (Real.exp (u x + (t₀ + 2 * δ) * v x) + Real.exp (u x + (t₀ - 2 * δ) * v x)))
    (Metric.ball_mem_nhds t₀ hδ0)
    (hint.mono fun _ h ↦ h.aestronglyMeasurable)
    hint₀ (hv.mul hint₀.aestronglyMeasurable)
    (ae_of_all _ fun x t ht ↦ hbound x t ht) ((hint_add.add hint_sub).const_mul _)
    (ae_of_all _ fun x t _ ↦ hderiv x t)).2

end TauCeti
