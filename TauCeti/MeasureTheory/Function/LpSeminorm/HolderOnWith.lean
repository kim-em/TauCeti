/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.Topology.MetricSpace.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# Hölder functions on a ball are in every $`L^p`

Let $`G` be $`\alpha`-Hölder with constant $`K` on a ball $`B(x_0, \rho)` of a proper metric space,
with $`\alpha > 0`, and let $`\mu` be finite on compact sets. Then $`G` is continuous on the ball
and stays within $`K \rho^{\alpha}` of its value at the centre, so $`G - G x_0` is a bounded
measurable function on a set of finite measure.

## Main declarations

* {forward}`TauCeti.MeasureTheory.memLp_sub_of_holderOnWith`: $`G - G x_0` lies in every $`L^p(B)`,
  for every measurable $`B \subseteq B(x_0, \rho)`.
* {forward}`TauCeti.MeasureTheory.setIntegral_ball_norm_sub_sq_le_of_holderOnWith`:
  $`\int_{B(x_0, \rho)} \|G(x_0) - G\|^2 \le \mu(B(x_0, \rho)) (K \rho^{\alpha})^2`.
* {forward}`HolderOnWith.memLp_top`: a function Hölder with positive exponent on a bounded set $`s`
  is essentially bounded on every measurable $`t \subseteq s`, for any measure.
-/

public section

open Metric Set
open scoped ENNReal NNReal

namespace TauCeti

namespace MeasureTheory

open _root_.MeasureTheory

variable {X E : Type*} [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup E]

/-- On a measurable set {lean}`B` inside a ball $`B(x_0, \rho)` on which {lean}`G` is
{lean}`α`-Hölder with constant {lean}`K`, with $`\alpha > 0`, $`G - G x_0` is bounded by
$`K \rho^{\alpha}`, so it lies in every $`L^p(B)`. -/
theorem memLp_sub_of_holderOnWith {B : Set X} (hB : MeasurableSet B) {x₀ : X} {ρ : ℝ}
    (hBρ : B ⊆ ball x₀ ρ) {α K : ℝ≥0} (hα : 0 < α) {G : X → E}
    (hGK : HolderOnWith K α G (ball x₀ ρ)) {p : ℝ≥0∞} :
    MemLp (fun x => G x - G x₀) p (μ.restrict B) := by
  have : IsFiniteMeasure (μ.restrict B) :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hBρ))
  refine MemLp.of_bound ((((hGK.continuousOn hα).mono hBρ).aestronglyMeasurable hB).sub
    aestronglyMeasurable_const) (K * ρ ^ (α : ℝ)) ((ae_restrict_iff' hB).2 (ae_of_all _ ?_))
  intro x hx
  rw [← dist_eq_norm]
  exact hGK.dist_le_mul_rpow_of_mem_ball (hBρ hx)

/-- A function {lean}`G` that is {lean}`α`-Hölder with constant {lean}`K` on $`B(x_0, \rho)`, with
$`\alpha > 0`, stays within $`K \rho^{\alpha}` of {lean}`G x₀`, so
$`\int_{B(x_0, \rho)} \|G(x_0) - G\|^2 \le \mu(B(x_0, \rho)) (K \rho^{\alpha})^2`. -/
theorem setIntegral_ball_norm_sub_sq_le_of_holderOnWith {x₀ : X} {ρ : ℝ} {α K : ℝ≥0}
    (hα : 0 < α) {G : X → E} (hGK : HolderOnWith K α G (ball x₀ ρ)) :
    ∫ x in ball x₀ ρ, ‖G x₀ - G x‖ ^ 2 ∂μ ≤ μ.real (ball x₀ ρ) * (K * ρ ^ (α : ℝ)) ^ 2 := by
  have hGc : MemLp (fun x => G x - G x₀) 2 (μ.restrict (ball x₀ ρ)) :=
    memLp_sub_of_holderOnWith measurableSet_ball subset_rfl hα hGK
  have hGi : IntegrableOn (fun x => ‖G x - G x₀‖ ^ 2) (ball x₀ ρ) μ :=
    hGc.norm.integrable_sq
  calc _ ≤ ∫ _ in ball x₀ ρ, (K * ρ ^ (α : ℝ)) ^ 2 ∂μ :=
        setIntegral_mono_on (by simpa only [norm_sub_rev] using hGi)
          (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball fun x hx => by
            rw [norm_sub_rev, ← dist_eq_norm]
            exact pow_le_pow_left₀ dist_nonneg (hGK.dist_le_mul_rpow_of_mem_ball hx) 2
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

end MeasureTheory

end TauCeti

open MeasureTheory in
/-- A function {lean}`α`-Hölder on a bounded set {lean}`s`, with $`\alpha > 0`, is continuous and
bounded on {lean}`s`, so it is essentially bounded on every measurable $`t \subseteq s`, for any
measure {lean}`μ`. -/
theorem HolderOnWith.memLp_top {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup E] [SecondCountableTopologyEither X E]
    {μ : Measure X} {K α : ℝ≥0} {f : X → E} {s t : Set X} (hf : HolderOnWith K α f s)
    (hα : 0 < α) (hs : Bornology.IsBounded s) (ht : MeasurableSet t) (hts : t ⊆ s) :
    MemLp f ⊤ (μ.restrict t) := by
  obtain ⟨M, hM⟩ := (hf.isBounded_image hs).exists_norm_le
  exact ((hf.continuousOn hα).mono hts).memLp_top_restrict_of_bound ht M
    fun x hx => hM _ (mem_image_of_mem f (hts hx))
