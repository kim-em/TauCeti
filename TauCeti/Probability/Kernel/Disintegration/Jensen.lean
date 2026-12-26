/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import TauCeti.Probability.Kernel.Disintegration.Map
import TauCeti.Probability.Moments.CondVar
import scripts.DocRoles

set_option doc.verso true

/-!
# Jensen's inequality for a disintegrating kernel

Let $`T : X \to S` be measurable and let the kernel $`K : \operatorname{Kernel}(S, X)` disintegrate
the graph pushforward of a measure $`\mu` along $`T`, that is
$`(x \mapsto (T(x), x))_* \mu = T_* \mu \otimes_m K`. Averaging an integrable $`\varphi : X \to E`
against $`K` along $`T` gives the function $`x \mapsto \int \varphi(y) \,\partial K(T(x))`, which is
a version of the conditional expectation of $`\varphi` given $`T`
({name}`ProbabilityTheory.condExp_ae_eq_integral_of_map_prodMk_eq_compProd`). This file transfers
the basic inequalities of conditional expectation to this average, which is integrable by
{name}`ProbabilityTheory.integrable_integral_of_map_prodMk_eq_compProd`:

* for a finite $`\mu` and a convex $`L : E \to \mathbb{R}` on a finite-dimensional space with
  $`L \circ \varphi` integrable, $`L` of the average is almost everywhere at most the conditional
  expectation of $`L \circ \varphi` given $`T`, it is integrable, and its integral is at most that
  of $`L \circ \varphi` (Jensen's inequality);
* for a square-integrable real $`\varphi` under a probability measure, the variance of the average
  is at most that of $`\varphi`.

These are the inequalities behind the Rao–Blackwell theorem, where $`T` is a sufficient statistic
and $`K` its parameter-free conditional law of the observation.

## Main statements

* {forward}`ConvexOn.comp_integral_ae_le_condExp_of_map_prodMk_eq_compProd`
* {forward}`ConvexOn.integrable_comp_integral_of_map_prodMk_eq_compProd`
* {forward}`ConvexOn.integral_comp_integral_le_of_map_prodMk_eq_compProd`
* {forward}`ProbabilityTheory.variance_integral_le_of_map_prodMk_eq_compProd`

The proofs combine {name}`ProbabilityTheory.condExp_ae_eq_integral_of_map_prodMk_eq_compProd` with
Mathlib's conditional Jensen inequality {name}`ConvexOn.map_condExp_le_of_finiteDimensional`, and
with {name}`ProbabilityTheory.variance_condExp_le` for the variance.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {X S E : Type*} [MeasurableSpace X] [MeasurableSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X} {T : X → S} {K : Kernel S X} [IsSFiniteKernel K]

/-- *Jensen's inequality for a disintegrating kernel*, pointwise form: if $`L : E \to \mathbb{R}` is
convex on a finite-dimensional space and {lean}`φ` and $`L \circ \varphi` are integrable under a
finite measure {lean}`μ`, then {lean}`L` of the average of {lean}`φ` against a kernel disintegrating
{lean}`μ` along {lean}`T` is almost everywhere at most the conditional expectation of
$`L \circ \varphi` given {lean}`T`. This is the kernel analogue of
{name}`ConvexOn.map_condExp_le_of_finiteDimensional`. -/
theorem _root_.ConvexOn.comp_integral_ae_le_condExp_of_map_prodMk_eq_compProd
    [FiniteDimensional ℝ E] [IsFiniteMeasure μ] {L : E → ℝ} (hL : ConvexOn ℝ univ L)
    (hT : Measurable T) (h : μ.map (fun x ↦ (T x, x)) = μ.map T ⊗ₘ K) {φ : X → E}
    (hφ : Integrable φ μ) (hLφ : Integrable (fun x ↦ L (φ x)) μ) :
    ∀ᵐ x ∂μ, L (∫ y, φ y ∂K (T x)) ≤
      μ[fun x ↦ L (φ x) | MeasurableSpace.comap T inferInstance] x := by
  filter_upwards [condExp_ae_eq_integral_of_map_prodMk_eq_compProd hT h hφ,
    hL.map_condExp_le_of_finiteDimensional hT.comap_le hφ hLφ] with x hx hJ
  calc L (∫ y, φ y ∂K (T x))
    _ = L (μ[φ | MeasurableSpace.comap T inferInstance] x) := by rw [hx]
    _ ≤ _ := hJ

/-- *Jensen's inequality for a disintegrating kernel*, integrability: if $`L : E \to \mathbb{R}` is
convex on a finite-dimensional space and {lean}`φ` and $`L \circ \varphi` are integrable under a
finite measure {lean}`μ`, then so is {lean}`L` of the average of {lean}`φ` against a kernel
disintegrating {lean}`μ` along {lean}`T`. -/
theorem _root_.ConvexOn.integrable_comp_integral_of_map_prodMk_eq_compProd [FiniteDimensional ℝ E]
    [IsFiniteMeasure μ] {L : E → ℝ} (hL : ConvexOn ℝ univ L) (hT : Measurable T)
    (h : μ.map (fun x ↦ (T x, x)) = μ.map T ⊗ₘ K) {φ : X → E} (hφ : Integrable φ μ)
    (hLφ : Integrable (fun x ↦ L (φ x)) μ) :
    Integrable (fun x ↦ L (∫ y, φ y ∂K (T x))) μ := by
  have hLc : Continuous L := continuousOn_univ.mp (hL.continuousOn isOpen_univ)
  -- A continuous affine minorant `l + c ≤ L` bounds `L` of the average from below.
  obtain ⟨l, c, hlc, -⟩ := hL.exists_affine_le_of_lt (𝕜 := ℝ) (mem_univ 0)
    (sub_one_lt (L 0)) isClosed_univ (hLc.lowerSemicontinuous.lowerSemicontinuousOn univ)
  have hr := integrable_integral_of_map_prodMk_eq_compProd hT h hφ
  refine integrable_of_le_of_le (hLc.comp_aestronglyMeasurable hr.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
    (hL.comp_integral_ae_le_condExp_of_map_prodMk_eq_compProd hT h hφ hLφ)
    ((l.integrable_comp hr).add (integrable_const c)) integrable_condExp
  simpa using hlc ⟨∫ y, φ y ∂K (T x), mem_univ _⟩

/-- *Jensen's inequality for a disintegrating kernel*: if $`L : E \to \mathbb{R}` is convex on a
finite-dimensional space and {lean}`φ` and $`L \circ \varphi` are integrable under a finite measure
{lean}`μ`, then the integral of {lean}`L` of the average of {lean}`φ` against a kernel
disintegrating {lean}`μ` along {lean}`T` is at most the integral of $`L \circ \varphi`. -/
theorem _root_.ConvexOn.integral_comp_integral_le_of_map_prodMk_eq_compProd
    [FiniteDimensional ℝ E] [IsFiniteMeasure μ] {L : E → ℝ} (hL : ConvexOn ℝ univ L)
    (hT : Measurable T) (h : μ.map (fun x ↦ (T x, x)) = μ.map T ⊗ₘ K)
    {φ : X → E} (hφ : Integrable φ μ) (hLφ : Integrable (fun x ↦ L (φ x)) μ) :
    ∫ x, L (∫ y, φ y ∂K (T x)) ∂μ ≤ ∫ x, L (φ x) ∂μ := by
  rw [← integral_condExp hT.comap_le (f := fun x ↦ L (φ x))]
  exact integral_mono_ae (hL.integrable_comp_integral_of_map_prodMk_eq_compProd hT h hφ hLφ)
    integrable_condExp (hL.comp_integral_ae_le_condExp_of_map_prodMk_eq_compProd hT h hφ hLφ)

/-- Averaging a square-integrable real function against a kernel disintegrating a probability
measure {lean}`μ` along {lean}`T` does not increase its variance. -/
theorem variance_integral_le_of_map_prodMk_eq_compProd [IsProbabilityMeasure μ]
    (hT : Measurable T) (h : μ.map (fun x ↦ (T x, x)) = μ.map T ⊗ₘ K) {φ : X → ℝ}
    (hφ : MemLp φ 2 μ) :
    Var[fun x ↦ ∫ y, φ y ∂K (T x); μ] ≤ Var[φ; μ] := by
  rw [← variance_congr
    (condExp_ae_eq_integral_of_map_prodMk_eq_compProd hT h (hφ.integrable one_le_two))]
  exact variance_condExp_le hφ

end ProbabilityTheory
