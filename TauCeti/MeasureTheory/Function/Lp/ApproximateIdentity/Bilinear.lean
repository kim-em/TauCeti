/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.Holder
import TauCeti.MeasureTheory.Function.Lp.Restriction
import scripts.DocRoles

set_option doc.verso true

/-!
# Bilinear pairings with local mollifications

Let $`t \subseteq s` be subsets of a finite-dimensional real normed space with an additive Haar
measure, with $`s` null-measurable and $`t` measurable of finite measure. Let $`c \in L^q(s)` with
$`q < \infty`, extend $`c` by zero outside $`s`, and mollify it with normalized bumps $`\rho_i`
whose supports shrink to $`0`. For a continuous bilinear map $`B` and $`a \in L^p(s)` with
$`1 / p + 1 / q = 1`, the pairings $`B(a(x), (\rho_i \star c)(x))` converge to $`B(a(x), c(x))` in
$`L^1(t)`: this is {name}`TauCeti.tendsto_setLIntegral_enorm_bilin_sub` applied to the $`L^q`
approximate identity {name}`TauCeti.tendsto_normedBumpLp`.

## Main declarations

* {forward}`TauCeti.tendsto_setLIntegral_enorm_bilin_normed_convolution_indicator_sub`: the
  convergence.
* {forward}`ContinuousLinearMap.aemeasurable_enorm_bilin_normed_convolution_indicator_sub`: the
  integrands are almost-everywhere measurable with respect to $`\mu|_t`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped Convolution ENNReal Topology

variable {E F G K : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K]
  {mu : Measure E} [mu.IsAddHaarMeasure] {p q : ℝ≥0∞} {s t : Set E}

namespace TauCeti

/-- *Bilinear pairings with local mollifications converge in $`L^1`.* Let $`t \subseteq s`, with
{lean}`s` null-measurable and {lean}`t` measurable of finite measure, let $`a \in L^p(s)` and
$`c \in L^q(s)` with $`1 / p + 1 / q = 1` and $`q < \infty`, and let $`\rho_i` be normalized bumps
whose supports shrink to $`0`. Then $`B(a(x), (\rho_i \star c)(x)) \to B(a(x), c(x))` in $`L^1(t)`,
where {lean}`c` is extended by zero outside {lean}`s` before it is mollified. -/
theorem tendsto_setLIntegral_enorm_bilin_normed_convolution_indicator_sub [CompleteSpace G]
    [ENNReal.HolderTriple p q 1] (hq : q ≠ ∞) (B : F →L[ℝ] G →L[ℝ] K)
    (hs : NullMeasurableSet s mu) (ht : MeasurableSet t) (htfin : mu t < ∞) (hts : t ⊆ s)
    {I : Type*} {l : Filter I} {φ : I → ContDiffBump (0 : E)}
    (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0)) {a : E → F} {c : E → G}
    (ha : MemLp a p (mu.restrict s)) (hc : MemLp c q (mu.restrict s)) :
    Tendsto (fun i ↦ ∫⁻ x in t, ‖B (a x) (((φ i).normed mu ⋆[lsmul ℝ ℝ, mu] s.indicator c) x) -
      B (a x) (c x)‖ₑ ∂mu) l (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hA := (memLp_indicator_iff_restrict hs).2 ha
  have hC := (memLp_indicator_iff_restrict hs).2 hc
  -- Hölder's inequality with the first factor held fixed, then `s.indicator a = a` on `t`.
  refine (tendsto_setLIntegral_enorm_bilin_sub (r := 1) B htfin tendsto_const_nhds
    (tendsto_normedBumpLp hq hφ (hC.toLp _)) (fun _ ↦ hA.coeFn_toLp)
    (hA.coeFn_toLp_indicator_restrict ht hts) (fun i ↦ normedBumpLp_ae_eq_convolution hq (φ i) hC)
    (hC.coeFn_toLp_indicator_restrict ht hts)).congr fun i ↦
      setLIntegral_congr_fun ht fun x hx ↦ by rw [indicator_of_mem (hts hx)]

end TauCeti

namespace ContinuousLinearMap

/-- The integrands in
{name}`TauCeti.tendsto_setLIntegral_enorm_bilin_normed_convolution_indicator_sub` are
almost-everywhere measurable with respect to {lean}`mu.restrict t`, for $`t \subseteq s` with
{lean}`s` null-measurable, {lean}`a` almost-everywhere strongly measurable with respect to
{lean}`mu.restrict t`, $`c \in L^q(s)` with $`1 \le q`, and any normalized bump. -/
theorem aemeasurable_enorm_bilin_normed_convolution_indicator_sub [Fact (1 ≤ q)]
    (B : F →L[ℝ] G →L[ℝ] K) (hs : NullMeasurableSet s mu) (hts : t ⊆ s) {a : E → F} {c : E → G}
    (ha : AEStronglyMeasurable a (mu.restrict t)) (hc : MemLp c q (mu.restrict s))
    (φ : ContDiffBump (0 : E)) :
    AEMeasurable (fun x ↦ ‖B (a x) ((φ.normed mu ⋆[lsmul ℝ ℝ, mu] s.indicator c) x) -
      B (a x) (c x)‖ₑ) (mu.restrict t) := by
  have hcl := ((memLp_indicator_iff_restrict hs).2 hc).locallyIntegrable (Fact.out : 1 ≤ q)
  exact ((B.aestronglyMeasurable_comp₂ ha
    ((φ.hasCompactSupport_normed (μ := mu)).continuous_convolution_left _
      φ.continuous_normed hcl).aestronglyMeasurable).sub
    (B.aestronglyMeasurable_comp₂ ha
      (hc.aestronglyMeasurable.mono_measure (Measure.restrict_mono hts le_rfl)))).eNorm

end ContinuousLinearMap
