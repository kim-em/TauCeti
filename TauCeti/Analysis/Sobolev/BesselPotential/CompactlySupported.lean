/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Sobolev.BesselPotential.LowerExponent
import TauCeti.Analysis.Sobolev.BesselPotential.SobolevEmbedding
import scripts.DocRoles

set_option doc.verso true

/-!
# Changing the exponent of $`H^{s,p}` for a common compact support

Let $`E` be a finite-dimensional real inner product space of dimension $`n` and $`H^{s,p}` Mathlib's
Bessel-potential spaces on $`E`. On all of $`E` the spaces $`H^{s,p}` for different exponents are
not nested, but for Schwartz functions supported in a fixed compact set $`K` every exponent controls
every other one, at a cost in the order fixed by scaling: for $`1 < p, q < \infty` and real orders
$`t \le s` with $`t + n (1 / p - 1 / q) \le s` there is a constant $`C` with

$`\|u\|_{H^{t,q}} \le C \|u\|_{H^{s,p}}`

for every Schwartz function $`u` supported in $`K`
({forward}`SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_le_of_support_subset`).

* For $`q \le p` the constraint is $`t \le s`. A Schwartz cutoff $`\chi` equal to $`1` on $`K` fixes
  $`u`, and multiplication by $`\chi` maps $`H^{t,p}` boundedly into $`H^{t,q}`
  ({name}`BesselPotentialSpace.smulLeftCLMOfLE`): this is where the compact support is used.
* For $`p < q` the constraint is $`t + \delta \le s` with $`\delta = n (1 / p - 1 / q)`, and the
  estimate is the Sobolev embedding $`H^{t + \delta, p} \subseteq H^{t, q}` for Schwartz functions
  ({name}`SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_le_of_lt`), which needs no support
  condition.

This is how estimates on the $`L^2` Sobolev scale, such as those coming from the Hilbert space
structure of $`H^s`, are transferred to the $`L^p` scale for localized functions, for instance for
the chart readings of a function on a compact manifold.

## Main results

* {forward}`SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_le_of_support_subset`: for Schwartz
  functions supported in a compact set, $`\|u\|_{H^{t,q}} \le C \|u\|_{H^{s,p}}` whenever $`t \le s`
  and $`t + n (1 / p - 1 / q) \le s`.

## References

* H. Triebel, _Theory of Function Spaces_, Birkhäuser, 1983, §2.7.1 (embeddings of the spaces
  $`H^{s,p}`) and §3.3.2 (spaces of distributions with compact support on $`\mathbb{R}^n`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- For $`q \le p`, a Schwartz cutoff $`\chi` equal to $`1` on {lean}`K` fixes every $`u` supported
in {lean}`K`, and multiplication by $`\chi` lowers the exponent from {lean}`p` to {lean}`q`. -/
private theorem exists_norm_toBesselPotentialSpaceCLM_le_of_support_subset_of_le {K : Set E}
    (hK : IsCompact K) (hp_top : p ≠ ∞) (hq : 1 < q) (hqp : q ≤ p) {s t : ℝ} (hts : t ≤ s) :
    ∃ C, ∀ u : 𝓢(E, F), Function.support u ⊆ K →
      ‖toBesselPotentialSpaceCLM t q u‖ ≤ C * ‖toBesselPotentialSpaceCLM s p u‖ := by
  obtain ⟨χ, -, -, hχ⟩ := hK.exists_schwartzMap_cutoff isOpen_univ (Set.subset_univ K)
  set L : H^{s, p}(E, F) →L[ℂ] H^{t, q}(E, F) :=
    BesselPotentialSpace.smulLeftCLMOfLE hq hp_top hqp χ ∘L BesselPotentialSpace.inclusion hts
  refine ⟨‖L‖, fun u hu ↦ ?_⟩
  have hχu : SchwartzMap.smulLeftCLM F (χ : E → ℂ) u = u := by
    ext x
    rw [smulLeftCLM_apply_apply χ.hasTemperateGrowth]
    by_cases hx : x ∈ Function.support u
    · rw [hχ.self_of_nhdsSet x (hu hx), one_smul]
    · rw [Function.notMem_support.1 hx, smul_zero]
  have hL : L (toBesselPotentialSpaceCLM s p u) = toBesselPotentialSpaceCLM t q u := by
    refine BesselPotentialSpace.ext ?_
    simp only [L, ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_smulLeftCLMOfLE,
      BesselPotentialSpace.toDistr_inclusion, toDistr_toBesselPotentialSpaceCLM]
    rw [TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq, hχu]
  rw [← hL]
  exact L.le_opNorm _

/-- *Changing the exponent of $`H^{s,p}` for a common compact support.* Let {lean}`K` be a compact
set, $`1 < p, q < \infty`, and $`t \le s` real orders with $`t + n (1 / p - 1 / q) \le s`, where
$`n` is the dimension of {lean}`E`. There is a constant $`C` such that every Schwartz function $`u`
supported in {lean}`K` satisfies $`\|u\|_{H^{t,q}} \le C \|u\|_{H^{s,p}}`. For $`q \le p` the
condition is $`t \le s`; for $`p < q` it is the Sobolev embedding condition $`t + \delta \le s`,
$`\delta = n (1 / p - 1 / q)`. -/
theorem exists_norm_toBesselPotentialSpaceCLM_le_of_support_subset {K : Set E} (hK : IsCompact K)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hq : 1 < q) (hq_top : q ≠ ∞) {s t : ℝ} (hts : t ≤ s)
    (hδ : t + Module.finrank ℝ E * (p.toReal⁻¹ - q.toReal⁻¹) ≤ s) :
    ∃ C, ∀ u : 𝓢(E, F), Function.support u ⊆ K →
      ‖toBesselPotentialSpaceCLM t q u‖ ≤ C * ‖toBesselPotentialSpaceCLM s p u‖ := by
  rcases le_or_gt q p with hqp | hpq
  · exact exists_norm_toBesselPotentialSpaceCLM_le_of_support_subset_of_le hK hp_top hq hqp hts
  · obtain ⟨C, hC⟩ :=
      exists_norm_toBesselPotentialSpaceCLM_le_of_lt (F := F) hp hp_top hq_top hpq hδ
    exact ⟨C, fun u _ ↦ hC u⟩

end SchwartzMap
