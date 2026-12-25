/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Boundary
public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.Basic
public import TauCeti.NumericalAnalysis.BoundaryElement.BoundaryDensity
public import TauCeti.NumericalAnalysis.BoundaryElement.LayerPotential
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Growth
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.Topology.ContinuousOn.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# Layer potentials on a $`C^2` boundary

Let $`\Omega \subseteq \mathbb{R} \times E` be a $`C^2` domain with compact boundary
$`\Gamma = \partial\Omega`, in the plane or in space ($`\dim E = 1` or $`2`), with surface measure
$`\sigma` = {name}`TauCeti.boundaryMeasure` $`\Omega` and outer unit normal $`\nu` =
{name}`Set.outerUnitNormal` $`\Omega`. For a continuous density $`\varphi` on $`\Gamma`, extended by
$`0` off the boundary ($`\operatorname{extendBoundary}(\varphi)`), the single- and double-layer
potentials $`S \varphi` and $`D \varphi` are harmonic off the boundary, and $`S \varphi` is
continuous on the whole space (Kress, Definition 6.14 and the remark after it, and Theorem 6.15).

We apply {name}`TauCeti.harmonicOnNhd_singleLayerPotential`,
{name}`TauCeti.harmonicOnNhd_doubleLayerPotential` and
{name}`TauCeti.continuous_singleLayerPotential` to the surface measure carried by the compact
boundary. A $`C^2` domain is a Lipschitz domain, so small balls centred on the boundary carry
surface measure at most $`C r^{d - 1}`, $`d = \dim \mathbb{R} \times E`
({name}`Set.IsLipschitzDomainWith.exists_boundaryMeasure_closedBall_le`). This exponent exceeds
$`d - 2`, as the continuity of $`S \varphi` requires, and makes $`\sigma` finite. The extended
density is bounded and continuous on $`\Gamma`, and the outer normal is a continuous unit vector
field on $`\Gamma`, so $`\varphi` and $`\varphi \nu` are bounded and measurable for $`\sigma`.

## Main results

* {forward}`TauCeti.harmonicOnNhd_layerPotentials`: on a $`C^2` domain with compact boundary the
  layer potentials are harmonic off the boundary, and the single-layer potential is continuous.

## References

* R. Kress, _Linear Integral Equations_, 3rd ed., Springer, 2014: Definition 6.14 and the remark
  after it, Theorem 6.15.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric Module Set
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set (WithLp 2 (ℝ × E))}

/-- *Layer potentials on a $`C^2` boundary* in the plane and in space: for a continuous density
{lean}`φ` on the compact boundary of a $`C^2` domain $`\Omega \subseteq \mathbb{R} \times E`,
extended by $`0`, the single- and double-layer potentials against the surface measure (the latter
with the outer unit normal) are harmonic off the boundary, and the single-layer potential is
continuous on the whole space (Kress, Definition 6.14 and the remark after it, and Theorem 6.15). -/
theorem harmonicOnNhd_layerPotentials (hΩ : Ω.IsC2Domain)
    (hdim : finrank ℝ E = 1 ∨ finrank ℝ E = 2) [CompactSpace (frontier Ω)]
    (φ : C(frontier Ω, ℝ)) :
    HarmonicOnNhd (singleLayerPotential (boundaryMeasure Ω) (extendBoundary φ)) (frontier Ω)ᶜ ∧
      HarmonicOnNhd
        (doubleLayerPotential (boundaryMeasure Ω) Ω.outerUnitNormal (extendBoundary φ))
        (frontier Ω)ᶜ ∧
      Continuous (singleLayerPotential (boundaryMeasure Ω) (extendBoundary φ)) := by
  have hK : IsCompact (frontier Ω) := isCompact_iff_compactSpace.2 ‹_›
  have hσ := boundaryMeasure_compl_frontier Ω
  have hdimF : finrank ℝ (WithLp 2 (ℝ × E)) = finrank ℝ E + 1 := by
    simp [Nat.add_comm]
  have hF : finrank ℝ (WithLp 2 (ℝ × E)) = 2 ∨ finrank ℝ (WithLp 2 (ℝ × E)) = 3 := by
    omega
  obtain ⟨C, R, hR, hball⟩ :=
    (hΩ.isLipschitzDomainWith one_pos).exists_boundaryMeasure_closedBall_le hK
  have hα : (finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) - 2 < finrank ℝ E := by
    rw [hdimF]
    push_cast
    linarith
  have := hK.isFiniteMeasure_of_measure_closedBall_le hσ ENNReal.coe_ne_top hR hball
  have hmeas : MeasurableSet (frontier Ω) := isClosed_frontier.measurableSet
  -- The extended density is bounded and continuous on the boundary carrying the measure.
  have hcont : ContinuousOn (extendBoundary φ) (frontier Ω) := by
    rw [extendBoundary_def]
    exact φ.continuous.continuousOn_extend_subtypeVal 0
  have hφ : MemLp (extendBoundary φ) ∞ (boundaryMeasure Ω) := by
    rw [boundaryMeasure_def]
    exact memLp_top_of_bound (hcont.aestronglyMeasurable hmeas) ‖φ‖
        (.of_forall fun x ↦ (abs_extendBoundary_le φ x))
  have hφν : MemLp (fun y ↦ extendBoundary φ y • Ω.outerUnitNormal y) ∞ (boundaryMeasure Ω) := by
    rw [boundaryMeasure_def]
    refine memLp_top_of_bound ((hcont.smul
      hΩ.continuousOn_outerUnitNormal).aestronglyMeasurable hmeas) ‖φ‖ ?_
    refine (ae_restrict_iff' hmeas).2 (.of_forall fun x hx ↦ ?_)
    rw [norm_smul, hΩ.norm_outerUnitNormal hx, mul_one, Real.norm_eq_abs]
    exact abs_extendBoundary_le φ x
  exact ⟨harmonicOnNhd_singleLayerPotential hF hK hσ (hφ.integrable le_top),
    harmonicOnNhd_doubleLayerPotential hK hσ (hφν.integrable le_top),
    continuous_singleLayerPotential hF hK hσ hα hR hball hφ⟩

end TauCeti
