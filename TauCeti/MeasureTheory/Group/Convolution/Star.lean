/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.GroupConvolution
public import TauCeti.MeasureTheory.Function.Lp.SMulMeasure
import scripts.DocRoles

set_option doc.verso true

/-!
# Pointwise {name}`star`, modular involution, and measure rescaling for $`L^1`–$`L^p` group
convolution

This file records how the operator group convolution {name}`MeasureTheory.Lp.convolutionL` interacts
with two operations on $`L^p(G, \mu)`:

1. *Pointwise {name}`star` and the modular involution:* Because pointwise {name}`star` on
   $`\operatorname{Lp}(E, p, \mu)` is a continuous ℝ-linear involution
   ($`\operatorname{starL'}(\mathbb{R})`) commuting with left translation
   ({name}`MeasureTheory.Lp.leftTranslation_star`), pushing it through the $`L^p`-valued Bochner
   integral defining {name (full := MeasureTheory.Lp.convolutionL)}`Lp.convolutionL` gives
   $`\operatorname{star}(h \star f) = \operatorname{star}(h) \star \operatorname{star}(f)`
   ({forward}`MeasureTheory.Lp.star_convolutionL`) without any Fubini or σ-finiteness assumption.
   Combining this with {name}`MeasureTheory.Lp.modularInversion_convolutionL` shows immediately that
   the modular involution $`f \mapsto J(\operatorname{star}(f))`
   ($`x \mapsto c(x) \cdot \operatorname{star}(f(x^{-1}))`) reverses $`L^1` convolution
   ({forward}`MeasureTheory.Lp.modularInversion_star_convolutionL`).
2. *Scaling the measure and changing regular Haar normalization:* For $`1 \le p < \infty`, both
   {name}`MeasureTheory.Lp.smulMeasureₗᵢ` ($`c \cdot \mu` to $`\mu` for $`c : \mathbb{R}\ge0`,
   $`c \ne 0`) and {name}`MeasureTheory.Lp.haarMeasureCongrₗᵢ` (between any two regular left Haar
   measures $`\mu` and $`\nu`) intertwine {name}`MeasureTheory.Lp.convolutionL` equivariantly.

## Main results

* {forward}`MeasureTheory.Lp.star_convolutionL`:
  $`\operatorname{star}(h \star f) = \operatorname{star}(h) \star \operatorname{star}(f)`.
* {forward}`MeasureTheory.Lp.modularInversion_star_convolutionL`: the modular involution
  $`J \circ \operatorname{star}` reverses $`L^1` convolution,
  $`J(\operatorname{star}(h \star k)) = J(\operatorname{star}(k)) \star J(\operatorname{star}(h))`.
* {forward}`MeasureTheory.Lp.smulMeasureₗᵢ_convolutionL`,
  {forward}`MeasureTheory.Lp.castLpₗᵢ_convolutionL`,
  {forward}`MeasureTheory.Lp.haarMeasureCongrₗᵢ_convolutionL`: measure rescaling, measure-equality
  transport, and Haar normalization comparison commute with
  {name (full := MeasureTheory.Lp.convolutionL)}`Lp.convolutionL`.
-/

public section

noncomputable section

open MeasureTheory.Measure TauCeti
open scoped ENNReal NNReal

namespace MeasureTheory.Lp

/-! ### Pointwise {name}`star` and the modular involution on {name}`Lp.convolutionL` -/

section StarConvolution

variable {G E 𝕜 : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G}

/-- *Pointwise {name}`star` distributes over group convolution*:
$`\operatorname{star}(h \star f) = \operatorname{star}(h) \star \operatorname{star}(f)` for
$`h \in L^1(G, \mu; \Bbbk)` and $`f \in L^p(G, \mu; E)` ($`1 \le p < \infty`). -/
theorem star_convolutionL [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp : p ≠ ∞}
    [NontriviallyNormedField 𝕜] [StarAddMonoid 𝕜] [NormedStarGroup 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    [StarAddMonoid E] [NormedStarGroup E] [StarModule ℝ E] [StarModule 𝕜 E]
    (h : Lp 𝕜 1 μ) (f : Lp E p μ) :
    star (convolutionL μ p hp h f) = convolutionL μ p hp (star h) (star f) := by
  have hcomm := (starL' ℝ (A := Lp E p μ)).integral_comp_comm
    (μ := μ) fun y ↦ h y • leftTranslation μ p 𝕜 y f
  rw [convolutionL_apply, convolutionL_apply, ← starL'_apply (R := ℝ), ← hcomm]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_star h] with y hy
  rw [starL'_apply, star_smul, ← leftTranslation_star, hy, Pi.star_apply]

/-- *The modular involution reverses $`L^1` convolution*:
$`J(\operatorname{star}(h \star k)) = J(\operatorname{star}(k)) \star J(\operatorname{star}(h))` for
$`h, k \in L^1(G, \mu; \Bbbk)` over an {name}`RCLike` field {lean}`𝕜`, where
$`(J(\operatorname{star}(f)))(x) = c(x) \cdot \operatorname{star}(f(x^{-1}))`. -/
theorem modularInversion_star_convolutionL [LocallyCompactSpace G] [μ.IsHaarMeasure] [μ.Regular]
    [RCLike 𝕜] (h k : Lp 𝕜 1 μ) :
    modularInversion μ 1 𝕜 (star (convolutionL μ 1 ENNReal.one_ne_top h k)) =
      convolutionL μ 1 ENNReal.one_ne_top
        (modularInversion μ 1 𝕜 (star k)) (modularInversion μ 1 𝕜 (star h)) := by
  rw [star_convolutionL, modularInversion_convolutionL]

end StarConvolution

/-! ### Measure rescaling and Haar normalization comparison for convolution -/

section SMulMeasure

variable {G E 𝕜 : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
  [SMulCommClass ℝ 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp : p ≠ ∞}

/-- *Measure rescaling commutes with {name}`Lp.convolutionL`.* Rescaling the measure from
$`c \cdot \mu` to {lean}`μ` ($`c \ne 0`) intertwines
$`\operatorname{convolutionL}(c \cdot \mu, p, hp)` with $`\operatorname{convolutionL}(\mu, p, hp)`
across all exponents $`1 \le p < \infty`. -/
theorem smulMeasureₗᵢ_convolutionL {c : ℝ≥0} (hc : c ≠ 0)
    (h : Lp 𝕜 1 (c • μ)) (f : Lp E p (c • μ)) :
    smulMeasureₗᵢ μ p 𝕜 hc (convolutionL (c • μ) p hp h f) =
      convolutionL μ p hp (smulMeasureₗᵢ μ 1 𝕜 hc h) (smulMeasureₗᵢ μ p 𝕜 hc f) := by
  have heq_map : ⇑(smulMeasureₗᵢ μ p ℝ hc) = ⇑(smulMeasureₗᵢ μ p 𝕜 (E := E) hc) :=
    funext fun u ↦ Lp.ext <| (coeFn_smulMeasureₗᵢ (𝕜 := ℝ) hc u).trans
      (coeFn_smulMeasureₗᵢ (𝕜 := 𝕜) hc u).symm
  have hcomm := (smulMeasureₗᵢ (E := E) μ p ℝ hc).toContinuousLinearEquiv.integral_comp_comm
    (μ := c • μ) fun y ↦ h y • leftTranslation (c • μ) p 𝕜 y f
  rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv, heq_map] at hcomm
  rw [convolutionL_apply, ← hcomm, integral_smul_nnreal_measure, NNReal.smul_def,
    ← integral_smul, convolutionL_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_smulMeasureₗᵢ_one (𝕜 := 𝕜) hc h] with y hy
  rw [map_smul, smulMeasureₗᵢ_leftTranslation, hy, smul_assoc]

end SMulMeasure

section HaarNormalization

variable {G E 𝕜 : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ ν : Measure G} [μ.IsHaarMeasure] [μ.Regular] [ν.IsHaarMeasure] [ν.Regular]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
  [SMulCommClass ℝ 𝕜 E] {hp : p ≠ ∞}

omit [LocallyCompactSpace G] [NormedAlgebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 E] in
/-- Transporting along an equality of measures commutes with {name}`Lp.convolutionL`. -/
theorem castLpₗᵢ_convolutionL {μ' ν' : Measure G} [μ'.IsMulLeftInvariant]
    [IsLocallyFiniteMeasure μ'] [μ'.InnerRegularCompactLTTop] [ν'.IsMulLeftInvariant]
    [IsLocallyFiniteMeasure ν'] [ν'.InnerRegularCompactLTTop] (heq : μ' = ν')
    (h : Lp 𝕜 1 μ') (f : Lp E p μ') :
    castLpₗᵢ (𝕜 := 𝕜) heq (convolutionL μ' p hp h f) =
      convolutionL ν' p hp (castLpₗᵢ (𝕜 := 𝕜) heq h) (castLpₗᵢ (𝕜 := 𝕜) heq f) := by
  subst heq
  simp

/-- *Changing regular left Haar normalization commutes with {name}`Lp.convolutionL`.* For any two
regular left Haar measures {lean}`μ` and {lean}`ν` on {lean}`G` and $`1 \le p < \infty`,
{name}`Lp.haarMeasureCongrₗᵢ` intertwines $`\operatorname{convolutionL}(\mu, p, hp)` with
$`\operatorname{convolutionL}(\nu, p, hp)`. -/
theorem haarMeasureCongrₗᵢ_convolutionL (h : Lp 𝕜 1 μ) (f : Lp E p μ) :
    haarMeasureCongrₗᵢ μ ν p 𝕜 (convolutionL μ p hp h f) =
      convolutionL ν p hp (haarMeasureCongrₗᵢ μ ν 1 𝕜 h) (haarMeasureCongrₗᵢ μ ν p 𝕜 f) := by
  simp only [haarMeasureCongrₗᵢ_def, LinearIsometryEquiv.trans_apply, castLpₗᵢ_convolutionL,
    smulMeasureₗᵢ_convolutionL]

end HaarNormalization

end MeasureTheory.Lp
