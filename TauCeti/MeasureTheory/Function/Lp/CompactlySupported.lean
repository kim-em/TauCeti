/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import scripts.DocRoles

set_option doc.verso true

/-!
# Realizing compactly supported continuous functions in $`L^p`

Every compactly supported continuous function $`f : C_c(X, E)` belongs to
$`\mathcal{L}^p(X, \mu; E)` whenever the measure $`\mu` is finite on compact sets
({name (full := MeasureTheory.IsFiniteMeasureOnCompacts)}`IsFiniteMeasureOnCompacts`) and open
sets are measurable ({name}`OpensMeasurableSpace` on $`X`). This file packages the resulting
canonical $`\Bbbk`-linear map {forward}`CompactlySupportedContinuousMap.toLp`,
$`\operatorname{toLp}(p, \mu, \Bbbk) : C_c(X, E) \to \operatorname{Lp}(E, p, \mu)`, together with
its almost-everywhere representative, $`L^p` norm formula, and injectivity when $`\mu` is
{name (full := MeasureTheory.Measure.IsOpenPosMeasure)}`IsOpenPosMeasure`.

None of these basic constructions require local compactness, $`R_1` separation, regularity, or
Urysohn's lemma; density of the range in $`\operatorname{Lp}(E, p, \mu)` for $`p < \infty` on
locally compact $`R_1` spaces is proved separately in
{module -checked}`TauCeti.MeasureTheory.Function.Lp.LocallyCompact`.

## Main definitions

* {forward}`CompactlySupportedContinuousMap.toLp`: realize a compactly supported continuous function
  in $`C_c(X, E)` as an $`L^p` class.

## Main results

* {forward}`CompactlySupportedContinuousMap.memLp`: every $`f : C_c(X, E)` belongs to
  $`\operatorname{MemLp}(f, p, \mu)`.
* {forward}`CompactlySupportedContinuousMap.coeFn_toLp`: $`\operatorname{toLp}(p, \mu, \Bbbk, f)` is
  represented a.e. by $`f`.
* {forward}`CompactlySupportedContinuousMap.norm_toLp`:
  $`\|\operatorname{toLp}(p, \mu, \Bbbk, f)\| = \operatorname{ENNReal.toReal}(\operatorname{eLpNorm}(f, p, \mu))`.
* {forward}`CompactlySupportedContinuousMap.toLp_injective` and
  {forward}`CompactlySupportedContinuousMap.toLp_inj`:
  {forward (full := CompactlySupportedContinuousMap.toLp)}`toLp` is injective when $`\mu` gives
  positive measure to every nonempty open set.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal CompactlySupported

namespace CompactlySupportedContinuousMap

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [NormedAddCommGroup E]

/-- Every compactly supported continuous function belongs to $`\mathcal{L}^p` for a measure that is
finite on compact sets. -/
theorem memLp [OpensMeasurableSpace X] (f : C_c(X, E)) (p : ℝ≥0∞) (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] : MemLp f p μ :=
  f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport

/-- Realize a compactly supported continuous function as an $`L^p` class. -/
def toLp [OpensMeasurableSpace X] (p : ℝ≥0∞) (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] :
    C_c(X, E) →ₗ[𝕜] Lp E p μ where
  toFun f := (f.memLp p μ).toLp f
  map_add' f g := by
    simpa only [coe_add] using MemLp.toLp_add (f.memLp p μ) (g.memLp p μ)
  map_smul' c f := by
    simpa only [coe_smul, RingHom.id_apply] using MemLp.toLp_const_smul c (f.memLp p μ)

/-- {lean}`toLp p μ 𝕜 f` is the $`L^p` class {lean}`(f.memLp p μ).toLp f`. -/
theorem toLp_apply [OpensMeasurableSpace X] {p : ℝ≥0∞} {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (f : C_c(X, E)) :
    toLp p μ 𝕜 f = (f.memLp p μ).toLp f :=
  (rfl)

/-- The $`L^p` class of a compactly supported continuous function is represented by that function.
-/
theorem coeFn_toLp [OpensMeasurableSpace X] {p : ℝ≥0∞} {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (f : C_c(X, E)) :
    toLp p μ 𝕜 f =ᵐ[μ] f :=
  (f.memLp p μ).coeFn_toLp

/-- The $`L^p` norm of {lean}`toLp p μ 𝕜 f` is the $`\mathcal{L}^p` seminorm of {lean}`f`. -/
@[simp]
theorem norm_toLp [OpensMeasurableSpace X] {p : ℝ≥0∞} {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (f : C_c(X, E)) :
    ‖toLp p μ 𝕜 f‖ = ENNReal.toReal (eLpNorm f p μ) :=
  Lp.norm_toLp f (f.memLp p μ)

/-- For a measure giving positive mass to nonempty open sets, {name}`toLp` is injective on
$`C_c(X, E)`. -/
theorem toLp_injective [OpensMeasurableSpace X] (p : ℝ≥0∞) (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] :
    Function.Injective (toLp (X := X) (E := E) p μ 𝕜) := by
  intro f g hfg
  apply DFunLike.coe_injective
  exact Measure.eq_of_ae_eq
    ((coeFn_toLp 𝕜 f).symm.trans ((Lp.ext_iff.1 hfg).trans (coeFn_toLp 𝕜 g)))
    f.continuous g.continuous

@[simp]
theorem toLp_inj [OpensMeasurableSpace X] {p : ℝ≥0∞} {μ : Measure X}
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] {f g : C_c(X, E)} :
    toLp p μ 𝕜 f = toLp p μ 𝕜 g ↔ f = g :=
  (toLp_injective p μ 𝕜).eq_iff

end CompactlySupportedContinuousMap
