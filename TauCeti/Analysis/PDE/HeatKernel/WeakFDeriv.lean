/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.PDE.HeatKernel.TemperedDistribution
public import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import scripts.DocRoles

set_option doc.verso true

/-!
# The heat semigroup commutes with weak derivatives

Let $`E` be a finite-dimensional real inner product space with Lebesgue measure, let $`G` be a real
Hilbert space and let $`1 \le p < \infty`. If $`f \in L^p(E; G)` has the weak derivative
$`D \in L^p` on the whole space, then for every $`t \ge 0` the heat flow $`e^{t\Delta} f` has the
weak derivative $`e^{t\Delta} D` ({forward}`TauCeti.HasWeakFDerivOn.heatSemigroup`), and similarly
for a single direction ({forward}`TauCeti.HasWeakLineDerivOn.heatSemigroup`). In particular, for
$`t > 0` the gradient of $`e^{t\Delta} f` is not only some $`L^p` field, as
{name (scope := "TauCeti.Analysis.PDE.HeatKernel.GradientEnergy")}`TauCeti.exists_hasWeakFDerivOn_heatSemigroup`
says, but the heat flow of the gradient of $`f`.

## The argument

The heat kernel is not compactly supported, so the statement does not follow from the mollification
lemmas. On tempered distributions the heat semigroup is the Fourier multiplier with symbol
$`\exp(-4\pi^2 t \|\xi\|^2)`, and Fourier multipliers of temperate growth commute with directional
derivatives ({name}`TemperedDistribution.lineDerivOp_fourierMultiplierCLM`). Weak derivatives of
$`L^p` functions on the whole space are derivatives of tempered distributions
({name}`TauCeti.HasWeakLineDerivOn.lineDerivOp_toTemperedDistribution_eq` and its converse).
Tempered distributions take values in complex spaces, so the real field $`f` is first embedded into
the complexification of $`G`, which commutes with the heat semigroup, and the real part is taken at
the end.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TemperedDistribution
open scoped ENNReal NNReal LineDeriv

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [CompleteSpace G]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *The heat flow of a weak directional derivative.* If $`f \in L^p(E; G)`, $`1 \le p < \infty`,
has the weak derivative $`d \in L^p` in the direction {lean}`v` on the whole space, then
$`e^{t\Delta} f` has the weak derivative $`e^{t\Delta} d` in the direction {lean}`v`. -/
theorem HasWeakLineDerivOn.heatSemigroup (hp : p ≠ ∞) {f d : Lp G p (volume : Measure E)}
    {v : E} (h : HasWeakLineDerivOn volume ⊤ f d v) (t : ℝ≥0) :
    HasWeakLineDerivOn volume ⊤ (TauCeti.heatSemigroup hp t f)
      (TauCeti.heatSemigroup hp t d) v := by
  set L : G →L[ℝ] WithLp 2 (Complexification G) :=
    (WithLp.complexificationOfRealₗᵢ G).toContinuousLinearMap with hL
  have hc (g : Lp G p (volume : Measure E)) :
      L.compLp (TauCeti.heatSemigroup hp t g) = TauCeti.heatSemigroup hp t (L.compLp g) := by
    exact compLpL_heatSemigroup hp t L g
  -- The complexified derivative equation, as tempered distributions.
  have h₁ : ∂_{v} (Lp.toTemperedDistribution (L.compLp f)) =
      Lp.toTemperedDistribution (L.compLp d) :=
    HasWeakLineDerivOn.lineDerivOp_toTemperedDistribution_eq
      (((h.clm_comp L).congr_ae (ae_restrict_of_ae (L.coeFn_compLp' f).symm)).congr_ae_deriv
        (ae_restrict_of_ae (L.coeFn_compLp' d).symm))
  -- The heat semigroup is a Fourier multiplier, so it commutes with `∂_{v}`.
  have h₂ : ∂_{v} (Lp.toTemperedDistribution (L.compLp (TauCeti.heatSemigroup hp t f))) =
      Lp.toTemperedDistribution (L.compLp (TauCeti.heatSemigroup hp t d)) := by
    rw [hc, hc, ← heatSemigroup_toTemperedDistribution hp,
      ← heatSemigroup_toTemperedDistribution hp,
      ← h₁, heatSemigroup_eq_fourierMultiplierCLM,
      lineDerivOp_fourierMultiplierCLM (hasTemperateGrowth_heatSymbol t)]
  -- Back to real fields through the real part.
  have h₃ := (hasWeakLineDerivOn_of_lineDerivOp_toTemperedDistribution_eq h₂).clm_comp
    (WithLp.complexificationReCLM G)
  refine (h₃.congr_ae (ae_restrict_of_ae ?_)).congr_ae_deriv (ae_restrict_of_ae ?_)
  · filter_upwards [L.coeFn_compLp' (TauCeti.heatSemigroup hp t f)] with x hx
    rw [hx, hL, LinearIsometry.coe_toContinuousLinearMap,
      WithLp.complexificationReCLM_complexificationOfRealₗᵢ]
  · filter_upwards [L.coeFn_compLp' (TauCeti.heatSemigroup hp t d)] with x hx
    rw [hx, hL, LinearIsometry.coe_toContinuousLinearMap,
      WithLp.complexificationReCLM_complexificationOfRealₗᵢ]

/-- *The heat flow of a weak gradient.* If $`f \in L^p(E; G)`, $`1 \le p < \infty`, has the weak
derivative $`D \in L^p(E; \cdot)` with values in the continuous $`\mathbb{R}`-linear maps from $`E`
to $`G` on the whole space, then for every $`t \ge 0` the heat flow $`e^{t\Delta} f` has the weak
derivative $`e^{t\Delta} D`. -/
theorem HasWeakFDerivOn.heatSemigroup (hp : p ≠ ∞) {f : Lp G p (volume : Measure E)}
    {D : Lp (E →L[ℝ] G) p (volume : Measure E)} (h : HasWeakFDerivOn volume ⊤ f D) (t : ℝ≥0) :
    HasWeakFDerivOn volume ⊤ (TauCeti.heatSemigroup hp t f) (TauCeti.heatSemigroup hp t D) := by
  refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
  set A : (E →L[ℝ] G) →L[ℝ] G := ContinuousLinearMap.apply ℝ G v
  have hv : HasWeakLineDerivOn volume ⊤ f (A.compLp D) v :=
    (h.hasWeakLineDerivOn v).congr_ae_deriv (ae_restrict_of_ae (A.coeFn_compLp' D).symm)
  have hS : TauCeti.heatSemigroup hp t (A.compLp D) = A.compLp (TauCeti.heatSemigroup hp t D) := by
    exact (compLpL_heatSemigroup hp t A D).symm
  refine (hv.heatSemigroup hp t).congr_ae_deriv (ae_restrict_of_ae ?_)
  rw [hS]
  filter_upwards [A.coeFn_compLp' (TauCeti.heatSemigroup hp t D)] with x hx
  rw [hx, ContinuousLinearMap.apply_apply]

end TauCeti
