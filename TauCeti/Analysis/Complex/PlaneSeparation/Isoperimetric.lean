/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.PlaneSeparation.Area
public import TauCeti.Analysis.Fourier.IsoperimetricTrace
public import TauCeti.Analysis.Green.Examples.CurveArea.Jordan
public import TauCeti.MeasureTheory.Function.AreaFormula.Circle
public import TauCeti.Topology.JordanCurve.Length
import scripts.DocRoles

set_option doc.verso true

/-!
# The isoperimetric inequality for planar Jordan curves

Let $`C \subseteq \mathbb{C}` be a Jordan curve, with inside $`\Omega` =
{forward_lean (ns := TauCeti)}`filledHull C \ C`, area $`A = \operatorname{volume}(\Omega)` and
length $`L = \mu^{\mathrm{HE}}_{1}(C)`, its one-dimensional Euclidean Hausdorff measure. The
classical *isoperimetric inequality* is

$`4\pi A \le L^2`,

with equality exactly when $`C` is a circle of positive radius. In extended nonnegative reals both
statements hold for every Jordan curve
({forward}`TauCeti.IsJordanCurve.ofReal_four_pi_mul_volume_filledHull_sdiff_le` and
{forward}`TauCeti.IsJordanCurve.ofReal_four_pi_mul_volume_filledHull_sdiff_eq_iff`). A
non-rectifiable Jordan curve has $`L = \infty` while its inside has finite area, so the inequality
is strict for it. The real forms assume rectifiability, $`L < \infty`
({forward}`TauCeti.IsJordanCurve.four_pi_mul_volume_real_filledHull_sdiff_le` and
{forward}`TauCeti.IsJordanCurve.four_pi_mul_volume_real_filledHull_sdiff_eq_iff`). The equality case
is literal equality of $`C` with a circle, not equality up to null sets.

The same statements hold for a parametrized curve: a continuous
$`\gamma : \mathbb{R} \to \mathbb{C}` on $`[a, b]`, $`a < b`, with $`\gamma a = \gamma b`, injective
on $`[a, b)` and of bounded variation on $`[a, b]`, whose trace
{forward_lean (ns := TauCeti)}`(γ : ℝ → ℂ) '' Set.Icc a b` replaces $`C` and whose total variation
{forward_lean (ns := TauCeti)}`eVariationOn (γ : ℝ → ℂ) (Set.Icc a b)` replaces $`L`
({forward}`BoundedVariationOn.four_pi_mul_volume_real_filledHull_sdiff_le` and
{forward}`BoundedVariationOn.four_pi_mul_volume_real_filledHull_sdiff_eq_iff`). The parametrization
need not be absolutely continuous, Lipschitz or differentiable. The two formulations agree:
rectifiable Jordan curves are exactly the traces of such curves
({name}`TauCeti.isJordanCurve_and_hausdorffMeasure_lt_top_iff`), and the total variation of such a
curve is the length of its trace
({name}`ContinuousOn.eVariationOn_eq_euclideanHausdorffMeasure_image`).

The area of the inside is the absolute value of the geometric signed area of the curve
({name}`BoundedVariationOn.abs_rectifiableSignedArea_eq_volume_real`, from the Jordan index
theorem). So the inequality is the length–signed-area inequality
{name}`TauCeti.four_pi_mul_abs_rectifiableSignedArea_le`, and the equality case is the
circular-trace theorem for that inequality,
{name}`BoundedVariationOn.exists_image_eq_sphere_of_isoperimetric_eq`.

For a simple closed absolutely continuous curve with square-integrable derivative $`\gamma'`, the
same inside satisfies the area–energy form $`4\pi A \le (b - a) \int_a^b \|\gamma'\|^2`, with
equality exactly for a circle traversed once at constant angular speed
({forward}`AbsolutelyContinuousOnInterval.four_pi_mul_volume_real_filledHull_sdiff_le` and
{forward}`AbsolutelyContinuousOnInterval.four_pi_mul_volume_real_filledHull_sdiff_eq_iff`). For an
arclength parametrization the energy term is $`L^2`, which recovers the inequality above.

## Main results

* {forward}`AbsolutelyContinuousOnInterval.four_pi_mul_volume_real_filledHull_sdiff_le` and
  {forward}`AbsolutelyContinuousOnInterval.four_pi_mul_volume_real_filledHull_sdiff_eq_iff`: the
  area–energy inequality and its equality case for the inside of a simple closed absolutely
  continuous curve.
* {forward}`BoundedVariationOn.four_pi_mul_volume_real_filledHull_sdiff_le` and
  {forward}`BoundedVariationOn.four_pi_mul_volume_real_filledHull_sdiff_eq_iff`: the inequality and
  its equality case for a parametrized rectifiable simple closed curve.
* {forward}`TauCeti.IsJordanCurve.four_pi_mul_volume_real_filledHull_sdiff_le` and
  {forward}`TauCeti.IsJordanCurve.four_pi_mul_volume_real_filledHull_sdiff_eq_iff`: the same for a
  rectifiable Jordan curve.
* {forward}`TauCeti.IsJordanCurve.ofReal_four_pi_mul_volume_filledHull_sdiff_le` and
  {forward}`TauCeti.IsJordanCurve.ofReal_four_pi_mul_volume_filledHull_sdiff_eq_iff`: the same in
  $`\mathbb{R}\ge0\infty` for every Jordan curve.

## References

* A. Hurwitz, _Sur quelques applications géométriques des séries de Fourier_, Ann. Sci. École
  Norm. Sup. (3) *19* (1902), 357–408, for the Fourier-series proof of the inequality.
* R. Osserman, _The isoperimetric inequality_, Bull. Amer. Math. Soc. *84* (1978), 1182–1238,
  for the statement for rectifiable Jordan curves and its equality case.
-/

public section

open Complex MeasureTheory Metric Set
open scoped ENNReal Real

namespace AbsolutelyContinuousOnInterval

variable {γ γ' : ℝ → ℂ} {a b : ℝ}

/-- *The area–energy form of the isoperimetric inequality for a simple closed curve.* For a simple
closed absolutely continuous curve on $`[a, b]` ($`a < b`) with square-integrable derivative
{lean}`γ'`, the Lebesgue area $`A` of the inside of its trace satisfies
$`4\pi A \le (b - a) \int_a^b \|\gamma'\|^2`. For a curve parametrized proportionally to arclength
the right side is the square of its length. -/
theorem four_pi_mul_volume_real_filledHull_sdiff_le (hab : a < b)
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hγ' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt γ (γ' t) t) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hL2 : MemLp γ' 2 (volume.restrict (Ioc a b))) :
    4 * π * volume.real (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) ≤
      (b - a) * ∫ t in a..b, ‖γ' t‖ ^ 2 := by
  rw [← hγ.abs_signedArea_eq_volume_real hab hclosed hinj]
  exact TauCeti.four_pi_mul_abs_signedArea_le hab hγ hγ' hclosed hL2

/-- *Equality in the area–energy form of the isoperimetric inequality for a simple closed curve.*
For a simple closed absolutely continuous curve on $`[a, b]` ($`a < b`) with square-integrable
derivative {lean}`γ'`, the Lebesgue area $`A` of the inside of its trace satisfies
$`4\pi A = (b - a) \int_a^b \|\gamma'\|^2` exactly when the curve traverses a circle once at
constant angular speed, in either orientation. -/
theorem four_pi_mul_volume_real_filledHull_sdiff_eq_iff (hab : a < b)
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hγ' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt γ (γ' t) t) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hL2 : MemLp γ' 2 (volume.restrict (Ioc a b))) :
    4 * π * volume.real (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) =
        (b - a) * ∫ t in a..b, ‖γ' t‖ ^ 2 ↔
      ∃ c w : ℂ, (∀ t ∈ Icc a b, γ t = c + w * exp (2 * π * I * t / (b - a))) ∨
        ∀ t ∈ Icc a b, γ t = c + w * exp (-(2 * π * I * t / (b - a))) := by
  rw [← hγ.abs_signedArea_eq_volume_real hab hclosed hinj, eq_comm]
  exact TauCeti.mul_integral_norm_sq_eq_four_pi_mul_abs_signedArea_iff hab hγ hγ' hclosed hL2

end AbsolutelyContinuousOnInterval

namespace BoundedVariationOn

variable {γ : ℝ → ℂ} {a b : ℝ}

/-- *The isoperimetric inequality for a rectifiable simple closed curve.* For a continuous simple
closed curve of bounded variation on $`[a, b]` ($`a < b`), with length $`L` its total variation, the
Lebesgue area $`A` of the inside of its trace satisfies $`4\pi A \le L^2`. The curve need not be
absolutely continuous. -/
theorem four_pi_mul_volume_real_filledHull_sdiff_le (hab : a < b)
    (hγ : BoundedVariationOn γ (Icc a b)) (hcont : ContinuousOn γ (Icc a b))
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b)) :
    4 * π * volume.real (TauCeti.filledHull (γ '' Icc a b) \ (γ '' Icc a b)) ≤
      (eVariationOn γ (Icc a b)).toReal ^ 2 := by
  rw [← hγ.abs_rectifiableSignedArea_eq_volume_real hab hcont hclosed hinj]
  exact TauCeti.four_pi_mul_abs_rectifiableSignedArea_le hcont hclosed

/-- *Equality in the isoperimetric inequality for a rectifiable simple closed curve.* For a
continuous simple closed curve of bounded variation on $`[a, b]` ($`a < b`), with length $`L` its
total variation, the Lebesgue area $`A` of the inside of its trace satisfies $`4\pi A = L^2` exactly
when the trace is a circle of positive radius. -/
theorem four_pi_mul_volume_real_filledHull_sdiff_eq_iff (hab : a < b)
    (hγ : BoundedVariationOn γ (Icc a b)) (hcont : ContinuousOn γ (Icc a b))
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b)) :
    4 * π * volume.real (TauCeti.filledHull (γ '' Icc a b) \ (γ '' Icc a b)) =
        (eVariationOn γ (Icc a b)).toReal ^ 2 ↔
      ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ γ '' Icc a b = sphere c r := by
  rw [← hγ.abs_rectifiableSignedArea_eq_volume_real hab hcont hclosed hinj, eq_comm]
  exact eVariationOn_toReal_sq_eq_four_pi_mul_abs_rectifiableSignedArea_iff_exists_image_eq_sphere
    hγ hcont hclosed hinj hab

end BoundedVariationOn

namespace TauCeti

variable {C : Set ℂ}

/-- *The isoperimetric inequality for a rectifiable Jordan curve.* For a Jordan curve
$`C \subseteq \mathbb{C}` of finite length $`L = \mu^{\mathrm{HE}}_{1}(C)`, the Lebesgue area $`A`
of its inside {lean}`filledHull C \ C` satisfies $`4\pi A \le L^2`. -/
theorem IsJordanCurve.four_pi_mul_volume_real_filledHull_sdiff_le (hC : IsJordanCurve C)
    (hfin : μHE[1] C ≠ ∞) :
    4 * π * volume.real (filledHull C \ C) ≤ (μHE[1] C).toReal ^ 2 := by
  rw [Measure.euclideanHausdorffMeasure_one] at hfin ⊢
  obtain ⟨γ, hcont, hclosed, hinj, hγ, rfl⟩ :=
    (isJordanCurve_and_hausdorffMeasure_lt_top_iff zero_lt_one).1 ⟨hC, hfin.lt_top⟩
  rw [← hcont.eVariationOn_eq_hausdorffMeasure_image (hinj.mono Ioo_subset_Ico_self)]
  exact hγ.four_pi_mul_volume_real_filledHull_sdiff_le zero_lt_one hcont hclosed hinj

/-- *The isoperimetric inequality for a Jordan curve.* For every Jordan curve
$`C \subseteq \mathbb{C}`, with length $`L = \mu^{\mathrm{HE}}_{1}(C)` and the Lebesgue area $`A` of
its inside {lean}`filledHull C \ C`, the inequality $`4\pi A \le L^2` holds in
$`\mathbb{R}\ge0\infty`. No rectifiability is assumed: if $`L = \infty` the inequality is immediate.
-/
theorem IsJordanCurve.ofReal_four_pi_mul_volume_filledHull_sdiff_le (hC : IsJordanCurve C) :
    ENNReal.ofReal (4 * π) * volume (filledHull C \ C) ≤ μHE[1] C ^ 2 := by
  by_cases hfin : μHE[1] C = ∞
  · simp [hfin]
  have hA := hC.measure_filledHull_sdiff_lt_top
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_pow, ← measureReal_def]
  exact hC.four_pi_mul_volume_real_filledHull_sdiff_le hfin

/-- *Equality in the isoperimetric inequality for a rectifiable Jordan curve.* For a Jordan curve
$`C \subseteq \mathbb{C}` of finite length $`L = \mu^{\mathrm{HE}}_{1}(C)`, the Lebesgue area $`A`
of its inside {lean}`filledHull C \ C` satisfies $`4\pi A = L^2` exactly when {lean}`C` is a circle
of positive radius. -/
theorem IsJordanCurve.four_pi_mul_volume_real_filledHull_sdiff_eq_iff (hC : IsJordanCurve C)
    (hfin : μHE[1] C ≠ ∞) :
    4 * π * volume.real (filledHull C \ C) = (μHE[1] C).toReal ^ 2 ↔
      ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ C = sphere c r := by
  rw [Measure.euclideanHausdorffMeasure_one] at hfin ⊢
  obtain ⟨γ, hcont, hclosed, hinj, hγ, rfl⟩ :=
    (isJordanCurve_and_hausdorffMeasure_lt_top_iff zero_lt_one).1 ⟨hC, hfin.lt_top⟩
  rw [← hcont.eVariationOn_eq_hausdorffMeasure_image (hinj.mono Ioo_subset_Ico_self)]
  exact hγ.four_pi_mul_volume_real_filledHull_sdiff_eq_iff zero_lt_one hcont hclosed hinj

/-- *Equality in the isoperimetric inequality for a Jordan curve.* For every Jordan curve
$`C \subseteq \mathbb{C}`, with length $`L = \mu^{\mathrm{HE}}_{1}(C)` and the Lebesgue area $`A` of
its inside {lean}`filledHull C \ C`, the equality $`4\pi A = L^2` holds in $`\mathbb{R}\ge0\infty`
exactly when {lean}`C` is a circle of positive radius. No rectifiability is assumed: a Jordan curve
of infinite length has finite area, so it is not an equality case, and a circle has finite length.
-/
theorem IsJordanCurve.ofReal_four_pi_mul_volume_filledHull_sdiff_eq_iff (hC : IsJordanCurve C) :
    ENNReal.ofReal (4 * π) * volume (filledHull C \ C) = μHE[1] C ^ 2 ↔
      ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ C = sphere c r := by
  have hA := hC.measure_filledHull_sdiff_lt_top
  by_cases hfin : μHE[1] C = ∞
  · refine iff_of_false (fun h ↦ ?_) ?_
    · rw [hfin, ENNReal.top_pow two_ne_zero] at h
      exact (by finiteness : ENNReal.ofReal (4 * π) * volume (filledHull C \ C) ≠ ∞) h
    · rintro ⟨c, r, _, rfl⟩
      simp [Complex.euclideanHausdorffMeasure_sphere c] at hfin
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_pow, ← measureReal_def,
    hC.four_pi_mul_volume_real_filledHull_sdiff_eq_iff hfin]

end TauCeti
