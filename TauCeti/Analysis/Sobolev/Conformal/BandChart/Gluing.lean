/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart
public import TauCeti.Analysis.Sobolev.Strip.Glued.Basic
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod
import scripts.DocRoles

set_option doc.verso true

/-!
# Gluing a cylinder operator into the end of an operator on a domain with a band chart

At the boundary of a one-parameter family of Floer solutions on a punctured Riemann surface, a
solution breaks off a Floer cylinder at one of its ends. Gluing reverses the breaking: for every
long neck it produces a solution near the broken configuration, by a Newton iteration starting from
the pre-glued map. Its linear input is a right inverse of the linearized operator along the
pre-glued map, bounded independently of the neck length. This file proves that estimate for
first-order operators on a domain $`U` of the plane with a conformal band chart $`\varphi`
({name}`TauCeti.ConformalBandChart`), the chart of the end into which the cylinder is glued. The end
charts of the pair of pants and the end lift of the PSS planes are such charts.

The estimate is proved for every exponent $`1 \le p < \infty`. Sections and values on $`U` are
compared with those on the strip through an $`L^p` scale $`a` of a measure $`\mu` on $`U`
({name}`TauCeti.ConformalBandChart.IsLpScale`) and its $`L^p` isometry
$`L : L^p(\text{strip}) \simeq L^p(U, \mu)` ({name}`TauCeti.ConformalBandChart.IsLpScale.lpEquiv`).
The operator $`D` on $`U` is realized on a space $`E \subseteq L^p(U, \mu; V \times V \times V)` of
jets, such as a Sobolev space of $`U`, with values in $`L^p(U, \mu; W)`, through a coefficient field
$`M` essentially bounded for $`\mu`, and the operator $`D_N` of the cylinder from
$`W^{1,p}(\mathbb{R} \times S^1, V)` ({name}`TauCeti.CylinderSobolev.W1p`) to $`L^p` through an
essentially bounded coefficient field $`N` ({name}`TauCeti.jetOperator`). The two settings of the
Floer operator are instances:

* *$`W^{1,2}`*, of the conformal scale $`r` and Lebesgue measure on $`U`
  ({name}`TauCeti.ConformalBandChart.isLpScale_scale`), with $`E = W^{1,2}_0(U, V)` normed by the
  conformal jets of a weight $`\rho` ({name}`TauCeti.ConformalSobolev.H1`), the setting of the
  Fredholm and index theory; the statements are
  {forward}`TauCeti.ConformalBandChart.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`
  and
  {forward}`TauCeti.ConformalBandChart.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`;
* *$`W^{1,p}`*, of the area scale $`(r \sqrt{\rho})^{2 / p}` and the area measure $`\rho ds dt`
  ({name (scope := "TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p")}`TauCeti.ConformalBandChart.isLpScale_areaScale`),
  with $`E = W^{1,p}_0(U, V)` of the metric $`\rho (ds^2 + dt^2)`
  ({name (scope := "TauCeti.Analysis.Sobolev.Conformal.W1p")}`TauCeti.ConformalSobolev.W1p`), the
  setting of the Newton iteration for $`p > 2`.

The height of a point $`z \ne c` of the end is the first band coordinate $`\psi(z)_1`
({name}`TauCeti.ConformalBandChart.fst_bandCoord_chart`). The ends match: read along $`\varphi` with
a jet coefficient $`\Lambda_1`, such as that of the transfer with the cutoff $`1`
({name}`TauCeti.ConformalBandChart.transferCoeff`,
{name (scope := "TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p")}`TauCeti.ConformalBandChart.areaTransferCoeff`),
the coefficient field of $`D` tends to $`G(t)` as the height $`s \to +\infty`, and $`N(s, t)` tends
to $`G(t)` as $`s \to -\infty`, uniformly in $`t`. Gluing along a neck of length $`2R` gives an
operator $`D'` on $`U` whose coefficient field $`M'` is $`M` below the height $`R` and, read along
$`\varphi`, the translate $`N(s - 2R, t)` beyond it.

The splicing moves sections of the cylinder to $`U` by a *far-end transfer*: a bounded operator
$`\operatorname{Tr} : W^{1,p}(\mathbb{R} \times S^1, V) \to E` which, as an operator on $`L^p` jets,
is the first-order operator of a bounded jet coefficient $`\Lambda` followed by $`L`, where
$`\Lambda` is $`\Lambda_1` beyond some height $`b`. The transfers along the chart with a cutoff that
is $`1` to first order beyond $`b` ({name}`TauCeti.ConformalBandChart.transferH1`,
{name (scope := "TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p")}`TauCeti.ConformalBandChart.transferW1p`)
are such transfers, and the end cutoffs of the pair of pants and of the PSS planes provide them.

*Stabilized gluing.* The pieces need not be onto. Choose bounded linear maps
$`\iota_1 : S_1 \to L^p(U, \mu)` and $`\iota_2 : S_2 \to L^p`, the _stabilizers_, such that the
stabilized operators $`(\xi, \sigma) \mapsto D \xi + \iota_1 \sigma` and
$`(\xi, \sigma) \mapsto D_N \xi + \iota_2 \sigma` are onto, and suppose that the sections
$`\iota_2 \sigma_2` vanish for $`s < -T`, so that they stay away from the end of the cylinder that
is glued. The glued operator is stabilized by
$`j_R (\sigma_1, \sigma_2) = \iota_1 \sigma_1 + (\iota_2 \sigma_2)(\cdot - 2R, \cdot)`, the second
term read on $`U` by $`L` ({forward}`TauCeti.ConformalBandChart.IsLpScale.endGluedStabilizer`; on
$`W^{1,2}`, {forward}`TauCeti.ConformalBandChart.endGluedStabilizer`). Nothing is assumed about the
support of $`\iota_1`: the piece on $`U` of the spliced inverse below is not cut off.

*The main theorem*
({forward (full := TauCeti.ConformalBandChart.IsLpScale.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing)}`ConformalBandChart.IsLpScale.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`):
if the stabilized operators of $`D` and $`D_N` have bounded linear right inverses, then for every
bound $`B` there are $`\delta > 0`, $`R_0` and $`C` such that for $`R \ge R_0` every $`D'` whose
coefficient field is bounded by $`B` and is, almost everywhere, within $`\delta` of $`M` below $`R`
and of the translated $`N` beyond $`R` has a stabilized operator
$`(\xi, \sigma_1, \sigma_2) \mapsto D' \xi + j_R (\sigma_1, \sigma_2)` with a bounded linear right
inverse of norm at most $`C`. For surjective pieces no stabilizer is needed, and $`D'` itself has
such a right inverse
({forward}`TauCeti.ConformalBandChart.IsLpScale.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`);
this is the case of zero stabilizers. The tolerance $`\delta` is there for operators that are only
approximately glued, such as the linearization along a pre-glued map, which is that of the solution
on $`U` well below the neck, that of the translated cylinder well beyond it, and close to both in
between, where both maps are close to the asymptotic orbit.

*The spliced inverse.* Let $`Q_1` and $`Q_2` be right inverses of the stabilized operators of $`D`
and of the translated cylinder operator $`D_{N(\cdot - 2R, \cdot)}`, the latter stabilized by the
translated $`\iota_2`. For $`\eta \in L^p(U, \mu)`, the piece $`(\xi_1, \sigma_1) = Q_1 \eta` solves
$`D' \xi_1 + \iota_1 \sigma_1 = \eta` up to the error of $`D'` against $`D` below $`R`, but beyond
$`R`, where $`D'` is the cylinder operator, it does not solve anything. The cylinder piece corrects
this: $`(\xi_2, \sigma_2) = Q_2 h` solves the stabilized cylinder equation for the part $`h` beyond
$`R` of $`\eta - D' \xi_1 - \iota_1 \sigma_1`, read along the chart by $`L^{-1}`, and $`\xi_2` is
cut off by the slowly varying cutoff $`\beta_R(s) = \operatorname{smoothTransition}(2s / R - 1)`,
with {name}`Real.smoothTransition` ({name}`TauCeti.slowCutoff`), equal to $`0` below $`R / 2` and to
$`1` beyond $`R`, before the far-end transfer to $`U`. Once $`R \ge T`, the translated sections
$`\iota_2 \sigma_2` vanish below $`R`, where the cutoff is not $`1`, so the cutoff does not affect
them. Then the stabilized operator of $`D'` applied to
$`Q_0 \eta = (\xi_1 + \operatorname{Tr}(\beta_R \xi_2), \sigma_1, \sigma_2)` differs from $`\eta`
by:

* the error of $`D'` against $`D` below $`R`, of norm at most $`\delta \|\xi_1\|`;
* the error of the cylinder piece where $`\beta_R \ne 0`, which by
  {name}`TauCeti.StripSobolev.norm_jetOperator_cutoffL_sub_le` is at most
  $`(\varepsilon + 2 L B \tau / R) \|\xi_2\|`, where $`B` bounds $`M'`, $`\tau` bounds the jet
  coefficient $`\Lambda` of the far-end transfer and $`2 L / R` the derivative of $`\beta_R`. Here
  $`\varepsilon` bounds the difference of the coefficient field of $`D'` read along the chart with
  $`\Lambda` and the translated cylinder field on the support of $`\beta_R`: beyond $`R` it is at
  most $`\delta`, and between $`R / 2` and $`R` both are close to $`G`
  ({forward}`TauCeti.ConformalBandChart.ae_norm_comp_sub_le`).

No cutoff is applied to the piece on $`U`: the cylinder piece takes up everything beyond $`R`. For
$`\delta` small and $`R` large the error is at most $`1 / 2` in operator norm, and the Neumann
series corrects $`Q_0` to an exact right inverse of norm at most $`2 \|Q_0\|`
({name}`ContinuousLinearMap.exists_rightInverse_of_norm_comp_sub_id_le_half`). The jet coefficient
of the far-end transfer is $`\Lambda_1` beyond the height $`b`, so once $`R \ge 2 b` it does not
affect the cut-off cylinder piece, which lives beyond $`R / 2`. The $`L^p` isometry $`L` carries the
operator of the coefficient field $`M'` after the transfer to the operator on the strip of
$`M' \circ \varphi` composed with $`\Lambda`
({name}`TauCeti.ConformalBandChart.IsLpScale.jetOperator_lpEquiv_jetOperator`), which is where the
exponent and the measure enter.

This is the analogue, for a cylinder glued into an end of a domain of the plane, of the gluing of
two cylinder operators along a long neck,
{name}`TauCeti.StripSobolev.exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff`.

## Main definitions

* {forward}`TauCeti.ConformalBandChart.IsLpScale.endGluedStabilizer`: the stabilizer of the glued
  operator, for an $`L^p` scale.
* {forward}`TauCeti.ConformalBandChart.endGluedStabilizer`: the stabilizer of the glued operator on
  $`W^{1,2}`, for the conformal scale.

## Main results

* {forward (full := TauCeti.ConformalBandChart.IsLpScale.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing)}`ConformalBandChart.IsLpScale.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`:
  for an $`L^p` scale, the stabilized glued operators have right inverses bounded independently of
  the neck length.
* {forward}`TauCeti.ConformalBandChart.IsLpScale.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`:
  the same without stabilizers.
* {forward}`TauCeti.ConformalBandChart.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`,
  {forward}`TauCeti.ConformalBandChart.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`:
  the two statements on $`W^{1,2}`.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Chapter 10,
  on uniformly bounded right inverses of the linearized operators along pre-glued maps.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on gluing and the uniformly bounded right inverses.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real
open scoped ENNReal Topology

namespace TauCeti

open StripSobolev

namespace ConformalBandChart

variable {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U)

/-! ### The stabilizers of the glued operator -/

section Stabilizer

variable {W S₁ S₂ : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]

namespace IsLpScale

variable {Φ} {μ : Measure (ℝ × ℝ)} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ℝ × ℝ → ℝ}
  (ha : Φ.IsLpScale μ p a)

/-- *The stabilizers of the glued operator.* For an $`L^p` scale {lean}`a` of a measure {lean}`μ` on
{lean}`U`, a stabilizer $`\iota_1 : S_1 \to L^p(U, \mu)` of an operator on {lean}`U` and a
stabilizer $`\iota_2 : S_2 \to L^p` of an operator on the cylinder, the map
$`j_R (\sigma_1, \sigma_2) = \iota_1 \sigma_1 + (\iota_2 \sigma_2)(\cdot - 2R, \cdot)`, the second
term read on {lean}`U` along the chart by the $`L^p` isometry of the scale
({name}`TauCeti.ConformalBandChart.IsLpScale.lpEquiv`), stabilizes the operator obtained by gluing
the cylinder into the end of the chart along a neck of length $`2R`. -/
def endGluedStabilizer (ι₁ : S₁ →L[ℝ] Lp W p μ) (ι₂ : S₂ →L[ℝ] Lp W p stripMeasure) (R : ℝ) :
    S₁ × S₂ →L[ℝ] Lp W p μ :=
  ι₁.coprod
    ((ha.lpEquiv (W := W)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((translateLp (E := W) (p := p) (-(2 * R))).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ι₂))

/-- {name}`TauCeti.ConformalBandChart.IsLpScale.endGluedStabilizer` is {lean}`ι₁` plus the translate
of {lean}`ι₂` read along the chart. -/
theorem endGluedStabilizer_def (ι₁ : S₁ →L[ℝ] Lp W p μ) (ι₂ : S₂ →L[ℝ] Lp W p stripMeasure)
    (R : ℝ) :
    ha.endGluedStabilizer ι₁ ι₂ R =
      ι₁.coprod
        (ContinuousLinearMap.comp
          (ha.lpEquiv (W := W)).toContinuousLinearEquiv.toContinuousLinearMap
          ((translateLp (E := W) (p := p)
            (-(2 * R))).toContinuousLinearEquiv.toContinuousLinearMap.comp ι₂)) :=
  (rfl)

/-- The glued stabilizer of $`(\sigma_1, \sigma_2)` is
$`\iota_1 \sigma_1 + (\iota_2 \sigma_2)(\cdot - 2R, \cdot)`, the second term read along the chart.
-/
@[simp]
theorem endGluedStabilizer_apply (ι₁ : S₁ →L[ℝ] Lp W p μ) (ι₂ : S₂ →L[ℝ] Lp W p stripMeasure)
    (R : ℝ) (σ : S₁ × S₂) :
    ha.endGluedStabilizer ι₁ ι₂ R σ = ι₁ σ.1 + ha.lpEquiv (translateLp (-(2 * R)) (ι₂ σ.2)) :=
  (rfl)

/-- The glued stabilizer of the zero stabilizers is zero. -/
@[simp]
theorem endGluedStabilizer_zero (R : ℝ) :
    ha.endGluedStabilizer (0 : S₁ →L[ℝ] Lp W p μ) (0 : S₂ →L[ℝ] Lp W p stripMeasure) R = 0 :=
  ContinuousLinearMap.ext fun σ ↦ by simp

end IsLpScale

/-- *The stabilizers of the glued operator on $`W^{1,2}`.* For a stabilizer
$`\iota_1 : S_1 \to L^2(U)` of an operator on {lean}`U` and a stabilizer $`\iota_2 : S_2 \to L^2` of
an operator on the cylinder, the map
$`j_R (\sigma_1, \sigma_2) = \iota_1 \sigma_1 + (\iota_2 \sigma_2)(\cdot - 2R, \cdot)`, the second
term read on {lean}`U` along the chart ({name}`TauCeti.ConformalBandChart.lpEquiv`), stabilizes the
operator obtained by gluing the cylinder into the end of the chart along a neck of length $`2R`. It
is the glued stabilizer of the conformal scale ({name}`TauCeti.ConformalBandChart.isLpScale_scale`),
as {name}`lpEquiv` is its $`L^p` isometry. -/
def endGluedStabilizer (ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict U))
    (ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure) (R : ℝ) : S₁ × S₂ →L[ℝ] Lp W 2 (volume.restrict U) :=
  Φ.isLpScale_scale.endGluedStabilizer ι₁ ι₂ R

/-- {name}`TauCeti.ConformalBandChart.endGluedStabilizer` is the glued stabilizer of the conformal
scale. -/
theorem endGluedStabilizer_def (ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict U))
    (ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure) (R : ℝ) :
    Φ.endGluedStabilizer ι₁ ι₂ R = Φ.isLpScale_scale.endGluedStabilizer ι₁ ι₂ R :=
  (rfl)

/-- The glued stabilizer of $`(\sigma_1, \sigma_2)` is
$`\iota_1 \sigma_1 + (\iota_2 \sigma_2)(\cdot - 2R, \cdot)`, the second term read along the chart.
-/
@[simp]
theorem endGluedStabilizer_apply (ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict U))
    (ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure) (R : ℝ) (σ : S₁ × S₂) :
    Φ.endGluedStabilizer ι₁ ι₂ R σ = ι₁ σ.1 + Φ.lpEquiv (translateLp (-(2 * R)) (ι₂ σ.2)) := by
  rw [endGluedStabilizer_def, IsLpScale.endGluedStabilizer_apply, lpEquiv_def]

/-- The glued stabilizer of the zero stabilizers is zero. -/
@[simp]
theorem endGluedStabilizer_zero (R : ℝ) :
    Φ.endGluedStabilizer (0 : S₁ →L[ℝ] Lp W 2 (volume.restrict U))
      (0 : S₂ →L[ℝ] Lp W 2 stripMeasure) R = 0 :=
  Φ.isLpScale_scale.endGluedStabilizer_zero R

end Stabilizer

/-! ### The coefficient field of the glued operator on the neck -/

section Neck

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {μ : Measure (ℝ × ℝ)}

/-- Where the slow cutoff is nonzero, the coefficient field of $`D'` read along the chart with a jet
coefficient {lean}`Λ` is within $`\delta (\tau + 1) + 2 \varepsilon_0` of the translated cylinder
field: beyond {lean}`R` by hypothesis, and between $`R / 2` and {lean}`R` because there {lean}`M'`
is within {lean}`δ` of {lean}`M`, whose reading is within {lean}`ε₀` of the common limit {lean}`G`,
as is the translated cylinder field. Here {lean}`Λ` is bounded by {lean}`τ` and equal beyond the
height $`b \le R / 2` to the jet coefficient {lean}`Λ₁` in which the ends are compared, as the jet
coefficient of a far-end transfer is equal to that of the cutoff $`1`
({name}`TauCeti.ConformalBandChart.transferCoeff`,
{name (scope := "TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p")}`TauCeti.ConformalBandChart.areaTransferCoeff`).
The measure {lean}`μ` on {lean}`U` is one for which the chart is quasi-measure-preserving, such as
the measure of an $`L^p` scale
({name}`TauCeti.ConformalBandChart.IsLpScale.quasiMeasurePreserving_chart`). -/
theorem ae_norm_comp_sub_le (hφ : QuasiMeasurePreserving Φ.chart stripMeasure μ)
    {Λ Λ₁ : ℝ × ℝ → V × V × V →L[ℝ] V × V × V} {b τ : ℝ}
    (hΛ₁ : ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → Λ ζ = Λ₁ ζ) (hτ : ∀ ζ, ‖Λ ζ‖ ≤ τ)
    {M M' : ℝ × ℝ → V × V × V →L[ℝ] W} {N : ℝ × ℝ → V × V × V →L[ℝ] W}
    {G : ℝ → V × V × V →L[ℝ] W} {R δ ε₀ T₁ T₂ : ℝ} (hR : 0 < R) (hRb : 2 * b ≤ R)
    (hRT₁ : 2 * T₁ ≤ R) (hRT₂ : -T₂ ≤ R) (hδ : 0 ≤ δ)
    (hT₁ : ∀ s ≥ T₁, ∀ t ∈ Icc (0 : ℝ) 1, dist (G t) ((M (Φ.chart (s, t))).comp (Λ₁ (s, t))) < ε₀)
    (hT₂ : ∀ s ≤ T₂, ∀ t ∈ Icc (0 : ℝ) 1, dist (G t) (Function.curry N s t) < ε₀)
    (hcore : ∀ᵐ z ∂μ, (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ)
    (hend : ∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
      ‖(M' (Φ.chart ζ)).comp (Λ₁ ζ) - N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) :
    ∀ᵐ ζ ∂stripMeasure, slowCutoff R ζ.1 ≠ 0 →
      ‖(M' (Φ.chart ζ)).comp (Λ ζ) - N (ζ + (-(2 * R), 0))‖ ≤ δ * (τ + 1) + 2 * ε₀ := by
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc), hφ.ae hcore, hend]
    with ζ hζ hζc hζe hβζ
  have hζ1 : R / 2 < ζ.1 := lt_of_not_ge fun h ↦ hβζ (slowCutoff_eq_zero hR h)
  have hNζ : ζ + (-(2 * R), 0) = (ζ.1 - 2 * R, ζ.2) := by ext <;> simp [sub_eq_add_neg]
  have hT1 := hΛ₁ ζ (by linarith)
  have hε₀ : 0 ≤ ε₀ := (dist_nonneg.trans_lt (hT₂ T₂ le_rfl 0 (by simp))).le
  rw [hNζ, hT1]
  by_cases hRζ : R ≤ ζ.1
  · exact (hζe hRζ).trans (by nlinarith [(norm_nonneg _).trans (hτ ζ)])
  have hc := hζc (by rw [fst_bandCoord_chart]; linarith)
  have h₁ : ‖(M' (Φ.chart ζ) - M (Φ.chart ζ)).comp (Λ₁ ζ)‖ ≤ δ * τ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hc (hT1 ▸ hτ ζ) (norm_nonneg _) hδ)
  have h₂ : ‖(M (Φ.chart ζ)).comp (Λ₁ ζ) - G ζ.2‖ < ε₀ := by
    have h := hT₁ ζ.1 (by linarith) ζ.2 hζ.2
    rwa [dist_comm, dist_eq_norm, Prod.mk.eta] at h
  have h₃ : ‖G ζ.2 - N (ζ.1 - 2 * R, ζ.2)‖ < ε₀ := by
    have h := hT₂ (ζ.1 - 2 * R) (by linarith) ζ.2 hζ.2
    rwa [dist_eq_norm, Function.curry_apply] at h
  have hsplit : (M' (Φ.chart ζ)).comp (Λ₁ ζ) - N (ζ.1 - 2 * R, ζ.2) =
      (M' (Φ.chart ζ) - M (Φ.chart ζ)).comp (Λ₁ ζ) +
        ((M (Φ.chart ζ)).comp (Λ₁ ζ) - G ζ.2) + (G ζ.2 - N (ζ.1 - 2 * R, ζ.2)) := by
    rw [ContinuousLinearMap.sub_comp]
    abel
  rw [hsplit]
  exact norm_add₃_le.trans (by nlinarith)

end Neck

namespace IsLpScale

/-! ### The pieces of the spliced inverse -/

section Splice

variable {Φ} {μ : Measure (ℝ × ℝ)} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ℝ × ℝ → ℝ}
  (ha : Φ.IsLpScale μ p a)
  {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup S₁] [NormedSpace ℝ S₁]
  [NormedAddCommGroup S₂] [NormedSpace ℝ S₂] {E : Submodule ℝ (Lp (V × V × V) p μ)}

/-- The right-hand side handed to the cylinder: the part beyond the height {lean}`R` of what the
piece $`(\xi_1, \sigma_1) = Q_1 \eta` on {lean}`U` leaves unsolved,
$`\eta - D' \xi_1 - \iota_1 \sigma_1`, read along the chart. -/
private def endSpliceRhs (R : ℝ) (M' : ℝ × ℝ → V × V × V →L[ℝ] W)
    (ι₁ : S₁ →L[ℝ] Lp W p μ) (Q₁ : Lp W p μ →L[ℝ] E × S₁) : Lp W p μ →L[ℝ] Lp W p stripMeasure :=
  ContinuousLinearMap.comp (ha.lpEquiv (W := W)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    ((Lp.indicatorMultiplication ℝ p (Φ.measurableSet_le_fst_bandCoord R)).comp
      (ContinuousLinearMap.id ℝ _ -
      (((jetOperator p μ M').comp E.subtypeL).coprod ι₁).comp Q₁))

private theorem endSpliceRhs_apply (R : ℝ) (M' : ℝ × ℝ → V × V × V →L[ℝ] W)
    (ι₁ : S₁ →L[ℝ] Lp W p μ) (Q₁ : Lp W p μ →L[ℝ] E × S₁) (η : Lp W p μ) :
    ha.endSpliceRhs R M' ι₁ Q₁ η =
      ha.lpEquiv.symm (Lp.indicatorMultiplication ℝ p (Φ.measurableSet_le_fst_bandCoord R)
        (η - (jetOperator p μ M' ((Q₁ η).1 : Lp (V × V × V) p μ) + ι₁ (Q₁ η).2))) :=
  (rfl)

/-- The *spliced inverse* of the stabilized glued operator: the right inverse {lean}`Q₁` of the
stabilized operator on {lean}`U`, plus the far-end transfer {lean}`Tr` to {lean}`U`, cut off by the
slowly varying cutoff, of the right inverse {lean}`Q₂` of the stabilized cylinder operator applied
to {name}`endSpliceRhs`; the stabilizing components are those of the two pieces. -/
private def endSplice (Tr : CylinderSobolev.W1p V p →L[ℝ] E) (R : ℝ)
    (M' : ℝ × ℝ → V × V × V →L[ℝ] W) (ι₁ : S₁ →L[ℝ] Lp W p μ) (Q₁ : Lp W p μ →L[ℝ] E × S₁)
    (Q₂ : Lp W p stripMeasure →L[ℝ] CylinderSobolev.W1p V p × S₂)
    (hβ : ∀ s, |deriv (slowCutoff R) s| ≤ 1) : Lp W p μ →L[ℝ] E × (S₁ × S₂) :=
  ((ContinuousLinearMap.fst ℝ _ _).comp Q₁ + Tr.comp
    ((cutoffL p (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (Q₂.comp (ha.endSpliceRhs R M' ι₁ Q₁))))).prod
    (((ContinuousLinearMap.snd ℝ _ _).comp Q₁).prod
      ((ContinuousLinearMap.snd ℝ _ _).comp (Q₂.comp (ha.endSpliceRhs R M' ι₁ Q₁))))

private theorem endSplice_apply (Tr : CylinderSobolev.W1p V p →L[ℝ] E) (R : ℝ)
    (M' : ℝ × ℝ → V × V × V →L[ℝ] W) (ι₁ : S₁ →L[ℝ] Lp W p μ) (Q₁ : Lp W p μ →L[ℝ] E × S₁)
    (Q₂ : Lp W p stripMeasure →L[ℝ] CylinderSobolev.W1p V p × S₂)
    (hβ : ∀ s, |deriv (slowCutoff R) s| ≤ 1) (η : Lp W p μ) :
    ha.endSplice Tr R M' ι₁ Q₁ Q₂ hβ η =
      ((Q₁ η).1 + Tr (cutoffL p (contDiff_slowCutoff R)
        (abs_slowCutoff_le_one R) hβ (Q₂ (ha.endSpliceRhs R M' ι₁ Q₁ η)).1),
        (Q₁ η).2, (Q₂ (ha.endSpliceRhs R M' ι₁ Q₁ η)).2) :=
  (rfl)

/-- The right-hand side handed to the cylinder is bounded by {lean}`(1 + (B' + Kι) * K₁) * ‖η‖`. -/
private theorem norm_endSpliceRhs_le {R : ℝ} {M' : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM' : MemLp M' ∞ μ) {B' : ℝ} (hB' : 0 ≤ B') (hMB' : ∀ᵐ z ∂μ, ‖M' z‖ ≤ B')
    {ι₁ : S₁ →L[ℝ] Lp W p μ} {Kι : ℝ} (hKι : ‖ι₁‖ ≤ Kι) {Q₁ : Lp W p μ →L[ℝ] E × S₁} {K₁ : ℝ}
    (hK₁ : ‖Q₁‖ ≤ K₁) (η : Lp W p μ) :
    ‖ha.endSpliceRhs R M' ι₁ Q₁ η‖ ≤ (1 + (B' + Kι) * K₁) * ‖η‖ := by
  rw [endSpliceRhs_apply, LinearIsometryEquiv.norm_map]
  refine (Lp.norm_indicatorMultiplication_apply_le _ _).trans ?_
  have hQ : ‖Q₁ η‖ ≤ K₁ * ‖η‖ := (Q₁.le_opNorm η).trans (by gcongr)
  have h₁ := norm_jetOperator_apply_le hM' hMB' ((Q₁ η).1 : Lp (V × V × V) p μ)
  rw [Submodule.norm_coe] at h₁
  have h₂ : ‖ι₁ (Q₁ η).2‖ ≤ Kι * ‖(Q₁ η).2‖ :=
    (ι₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right hKι (norm_nonneg _))
  have hKι0 : 0 ≤ Kι := (norm_nonneg _).trans hKι
  have h₁' : B' * ‖(Q₁ η).1‖ ≤ B' * (K₁ * ‖η‖) :=
    mul_le_mul_of_nonneg_left ((norm_fst_le _).trans hQ) hB'
  have h₂' : Kι * ‖(Q₁ η).2‖ ≤ Kι * (K₁ * ‖η‖) :=
    mul_le_mul_of_nonneg_left ((norm_snd_le _).trans hQ) hKι0
  calc _ ≤ ‖η‖ + (‖jetOperator p μ M' ((Q₁ η).1 : Lp (V × V × V) p μ)‖ + ‖ι₁ (Q₁ η).2‖) :=
        (norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ (1 + (B' + Kι) * K₁) * ‖η‖ := by nlinarith

/-- A far-end transfer is bounded by any bound of its jet coefficient. -/
private theorem norm_apply_le_of_coe_eq {Λ : ℝ × ℝ → V × V × V →L[ℝ] V × V × V}
    (hΛ : MemLp Λ ∞ stripMeasure) {τ : ℝ} (hτ : ∀ ζ, ‖Λ ζ‖ ≤ τ)
    {Tr : CylinderSobolev.W1p V p →L[ℝ] E}
    (hTr : ∀ x, (Tr x : Lp (V × V × V) p μ) =
      ha.lpEquiv (jetOperator p stripMeasure Λ (x : Lp (V × V × V) p stripMeasure)))
    (x : CylinderSobolev.W1p V p) : ‖Tr x‖ ≤ τ * ‖x‖ := by
  rw [← Submodule.norm_coe (Tr x), ← Submodule.norm_coe x, hTr, LinearIsometryEquiv.norm_map]
  exact norm_jetOperator_apply_le hΛ (ae_of_all _ hτ) _

/-- The bound of the spliced inverse. -/
private theorem norm_endSplice_le {Λ : ℝ × ℝ → V × V × V →L[ℝ] V × V × V}
    (hΛ : MemLp Λ ∞ stripMeasure) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : ∀ ζ, ‖Λ ζ‖ ≤ τ)
    {Tr : CylinderSobolev.W1p V p →L[ℝ] E}
    (hTr : ∀ x, (Tr x : Lp (V × V × V) p μ) =
      ha.lpEquiv (jetOperator p stripMeasure Λ (x : Lp (V × V × V) p stripMeasure)))
    {R : ℝ} {M' : ℝ × ℝ → V × V × V →L[ℝ] W} (hM' : MemLp M' ∞ μ) {B' : ℝ}
    (hB'0 : 0 ≤ B') (hMB' : ∀ᵐ z ∂μ, ‖M' z‖ ≤ B')
    {ι₁ : S₁ →L[ℝ] Lp W p μ} {Kι : ℝ} (hKι : ‖ι₁‖ ≤ Kι) {Q₁ : Lp W p μ →L[ℝ] E × S₁} {K₁ : ℝ}
    (hK₁ : ‖Q₁‖ ≤ K₁) {Q₂ : Lp W p stripMeasure →L[ℝ] CylinderSobolev.W1p V p × S₂} {K₂ : ℝ}
    (hK₂ : ‖Q₂‖ ≤ K₂) (hβ : ∀ s, |deriv (slowCutoff R) s| ≤ 1) :
    ‖ha.endSplice Tr R M' ι₁ Q₁ Q₂ hβ‖ ≤ K₁ + (τ * 2 + 1) * (K₂ * (1 + (B' + Kι) * K₁)) := by
  have hK₁0 : 0 ≤ K₁ := Q₁.opNorm_nonneg.trans hK₁
  have hK₂0 : 0 ≤ K₂ := Q₂.opNorm_nonneg.trans hK₂
  have hKι0 : 0 ≤ Kι := (norm_nonneg _).trans hKι
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η ↦ ?_
  set P := ha.endSpliceRhs R M' ι₁ Q₁ η
  have hξ : ‖Q₁ η‖ ≤ K₁ * ‖η‖ := (Q₁.le_opNorm η).trans (by gcongr)
  have hP := ha.norm_endSpliceRhs_le (R := R) hM' hB'0 hMB' hKι hK₁ η
  have hx : ‖Q₂ P‖ ≤ K₂ * ((1 + (B' + Kι) * K₁) * ‖η‖) :=
    (Q₂.le_opNorm _).trans (mul_le_mul hK₂ hP (norm_nonneg _) hK₂0)
  have hy := (norm_cutoffL_apply_le (contDiff_slowCutoff R)
    (abs_slowCutoff_le_one R) hβ (Q₂ P).1).trans
      (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans hx) (by norm_num))
  have hz := (ha.norm_apply_le_of_coe_eq hΛ hτ hTr _).trans (mul_le_mul_of_nonneg_left hy hτ0)
  have hA : 0 ≤ K₂ * ((1 + (B' + Kι) * K₁) * ‖η‖) := by positivity
  rw [endSplice_apply, norm_prod_le_iff, norm_prod_le_iff]
  refine ⟨(norm_add_le _ _).trans ?_, ((norm_snd_le _).trans hξ).trans ?_,
    ((norm_snd_le _).trans hx).trans ?_⟩
  · nlinarith [(norm_fst_le (Q₁ η)).trans hξ]
  · nlinarith [norm_nonneg η]
  · nlinarith [norm_nonneg η]

/-- If {lean}`M'` is within {lean}`δ` of {lean}`M` almost everywhere below the height {lean}`R` of
the chart, the part below {lean}`R` of $`D_M f - D_{M'} f` has norm at most $`\delta \|f\|`. -/
private theorem norm_indicatorMultiplication_compl_jetOperator_sub_le {R δ : ℝ} (hδ : 0 ≤ δ)
    {M M' : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ μ) (hM' : MemLp M' ∞ μ)
    (hcore : ∀ᵐ z ∂μ, (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ) (f : Lp (V × V × V) p μ) :
    ‖Lp.indicatorMultiplication ℝ p (Φ.measurableSet_le_fst_bandCoord R).compl
        (jetOperator p μ M f - jetOperator p μ M' f)‖ ≤ δ * ‖f‖ := by
  rw [← neg_sub, map_neg, norm_neg]
  exact (norm_indicatorMultiplication_jetOperator_sub_le _ hM hM'
    (hcore.mono fun _ h hz ↦ h (by simpa using hz)) f).trans
      (mul_le_mul_of_nonneg_left (Lp.norm_indicatorMultiplication_apply_le _ f) hδ)

/-- Read along the chart, the cut-off to the part beyond the height {lean}`R` vanishes below
{lean}`R`. -/
private theorem ae_lpEquiv_symm_indicatorMultiplication_eq_zero (R : ℝ) (g : Lp W p μ) :
    ∀ᵐ ζ ∂stripMeasure, ζ.1 < R →
      ha.lpEquiv.symm
        (Lp.indicatorMultiplication ℝ p (Φ.measurableSet_le_fst_bandCoord R) g) ζ = 0 := by
  filter_upwards [ha.coeFn_lpEquiv_symm
      (Lp.indicatorMultiplication ℝ p (Φ.measurableSet_le_fst_bandCoord R) g),
    ha.quasiMeasurePreserving_chart.ae
      (Lp.indicatorMultiplication_ae (𝕜 := ℝ) (Φ.measurableSet_le_fst_bandCoord R) g)]
    with ζ h₁ h₂ hζ
  rw [h₁, h₂, indicator_of_notMem (by simpa using hζ), smul_zero]

/-- The stabilized glued operator applied to the spliced inverse, minus the identity, is the error
of the cylinder piece read on {lean}`U`, minus the part below the height {lean}`R` of what the piece
on {lean}`U` leaves unsolved. -/
private theorem jetOperator_endSplice_sub_eq {Λ : ℝ × ℝ → V × V × V →L[ℝ] V × V × V}
    (hΛ : MemLp Λ ∞ stripMeasure) {Tr : CylinderSobolev.W1p V p →L[ℝ] E}
    (hTr : ∀ x, (Tr x : Lp (V × V × V) p μ) =
      ha.lpEquiv (jetOperator p stripMeasure Λ (x : Lp (V × V × V) p stripMeasure)))
    {R : ℝ} (hβ : ∀ s, |deriv (slowCutoff R) s| ≤ 1) {M' : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM' : MemLp M' ∞ μ) (ι₁ : S₁ →L[ℝ] Lp W p μ) (ι₂ : S₂ →L[ℝ] Lp W p stripMeasure)
    (Q₁ : Lp W p μ →L[ℝ] E × S₁) (Q₂ : Lp W p stripMeasure →L[ℝ] CylinderSobolev.W1p V p × S₂)
    (η : Lp W p μ) :
    jetOperator p μ M' ((ha.endSplice Tr R M' ι₁ Q₁ Q₂ hβ η).1 : Lp (V × V × V) p μ) +
        (ι₁ (ha.endSplice Tr R M' ι₁ Q₁ Q₂ hβ η).2.1 +
          ha.lpEquiv (ι₂ (ha.endSplice Tr R M' ι₁ Q₁ Q₂ hβ η).2.2)) - η =
      ha.lpEquiv (jetOperator p stripMeasure (fun ζ ↦ (M' (Φ.chart ζ)).comp (Λ ζ))
          (cutoffL p (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ
            (Q₂ (ha.endSpliceRhs R M' ι₁ Q₁ η)).1 : Lp (V × V × V) p stripMeasure) -
        (ha.endSpliceRhs R M' ι₁ Q₁ η - ι₂ (Q₂ (ha.endSpliceRhs R M' ι₁ Q₁ η)).2)) -
      Lp.indicatorMultiplication ℝ p (Φ.measurableSet_le_fst_bandCoord R).compl
        (η - (jetOperator p μ M' ((Q₁ η).1 : Lp (V × V × V) p μ) + ι₁ (Q₁ η).2)) := by
  set f := η - (jetOperator p μ M' ((Q₁ η).1 : Lp (V × V × V) p μ) + ι₁ (Q₁ η).2) with hf
  set P := ha.endSpliceRhs R M' ι₁ Q₁ η with hP
  set y := cutoffL p (contDiff_slowCutoff R) (abs_slowCutoff_le_one R) hβ (Q₂ P).1
  have hD'Tr := ha.jetOperator_lpEquiv_jetOperator hΛ hM' (y : Lp (V × V × V) p stripMeasure)
  have hchart : ha.lpEquiv P =
      Lp.indicatorMultiplication ℝ p (Φ.measurableSet_le_fst_bandCoord R) f := by
    rw [hP, endSpliceRhs_apply, LinearIsometryEquiv.apply_symm_apply]
  have hχ : Lp.indicatorMultiplication ℝ p (Φ.measurableSet_le_fst_bandCoord R) f =
      f - Lp.indicatorMultiplication ℝ p (Φ.measurableSet_le_fst_bandCoord R).compl f :=
    eq_sub_of_add_eq
      (Lp.indicatorMultiplication_add_compl (Φ.measurableSet_le_fst_bandCoord R) f)
  rw [endSplice_apply]
  dsimp only
  rw [Submodule.coe_add, map_add, hTr, hD'Tr, map_sub, map_sub, hchart, hχ, hf]
  abel

/-- The cylinder piece $`(\xi_2, \sigma_2) = Q_2 h` of the spliced inverse solves
$`D_N \xi_2 = h - \iota_2 \sigma_2`, and $`h - \iota_2 \sigma_2` vanishes below {lean}`R`, where the
slow cutoff is not $`1`: so it is the slow cutoff times $`D_N \xi_2`. -/
private theorem ae_endSpliceRhs_sub_eq_smul {R : ℝ} (hR : 0 < R)
    {M' : ℝ × ℝ → V × V × V →L[ℝ] W} {N : ℝ × ℝ → V × V × V →L[ℝ] W}
    {ι₁ : S₁ →L[ℝ] Lp W p μ} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure}
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < R → ι₂ σ ζ = 0) {Q₁ : Lp W p μ →L[ℝ] E × S₁}
    {Q₂ : Lp W p stripMeasure →L[ℝ] CylinderSobolev.W1p V p × S₂}
    (hQ₂ : (((jetOperator p stripMeasure N).comp
      (CylinderSobolev.W1p V p).subtypeL).coprod ι₂).comp Q₂ = ContinuousLinearMap.id ℝ _)
    (η : Lp W p μ) :
    ∀ᵐ ζ ∂stripMeasure, (ha.endSpliceRhs R M' ι₁ Q₁ η -
      ι₂ (Q₂ (ha.endSpliceRhs R M' ι₁ Q₁ η)).2) ζ = slowCutoff R ζ.1 •
        jetOperator p stripMeasure N
          ((Q₂ (ha.endSpliceRhs R M' ι₁ Q₁ η)).1 : Lp (V × V × V) p stripMeasure) ζ := by
  set P := ha.endSpliceRhs R M' ι₁ Q₁ η with hP
  have hNP : jetOperator p stripMeasure N ((Q₂ P).1 : Lp (V × V × V) p stripMeasure) +
      ι₂ (Q₂ P).2 = P := by
    simpa using congrArg (fun T ↦ T P) hQ₂
  have hP0 : ∀ᵐ ζ ∂stripMeasure, ζ.1 < R → P ζ = 0 := by
    rw [hP, endSpliceRhs_apply]
    exact ha.ae_lpEquiv_symm_indicatorMultiplication_eq_zero R _
  rw [eq_sub_of_add_eq hNP]
  filter_upwards [Lp.coeFn_sub P (ι₂ (Q₂ P).2), hP0, hι₂ (Q₂ P).2] with ζ h₁ h₂ h₃
  by_cases hRζ : R ≤ ζ.1
  · rw [slowCutoff_eq_one hR.le hRζ, one_smul]
  · have hlt := lt_of_not_ge hRζ
    rw [h₁, Pi.sub_apply, h₂ hlt, h₃ hlt, sub_zero, smul_zero]

/-- *The error of the spliced inverse.* The stabilized glued operator applied to the spliced inverse
differs from the identity by the part below {lean}`R`, where $`D'` is within {lean}`δ` of $`D`, and
by the error of the cylinder piece, where the coefficient field of $`D'` read along the chart is
within {lean}`ε` of the cylinder field and the slow cutoff costs $`2 L / R`. The sections of the
cylinder stabilizer {lean}`ι₂` must vanish below {lean}`R`, where the slow cutoff is not $`1`. -/
private theorem norm_jetOperator_endSplice_sub_le {Λ : ℝ × ℝ → V × V × V →L[ℝ] V × V × V}
    (hΛ : MemLp Λ ∞ stripMeasure) {τ : ℝ} (hτ : ∀ ζ, ‖Λ ζ‖ ≤ τ)
    {Tr : CylinderSobolev.W1p V p →L[ℝ] E}
    (hTr : ∀ x, (Tr x : Lp (V × V × V) p μ) =
      ha.lpEquiv (jetOperator p stripMeasure Λ (x : Lp (V × V × V) p stripMeasure)))
    {R L δ ε : ℝ} (hR : 0 < R) (hL : ∀ t, ‖deriv Real.smoothTransition t‖ ≤ L)
    (hβ : ∀ s, |deriv (slowCutoff R) s| ≤ 1) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    {M M' : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ μ) (hM' : MemLp M' ∞ μ) {B' : ℝ}
    (hB' : 0 ≤ B') (hMB' : ∀ᵐ z ∂μ, ‖M' z‖ ≤ B')
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {ι₁ : S₁ →L[ℝ] Lp W p μ} {Kι : ℝ} (hKι : ‖ι₁‖ ≤ Kι) {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure}
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < R → ι₂ σ ζ = 0) {Q₁ : Lp W p μ →L[ℝ] E × S₁}
    (hQ₁ : (((jetOperator p μ M).comp E.subtypeL).coprod ι₁).comp Q₁ =
      ContinuousLinearMap.id ℝ _)
    {K₁ : ℝ} (hK₁ : ‖Q₁‖ ≤ K₁) {Q₂ : Lp W p stripMeasure →L[ℝ] CylinderSobolev.W1p V p × S₂}
    (hQ₂ : (((jetOperator p stripMeasure N).comp
      (CylinderSobolev.W1p V p).subtypeL).coprod ι₂).comp Q₂ = ContinuousLinearMap.id ℝ _)
    {K₂ : ℝ} (hK₂ : ‖Q₂‖ ≤ K₂)
    (hcore : ∀ᵐ z ∂μ, (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ)
    (hGN : ∀ᵐ ζ ∂stripMeasure, slowCutoff R ζ.1 ≠ 0 →
      ‖(M' (Φ.chart ζ)).comp (Λ ζ) - N ζ‖ ≤ ε)
    (η : Lp W p μ) :
    ‖jetOperator p μ M' ((ha.endSplice Tr R M' ι₁ Q₁ Q₂ hβ η).1 : Lp (V × V × V) p μ) +
        (ι₁ (ha.endSplice Tr R M' ι₁ Q₁ Q₂ hβ η).2.1 +
          ha.lpEquiv (ι₂ (ha.endSplice Tr R M' ι₁ Q₁ Q₂ hβ η).2.2)) - η‖ ≤
      (δ * K₁ + (ε + 2 / R * L * (B' * τ)) * (K₂ * (1 + (B' + Kι) * K₁))) * ‖η‖ := by
  set P := ha.endSpliceRhs R M' ι₁ Q₁ η
  set f := η - (jetOperator p μ M' ((Q₁ η).1 : Lp (V × V × V) p μ) + ι₁ (Q₁ η).2)
  have hGR := (hM'.comp_quasiMeasurePreserving_top ha.quasiMeasurePreserving_chart).clm_comp ∞ hΛ
  have hGRB : ∀ᵐ ζ ∂stripMeasure, ‖(M' (Φ.chart ζ)).comp (Λ ζ)‖ ≤ B' * τ := by
    filter_upwards [ha.quasiMeasurePreserving_chart.ae hMB'] with ζ hζ
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hζ (hτ ζ) (norm_nonneg _) hB')
  -- The cylinder piece solves the equation beyond `R`, up to a small error.
  have hζ := ha.ae_endSpliceRhs_sub_eq_smul (M' := M') (ι₁ := ι₁) (Q₁ := Q₁) hR hι₂ hQ₂ η
  have hcyl := norm_jetOperator_cutoffL_sub_le hGR hN (contDiff_slowCutoff R)
    (abs_slowCutoff_le_one R) hβ hGRB (abs_deriv_slowCutoff_le hR hL) hε hGN hζ
  -- Below `R` only the piece on `U` acts.
  have hMη : jetOperator p μ M ((Q₁ η).1 : Lp (V × V × V) p μ) + ι₁ (Q₁ η).2 = η := by
    simpa using congrArg (fun T ↦ T η) hQ₁
  have hfD : f = jetOperator p μ M ((Q₁ η).1 : Lp (V × V × V) p μ) -
      jetOperator p μ M' ((Q₁ η).1 : Lp (V × V × V) p μ) := by
    rw [← add_sub_add_right_eq_sub (jetOperator p μ M ((Q₁ η).1 : Lp (V × V × V) p μ)) _
      (ι₁ (Q₁ η).2), hMη]
  have hcore' := norm_indicatorMultiplication_compl_jetOperator_sub_le (Φ := Φ) hδ hM hM' hcore
    ((Q₁ η).1 : Lp (V × V × V) p μ)
  rw [← hfD, Submodule.norm_coe] at hcore'
  have hQ : ‖Q₁ η‖ ≤ K₁ * ‖η‖ := (Q₁.le_opNorm η).trans (by gcongr)
  have hξ : ‖(Q₁ η).1‖ ≤ K₁ * ‖η‖ := (norm_fst_le _).trans hQ
  have hx : ‖(Q₂ P).1‖ ≤ K₂ * ((1 + (B' + Kι) * K₁) * ‖η‖) :=
    (norm_fst_le _).trans ((Q₂.le_opNorm _).trans (mul_le_mul hK₂
      (ha.norm_endSpliceRhs_le hM' hB' hMB' hKι hK₁ η) (norm_nonneg _)
      (Q₂.opNorm_nonneg.trans hK₂)))
  have hc : 0 ≤ ε + 2 / R * L * (B' * τ) := hε.trans (le_add_of_nonneg_right (by
    have := (norm_nonneg _).trans (hL 0); have := (norm_nonneg _).trans (hτ 0); positivity))
  rw [ha.jetOperator_endSplice_sub_eq hΛ hTr hβ hM' ι₁ ι₂ Q₁ Q₂ η]
  refine (norm_sub_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  calc _ ≤ (ε + 2 / R * L * (B' * τ)) * (K₂ * ((1 + (B' + Kι) * K₁) * ‖η‖)) +
        δ * (K₁ * ‖η‖) :=
        add_le_add (hcyl.trans (mul_le_mul_of_nonneg_left hx hc))
          (hcore'.trans (mul_le_mul_of_nonneg_left hξ hδ))
    _ = _ := by ring

end Splice

/-- The arithmetic of the gluing estimate: with $`\delta = 1 / (8 (K_1 + (\tau + 1) A + 1))`,
$`\varepsilon_0 = 1 / (16 (A + 1))` and $`R \ge 16 L B' \tau A + 1`, the error of the spliced
inverse is at most $`1 / 2`. -/
private theorem glue_arith {K₁ A τ L B' R δ ε₀ : ℝ} (hK₁ : 0 ≤ K₁) (hA : 0 ≤ A) (hτ : 0 ≤ τ)
    (hR : 0 < R) (hδ : δ = 1 / (8 * (K₁ + (τ + 1) * A + 1))) (hε₀ : ε₀ = 1 / (16 * (A + 1)))
    (hRB : 16 * L * B' * τ * A + 1 ≤ R) :
    δ * K₁ + (δ * (τ + 1) + 2 * ε₀ + 2 / R * L * (B' * τ)) * A ≤ 1 / 2 := by
  have h₁ : δ * (K₁ + (τ + 1) * A) ≤ 1 / 8 := by
    rw [hδ, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have h₂ : 2 * ε₀ * A ≤ 1 / 8 := by
    have h : 2 * ε₀ * A = A / (8 * (A + 1)) := by
      rw [hε₀]
      field_simp
      ring
    rw [h, div_le_iff₀ (by positivity)]
    linarith
  have h₃ : 2 / R * L * (B' * τ) * A ≤ 1 / 8 := by
    have h : 2 / R * L * (B' * τ) * A = 2 * (L * B' * τ * A) / R := by ring
    rw [h, div_le_iff₀ hR]
    linarith
  have h : δ * K₁ + (δ * (τ + 1) + 2 * ε₀ + 2 / R * L * (B' * τ)) * A =
      δ * (K₁ + (τ + 1) * A) + 2 * ε₀ * A + 2 / R * L * (B' * τ) * A := by ring
  rw [h]
  linarith

/-! ### Gluing a cylinder into the end, for an $`L^p` scale -/

section Gluing

variable {Φ} {μ : Measure (ℝ × ℝ)} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a : ℝ × ℝ → ℝ}
  (ha : Φ.IsLpScale μ p a)
  {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]
  {E : Submodule ℝ (Lp (V × V × V) p μ)} {Tr : CylinderSobolev.W1p V p →L[ℝ] E}
  {Λ Λ₁ : ℝ × ℝ → V × V × V →L[ℝ] V × V × V} {τ b : ℝ}

/-- *Gluing a stabilized cylinder operator into the end of a stabilized operator on a domain with a
band chart, for an $`L^p` scale.* Let $`\varphi` be a conformal band chart of a domain {lean}`U` of
the plane, let {lean}`a` be an $`L^p` scale of a measure {lean}`μ` on {lean}`U`, $`1 \le p < \infty`
({name}`TauCeti.ConformalBandChart.IsLpScale`), with its $`L^p` isometry $`L` between the strip and
$`L^p(U, \mu)`, and let $`E \subseteq L^p(U, \mu)` be a space of jets, such as a Sobolev space of
{lean}`U`. Let $`\operatorname{Tr} : W^{1,p}(\mathbb{R} \times S^1, V) \to E` be a far-end transfer:
on $`L^p` jets it is the first-order operator of a jet coefficient {lean}`Λ` followed by $`L`, where
{lean}`Λ` is bounded by {lean}`τ` and, beyond some height {lean}`b`, equal to the jet coefficient
{lean}`Λ₁` in which the ends are compared. Let $`D` be a first-order operator on {lean}`U`, realized
from {lean}`E` to $`L^p(U, \mu; W)` through a coefficient field {lean}`M` essentially bounded for
{lean}`μ`, and let $`D_N` be a first-order operator on the cylinder $`\mathbb{R} \times S^1` with an
essentially bounded coefficient field {lean}`N`. Suppose that their ends match: read along
$`\varphi` with {lean}`Λ₁`, the coefficient field of $`D` converges to $`G(t)` as $`s \to +\infty`,
and $`N(s, t)` converges to $`G(t)` as $`s \to -\infty`, uniformly in $`t`. Let
$`\iota_1 : S_1 \to L^p(U, \mu)` and $`\iota_2 : S_2 \to L^p` be bounded linear maps, the sections
$`\iota_2 \sigma_2` vanishing for $`s < -T`, and suppose that the stabilized operators
$`(\xi, \sigma) \mapsto D \xi + \iota_1 \sigma` and
$`(\xi, \sigma) \mapsto D_N \xi + \iota_2 \sigma` have bounded linear right inverses {lean}`Q₁` and
{lean}`Q₂`.

Then for every bound {lean}`B` there are $`\delta > 0`, $`R_0` and $`C` such that for every
$`R \ge R_0` and every first-order operator $`D'` on {lean}`U` whose coefficient field $`M'` is
bounded by {lean}`B`, is within $`\delta` of {lean}`M` where the height $`s` is below $`R`, and,
read along $`\varphi` with {lean}`Λ₁`, is within $`\delta` of the translate $`N(s - 2R, t)` where
$`s \ge R`, almost everywhere, the stabilized operator
$`(\xi, \sigma_1, \sigma_2) \mapsto D' \xi + j_R (\sigma_1, \sigma_2)` with the glued stabilizer
$`j_R (\sigma_1, \sigma_2) = \iota_1 \sigma_1 + (\iota_2 \sigma_2)(\cdot - 2R, \cdot)`
({name}`endGluedStabilizer`) has a bounded linear right inverse of norm at most $`C`. So the
stabilized operators obtained by gluing the cylinder into the end along a neck of length $`2R` have
right inverses bounded independently of $`R`. -/
theorem exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing
    (hTr : ∀ x, (Tr x : Lp (V × V × V) p μ) =
      ha.lpEquiv (jetOperator p stripMeasure Λ (x : Lp (V × V × V) p stripMeasure)))
    (hΛ : MemLp Λ ∞ stripMeasure) (hτ : ∀ ζ, ‖Λ ζ‖ ≤ τ)
    (hΛ₁ : ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → Λ ζ = Λ₁ ζ)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ μ)
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (Φ.chart (s, t))).comp (Λ₁ (s, t))) G atTop
      (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W p μ} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {T : ℝ}
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W p μ →L[ℝ] E × S₁}
    (hQ₁ : (((jetOperator p μ M).comp E.subtypeL).coprod ι₁).comp Q₁ =
      ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W p stripMeasure →L[ℝ] CylinderSobolev.W1p V p × S₂}
    (hQ₂ : (((jetOperator p stripMeasure N).comp
      (CylinderSobolev.W1p V p).subtypeL).coprod ι₂).comp Q₂ = ContinuousLinearMap.id ℝ _)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ μ →
      (∀ᵐ z ∂μ, ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂μ, (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (Φ.chart ζ)).comp (Λ₁ ζ) - N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ Q : Lp W p μ →L[ℝ] E × (S₁ × S₂),
        (((jetOperator p μ M').comp E.subtypeL).coprod
            (ha.endGluedStabilizer ι₁ ι₂ R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hτ0 : 0 ≤ τ := (norm_nonneg _).trans (hτ 0)
  -- Opaque names for the constants keep the arithmetic away from the operator norms.
  obtain ⟨K₁, hK₁⟩ : ∃ K, K = ‖Q₁‖ := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K, K = ‖Q₂‖ := ⟨_, rfl⟩
  obtain ⟨Kι, hKι⟩ : ∃ K, K = ‖ι₁‖ := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B', B' = max B 0 := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := hK₁ ▸ Q₁.opNorm_nonneg
  have hKι0 : 0 ≤ Kι := hKι ▸ ι₁.opNorm_nonneg
  have hB'0 : 0 ≤ B' := hB' ▸ le_max_right _ _
  obtain ⟨A, hA⟩ : ∃ A, A = K₂ * (1 + (B' + Kι) * K₁) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ mul_nonneg (hK₂ ▸ Q₂.opNorm_nonneg) (by positivity)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (8 * (K₁ + (τ + 1) * A + 1)) := ⟨_, rfl⟩
  obtain ⟨ε₀, hε₀⟩ : ∃ ε : ℝ, ε = 1 / (16 * (A + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ by positivity
  have hε₀0 : 0 < ε₀ := hε₀ ▸ by positivity
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hMG ε₀ hε₀0)
  obtain ⟨T₂, hT₂⟩ := eventually_atBot.1 (Metric.tendstoUniformlyOn_iff.1 hNG ε₀ hε₀0)
  refine ⟨δ, hδ0, max (max (max 1 T) (max (2 * b) (2 * T₁)))
    (max (-T₂) (max (2 * L) (16 * L * B' * τ * A + 1))), 2 * (K₁ + (τ * 2 + 1) * A),
    fun R hR M' hM' hMB hcore hend ↦ ?_⟩
  simp only [ge_iff_le, max_le_iff] at hR
  obtain ⟨⟨⟨hR1, hRT⟩, hRb, hRT₁⟩, hRT₂, hRL, hRB⟩ := hR
  have hR0 : 0 < R := by linarith
  have hMB' := hMB.mono fun z hz ↦ hz.trans (hB' ▸ le_max_left B 0)
  have hβ := abs_deriv_slowCutoff_le_one hR0 hL hRL
  obtain ⟨Q₂', hQ₂', hQ₂'n⟩ := exists_rightInverse_coprod_jetOperator_comp_add hQ₂ (-(2 * R))
  -- Once `R ≥ T`, the translated stabilizer vanishes below `R`.
  have hι₂' (σ : S₂) : ∀ᵐ ζ ∂stripMeasure, ζ.1 < R → translateLp (-(2 * R)) (ι₂ σ) ζ = 0 :=
    (ae_translateLp_eq_zero_of_lt_neg_sub hι₂ (-(2 * R)) σ).mono fun _ h hζ ↦ h (by linarith)
  have hGN := Φ.ae_norm_comp_sub_le ha.quasiMeasurePreserving_chart hΛ₁ hτ (M := M) hR0 hRb hRT₁
    hRT₂ hδ0.le hT₁ hT₂ hcore hend
  -- The spliced inverse is within `1 / 2` of a right inverse.
  have hest : ‖(((jetOperator p μ M').comp E.subtypeL).coprod
        (ha.endGluedStabilizer ι₁ ι₂ R)).comp (ha.endSplice Tr R M' ι₁ Q₁ Q₂' hβ) -
          ContinuousLinearMap.id ℝ _‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun η ↦ ?_
    refine (ha.norm_jetOperator_endSplice_sub_le hΛ hτ hTr hR0 hL hβ hδ0.le (by positivity) hM
      hM' hB'0 hMB' (hN.comp_measurePreserving (measurePreserving_add_strip _)) hKι.ge hι₂' hQ₁
      hK₁.ge hQ₂' (hK₂ ▸ hQ₂'n) hcore hGN η).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← hA]
    exact glue_arith hK₁0 hA0 hτ0 hR0 hδ hε₀ hRB
  obtain ⟨Q, hQ, hQn⟩ :=
    ContinuousLinearMap.exists_rightInverse_of_norm_comp_sub_id_le_half _ _ hest
  have hQ₀ := ha.norm_endSplice_le hΛ hτ0 hτ hTr hM' hB'0 hMB' hKι.ge hK₁.ge (hK₂ ▸ hQ₂'n) hβ
  rw [← hA] at hQ₀
  exact ⟨Q, hQ, hQn.trans (by linarith)⟩

/-- *Gluing a cylinder operator into the end of an operator on a domain with a band chart, for an
$`L^p` scale.* Under the hypotheses of
{name}`ConformalBandChart.IsLpScale.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`
without stabilizers: if $`D : E \to L^p(U, \mu; W)` and $`D_N` have bounded linear right inverses
{lean}`Q₁` and {lean}`Q₂`, then for every bound {lean}`B` there are $`\delta > 0`, $`R_0` and $`C`
such that for every $`R \ge R_0`, every first-order operator $`D'` on {lean}`U` whose coefficient
field $`M'` is bounded by {lean}`B`, is within $`\delta` of {lean}`M` where the height $`s` is below
$`R`, and, read along $`\varphi` with {lean}`Λ₁`, is within $`\delta` of the translate
$`N(s - 2R, t)` where $`s \ge R`, almost everywhere, has a bounded linear right inverse
$`L^p(U, \mu; W) \to E` of norm at most $`C`. So the operators obtained by gluing the cylinder into
the end along a neck of length $`2R` have right inverses bounded independently of $`R`. -/
theorem exists_forall_ge_exists_rightInverse_jetOperator_endGluing
    (hTr : ∀ x, (Tr x : Lp (V × V × V) p μ) =
      ha.lpEquiv (jetOperator p stripMeasure Λ (x : Lp (V × V × V) p stripMeasure)))
    (hΛ : MemLp Λ ∞ stripMeasure) (hτ : ∀ ζ, ‖Λ ζ‖ ≤ τ)
    (hΛ₁ : ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → Λ ζ = Λ₁ ζ)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ μ)
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (Φ.chart (s, t))).comp (Λ₁ (s, t))) G atTop
      (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {Q₁ : Lp W p μ →L[ℝ] E}
    (hQ₁ : ((jetOperator p μ M).comp E.subtypeL).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQ₂ : ((jetOperator p stripMeasure N).comp (CylinderSobolev.W1p V p).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ μ →
      (∀ᵐ z ∂μ, ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂μ, (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (Φ.chart ζ)).comp (Λ₁ ζ) - N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ Q : Lp W p μ →L[ℝ] E,
        ((jetOperator p μ M').comp E.subtypeL).comp Q = ContinuousLinearMap.id ℝ _ ∧
          ‖Q‖ ≤ C := by
  -- The zero stabilizer on the zero space.
  have h0 : ∀ σ : Unit, ∀ᵐ z ∂stripMeasure,
      (0 : Unit →L[ℝ] Lp W p stripMeasure) σ z = 0 := fun σ ↦ by
    filter_upwards [Lp.coeFn_zero W p stripMeasure] with z hz
    rw [zero_apply, hz, Pi.zero_apply]
  obtain ⟨δ, hδ, R₀, C, h⟩ := ha.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing
    hTr hΛ hτ hΛ₁ hM hN hMG hNG (ι₁ := (0 : Unit →L[ℝ] _)) (T := 0)
    (fun σ ↦ (h0 σ).mono fun z hz _ ↦ hz) (Q₁ := Q₁.prod 0) (Q₂ := Q₂.prod 0)
    (by rw [ContinuousLinearMap.coprod_zero_comp_prod_zero, hQ₁])
    (by rw [ContinuousLinearMap.coprod_zero_comp_prod_zero, hQ₂]) B
  refine ⟨δ, hδ, R₀, C, fun R hR M' hM' hMB hcore hend ↦ ?_⟩
  obtain ⟨Q, hQ, hQn⟩ := h R hR M' hM' hMB hcore hend
  refine ⟨(ContinuousLinearMap.fst ℝ _ _).comp Q, ?_, Q.opNorm_fst_comp_le.trans hQn⟩
  rw [← hQ, ha.endGluedStabilizer_zero, ContinuousLinearMap.coprod_zero_right,
    ← ContinuousLinearMap.comp_assoc]

end Gluing

end IsLpScale

/-! ### Gluing a cylinder into the end on $`W^{1,2}` -/

section GluingH1

variable {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]
  {ρ β : ℝ × ℝ → ℝ} {Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ} {τ b : ℝ}

/-- *Gluing a stabilized cylinder operator into the end of a stabilized operator on a domain with a
band chart, on $`W^{1,2}`.* Let $`\varphi` be a conformal band chart of a domain {lean}`U` of the
plane, and let $`\operatorname{Tr} : W^{1,2}(\mathbb{R} \times S^1, V) \to W^{1,2}_0(U, V)` be a
far-end transfer: on $`L^2` jets it is the transfer along $`\varphi` with a cutoff {lean}`β` whose
jet coefficient is essentially bounded and, beyond some height {lean}`b`, is that of the cutoff
$`1`. Let $`D` be a first-order operator on {lean}`U`, realized from $`W^{1,2}_0(U, V)` to
$`L^2(U, W)` through an essentially bounded coefficient field {lean}`M` on the conformal jets of the
weight {lean}`ρ`, and let $`D_N` be a first-order operator on the cylinder $`\mathbb{R} \times S^1`
with an essentially bounded coefficient field {lean}`N`. Suppose that their ends match: read along
$`\varphi`, the coefficient field of $`D` converges to $`G(t)` as $`s \to +\infty`, and $`N(s, t)`
converges to $`G(t)` as $`s \to -\infty`, uniformly in $`t`. Let $`\iota_1 : S_1 \to L^2(U)` and
$`\iota_2 : S_2 \to L^2` be bounded linear maps, the sections $`\iota_2 \sigma_2` vanishing for
$`s < -T`, and suppose that the stabilized operators $`(\xi, \sigma) \mapsto D \xi + \iota_1 \sigma`
and $`(\xi, \sigma) \mapsto D_N \xi + \iota_2 \sigma` have bounded linear right inverses {lean}`Q₁`
and {lean}`Q₂`.

Then for every bound {lean}`B` there are $`\delta > 0`, $`R_0` and $`C` such that for every
$`R \ge R_0` and every first-order operator $`D'` on {lean}`U` whose coefficient field $`M'` is
bounded by {lean}`B`, is within $`\delta` of {lean}`M` where the height $`s` is below $`R`, and,
read along $`\varphi`, is within $`\delta` of the translate $`N(s - 2R, t)` where $`s \ge R`, almost
everywhere, the stabilized operator
$`(\xi, \sigma_1, \sigma_2) \mapsto D' \xi + j_R (\sigma_1, \sigma_2)` with the glued stabilizer
$`j_R (\sigma_1, \sigma_2) = \iota_1 \sigma_1 + (\iota_2 \sigma_2)(\cdot - 2R, \cdot)`
({name}`endGluedStabilizer`) has a bounded linear right inverse of norm at most $`C`. This is
{name}`ConformalBandChart.IsLpScale.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`
for the conformal scale. -/
theorem exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing
    (hTr : ∀ x, (Tr x : Lp (V × V × V) 2 (volume.restrict U)) =
      Φ.transfer ρ β (x : Lp (V × V × V) 2 stripMeasure))
    (hβN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ stripMeasure)
    (hτ : ∀ ζ, ‖Φ.transferCoeff (V := V) ρ β ζ‖ ≤ τ)
    (hβ1 : ∀ ζ : ℝ × ℝ, b ≤ ζ.1 →
      Φ.transferCoeff (V := V) ρ β ζ = Φ.transferCoeff ρ (fun _ ↦ 1) ζ)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict U))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (Φ.chart (s, t))).comp
      (Φ.transferCoeff ρ (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict U)}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict U) →
      (∀ᵐ z ∂(volume.restrict U), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict U), (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (Φ.chart ζ)).comp (Φ.transferCoeff ρ (fun _ ↦ 1) ζ) - N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ Q : Lp W 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ × (S₁ × S₂),
        (((jetOperator 2 (volume.restrict U) M').comp
          (ConformalSobolev.H1 V U ρ).subtypeL).coprod
            (Φ.endGluedStabilizer ι₁ ι₂ R)).comp Q = ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C :=
  Φ.isLpScale_scale.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing
    (fun x ↦ by rw [hTr, transfer_apply, lpEquiv_def]) hβN hτ hβ1 hM hN hMG hNG hι₂ hQ₁ hQ₂ B

/-- *Gluing a cylinder operator into the end of an operator on a domain with a band chart, on
$`W^{1,2}`.* Let $`\varphi` be a conformal band chart of a domain {lean}`U` of the plane, and let
$`\operatorname{Tr} : W^{1,2}(\mathbb{R} \times S^1, V) \to W^{1,2}_0(U, V)` be a far-end transfer:
on $`L^2` jets it is the transfer along $`\varphi` with a cutoff {lean}`β` whose jet coefficient is
essentially bounded and, beyond some height {lean}`b`, is that of the cutoff $`1`. Let $`D` be a
first-order operator on {lean}`U`, realized from $`W^{1,2}_0(U, V)` to $`L^2(U, W)` through an
essentially bounded coefficient field {lean}`M` on the conformal jets of the weight {lean}`ρ`, and
let $`D_N` be a first-order operator on the cylinder $`\mathbb{R} \times S^1` with an essentially
bounded coefficient field {lean}`N`. Suppose that their ends match: read along $`\varphi`, the
coefficient field of $`D` converges to $`G(t)` as $`s \to +\infty`, and $`N(s, t)` converges to
$`G(t)` as $`s \to -\infty`, uniformly in $`t`. Suppose that $`D` and $`D_N` have bounded linear
right inverses {lean}`Q₁` and {lean}`Q₂`.

Then for every bound {lean}`B` there are $`\delta > 0`, $`R_0` and $`C` such that for every
$`R \ge R_0`, every first-order operator $`D'` on {lean}`U` whose coefficient field $`M'` is bounded
by {lean}`B`, is within $`\delta` of {lean}`M` where the height $`s` is below $`R`, and, read along
$`\varphi`, is within $`\delta` of the translate $`N(s - 2R, t)` where $`s \ge R`, almost
everywhere, has a bounded linear right inverse of norm at most $`C`. This is
{name}`TauCeti.ConformalBandChart.IsLpScale.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`
for the conformal scale. -/
theorem exists_forall_ge_exists_rightInverse_jetOperator_endGluing
    (hTr : ∀ x, (Tr x : Lp (V × V × V) 2 (volume.restrict U)) =
      Φ.transfer ρ β (x : Lp (V × V × V) 2 stripMeasure))
    (hβN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ stripMeasure)
    (hτ : ∀ ζ, ‖Φ.transferCoeff (V := V) ρ β ζ‖ ≤ τ)
    (hβ1 : ∀ ζ : ℝ × ℝ, b ≤ ζ.1 →
      Φ.transferCoeff (V := V) ρ β ζ = Φ.transferCoeff ρ (fun _ ↦ 1) ζ)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict U))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (Φ.chart (s, t))).comp
      (Φ.transferCoeff ρ (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {Q₁ : Lp W 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ}
    (hQ₁ : ((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V}
    (hQ₂ : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict U) →
      (∀ᵐ z ∂(volume.restrict U), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict U), (Φ.bandCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (Φ.chart ζ)).comp (Φ.transferCoeff ρ (fun _ ↦ 1) ζ) - N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ Q : Lp W 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ,
        ((jetOperator 2 (volume.restrict U) M').comp
          (ConformalSobolev.H1 V U ρ).subtypeL).comp Q = ContinuousLinearMap.id ℝ _ ∧
          ‖Q‖ ≤ C :=
  Φ.isLpScale_scale.exists_forall_ge_exists_rightInverse_jetOperator_endGluing
    (fun x ↦ by rw [hTr, transfer_apply, lpEquiv_def]) hβN hτ hβ1 hM hN hMG hNG hQ₁ hQ₂ B

end GluingH1

end ConformalBandChart

end TauCeti
