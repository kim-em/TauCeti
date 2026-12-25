/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.SphereFibres
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Complex
public import TauCeti.MeasureTheory.Measure.HermitianPlace.Quadric
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Measure.Haar.Basic
import TauCeti.MeasureTheory.Measure.Haar.Unique
import scripts.DocRoles

set_option doc.verso true

/-!
# Sphere-fibre disintegration at the complex hermitian place

Reparametrizes the sphere-fibre disintegration kernel {name}`Matrix.unitaryGroupOf.sphereKernel` on
$`\mathbb{C}^{\kappa}` by the skew-adjoint scalars $`\beta \in i\mathbb{R}` via
$`\beta \mapsto 2 \cdot \operatorname{Im} \beta`, matching {name}`TauCeti.HermitianPlace.complex`
where $`\delta^{-1}(\beta) = 2 \cdot \operatorname{Im} \beta`.

For $`1 < \#\kappa` and a right-invariant probability measure $`\mu` on $`U(\kappa)` equipped with
an opens-measurable σ-algebra, the rescaled kernel $`\operatorname{complexSphereKernel}(\mu, k)`
satisfies {name}`TauCeti.HermitianPlace.IsDisintegration` for
{name}`TauCeti.HermitianPlace.complex` along $`1` with respect to
{name (full := MeasureTheory.MeasureSpace.volume)}`volume` and gives every sup-norm
closed ball centered at zero of radius $`R` mass at most
$`\frac{2 \pi^{\#\kappa} (\#\kappa R^2)^{\#\kappa - 1}}{(\#\kappa - 1)!} \cdot \mu(\operatorname{univ})`.
Taking $`\mu` to be the Haar probability measure on $`U(\kappa)` yields
{forward}`TauCeti.HermitianPlace.exists_isDisintegration_complex_one`.

## Main definitions and results

* {forward}`MeasureTheory.Measure.complexSphereKernel`: reparametrization of
  $`2 \cdot \operatorname{sphereKernel}(\mu, k)` by {lean}`skewAdjoint ℂ`
  ($`\beta \mapsto 2 \cdot \operatorname{Im} \beta`).
* {forward}`MeasureTheory.Measure.complexSphereKernel_closedBall_le`: upper bound on the mass of a
  sup-norm closed ball centered at zero under $`\operatorname{complexSphereKernel}(\mu, k)(\beta)`,
  proportional to $`\mu(\operatorname{univ})`.
* {forward}`MeasureTheory.Measure.isDisintegration_complexSphereKernel`: for $`1 < \#\kappa`
  and a right-invariant probability measure $`\mu` on $`U(\kappa)` equipped with an opens-measurable
  σ-algebra, $`\operatorname{complexSphereKernel}(\mu, k)` disintegrates Lebesgue measure on
  $`\mathbb{C}^{\kappa}` along $`1` at {name}`TauCeti.HermitianPlace.complex`.
* {forward}`TauCeti.HermitianPlace.exists_isDisintegration_complex_one`: existence of an s-finite
  kernel disintegrating Lebesgue measure on $`\mathbb{C}^{\kappa}` ($`\#\kappa \ge 2`) along $`1` at
  {name}`TauCeti.HermitianPlace.complex` with the box mass bound
  $`\frac{2 \pi^{\#\kappa} (\#\kappa R^2)^{\#\kappa - 1}}{(\#\kappa - 1)!}`.

## Provenance

Adapted from the source's lemma bounding the disintegration by the sphere density in
[src/Lib/DiscreteSeries/Bruhat/SphereFibres.lean][SphereFibres] of grh-lean
(https://github.com/lsernau/grh-lean, revision [72fead1][grhlean-72fead1], Apache 2.0, Copyright
2026 Anthropic, PBC), built directly on {name}`Matrix.unitaryGroupOf.sphereKernel` and generalized
to any right-invariant probability measure on $`U(\kappa)` equipped with an opens-measurable
σ-algebra.

[SphereFibres]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Bruhat/SphereFibres.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped Matrix Nat NNReal ENNReal

namespace MeasureTheory.Measure

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Reparametrization of $`2 \cdot \operatorname{sphereKernel}(\mu, k)` by the skew-adjoint scalars
$`\beta \in i\mathbb{R}` via $`\beta \mapsto 2 \cdot \operatorname{Im} \beta`, matching
{name}`TauCeti.HermitianPlace.complex` where
$`\delta^{-1}(\beta) = 2 \cdot \operatorname{Im} \beta`. -/
noncomputable def complexSphereKernel [MeasurableSpace (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ))]
    (μ : Measure (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ))) (k : κ) :
    Kernel (skewAdjoint ℂ) (κ → ℂ) :=
  ((Matrix.unitaryGroupOf.sphereKernel μ k).comap (fun β : skewAdjoint ℂ ↦ 2 * (β : ℂ).im)
    (by fun_prop)).withDensity fun _ _ ↦ 2

instance isSFiniteKernel_complexSphereKernel
    [MeasurableSpace (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ))]
    (μ : Measure (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ))) (k : κ) :
    IsSFiniteKernel (μ.complexSphereKernel k) :=
  Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.ofNat_ne_top

/-- Evaluation of {lean}`μ.complexSphereKernel k` at $`\beta \in i\mathbb{R}`: it is
$`2 \cdot \operatorname{sphereKernel}(\mu, k)(2 \cdot \operatorname{Im} \beta)`. -/
@[simp]
theorem complexSphereKernel_apply [MeasurableSpace (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ))]
    (μ : Measure (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ))) (k : κ) (β : skewAdjoint ℂ) :
    μ.complexSphereKernel k β =
      (2 : ℝ≥0∞) • Matrix.unitaryGroupOf.sphereKernel μ k (2 * (β : ℂ).im) := by
  rw [complexSphereKernel, Kernel.withDensity_apply _ measurable_const, withDensity_const,
    Kernel.comap_apply]

/-- *Closed-ball mass bound for {name}`complexSphereKernel`.* For any measure {lean}`μ` on
$`U(\kappa)`, every fibre {lean}`μ.complexSphereKernel k β` gives the sup-norm closed ball centered
at zero of radius {lean}`R` mass at most
$`\frac{2 \pi^{m} (m R^2)^{m - 1}}{(m - 1)!} \cdot \mu(\operatorname{univ})`, where $`m` =
{lean}`Fintype.card κ`. -/
theorem complexSphereKernel_closedBall_le
    [MeasurableSpace (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ))]
    (μ : Measure (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ))) (k : κ) (β : skewAdjoint ℂ) (R : ℝ) :
    μ.complexSphereKernel k β (Metric.closedBall 0 R) ≤
      ENNReal.ofReal (2 * π ^ Fintype.card κ * (Fintype.card κ * R ^ 2) ^ (Fintype.card κ - 1) /
        (Fintype.card κ - 1)!) * μ univ := by
  rw [complexSphereKernel_apply, smul_apply, smul_eq_mul, mul_assoc (2 : ℝ),
    mul_div_assoc (2 : ℝ), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc]
  gcongr
  exact Matrix.unitaryGroupOf.sphereKernel_closedBall_le μ k (2 * (β : ℂ).im) R

/-- *Sphere-fibre disintegration at {name}`TauCeti.HermitianPlace.complex`.* For
{lean}`1 < Fintype.card κ` and a right-invariant probability measure {lean}`μ` on $`U(\kappa)`
equipped with an opens-measurable σ-algebra, {lean}`μ.complexSphereKernel k` disintegrates Lebesgue
measure on $`\mathbb{C}^{\kappa}` along the standard hermitian form $`1` at the complex place. -/
theorem isDisintegration_complexSphereKernel
    [MeasurableSpace (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ))]
    [OpensMeasurableSpace (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ))]
    (μ : Measure (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ))) [IsProbabilityMeasure μ]
    [μ.IsMulRightInvariant] (hκ : 1 < Fintype.card κ) (k : κ) :
    TauCeti.HermitianPlace.complex.IsDisintegration (1 : Matrix κ κ ℂ) volume
      (μ.complexSphereKernel k) := by
  refine ⟨fun f β ↦ ?_, fun f ↦ ?_, fun f hf ↦ ?_⟩
  · have : IsFiniteMeasure (Matrix.unitaryGroupOf.sphereKernel μ k (2 * (β : ℂ).im)) := by
      rw [Matrix.unitaryGroupOf.sphereKernel_apply]
      exact Measure.smul_finite _ ENNReal.ofReal_ne_top
    have : IsFiniteMeasure (μ.complexSphereKernel k β) := by
      rw [complexSphereKernel_apply]
      exact Measure.smul_finite _ ENNReal.ofNat_ne_top
    exact BoundedContinuousFunction.lintegral_lt_top_of_nnreal _ f.toBoundedContinuousFunction
  · simp_rw [complexSphereKernel_apply, lintegral_smul_measure, smul_eq_mul]
    exact (ENNReal.continuous_const_mul ENNReal.ofNat_ne_top).comp
      ((Matrix.unitaryGroupOf.continuous_lintegral_sphereKernel μ k f.continuous).comp
        (continuous_const.mul (Complex.continuous_im.comp continuous_subtypeVal)))
  · have hform (x : κ → ℂ) :
        star x ⬝ᵥ (1 : Matrix κ κ ℂ) *ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
      simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow]
    simp_rw [hform]
    have hemb : MeasurableEmbedding TauCeti.HermitianPlace.imaginaryAxisEquiv :=
      TauCeti.HermitianPlace.imaginaryAxisEquiv.toHomeomorph.measurableEmbedding
    rw [Matrix.unitaryGroupOf.lintegral_eq_lintegral_sphereKernel μ hκ k
        (F := fun p : ℝ × (κ → ℂ) ↦ f ((p.1 : ℂ), p.2))
        (hf.comp (Complex.continuous_ofReal.measurable.prodMap measurable_id)),
      TauCeti.HermitianPlace.complex_ν, hemb.lintegral_map]
    have hmul : ∫⁻ r : ℝ, ∫⁻ x, f ((r : ℂ), x) ∂Matrix.unitaryGroupOf.sphereKernel μ k r =
        2 * ∫⁻ t : ℝ, ∫⁻ x, f (((2 * t : ℝ) : ℂ), x)
          ∂Matrix.unitaryGroupOf.sphereKernel μ k (2 * t) := by
      simpa [smul_eq_mul, mul_inv_cancel_left₀ (two_ne_zero (α := ℝ))] using
        Measure.lintegral_comp_inv_smul (volume : Measure ℝ)
          (fun t : ℝ ↦ ∫⁻ x, f (((2 * t : ℝ) : ℂ), x)
            ∂Matrix.unitaryGroupOf.sphereKernel μ k (2 * t)) two_ne_zero
    rw [hmul, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    refine lintegral_congr fun t ↦ ?_
    have hδ : (↑TauCeti.HermitianPlace.complex.δ⁻¹ : ℂ) *
        (TauCeti.HermitianPlace.imaginaryAxisEquiv t : ℂ) = ((2 * t : ℝ) : ℂ) := by
      rw [Units.val_inv_eq_inv_val, TauCeti.HermitianPlace.coe_complex_δ,
        TauCeti.HermitianPlace.coe_imaginaryAxisEquiv]
      field_simp [Complex.I_ne_zero]
      simp
    have him : (TauCeti.HermitianPlace.imaginaryAxisEquiv t : ℂ).im = t := by
      simp [TauCeti.HermitianPlace.coe_imaginaryAxisEquiv]
    rw [complexSphereKernel_apply, lintegral_smul_measure, smul_eq_mul, hδ, him]

end MeasureTheory.Measure

namespace TauCeti.HermitianPlace

/-- *Existence of the sphere-fibre disintegration with box bound over $`\mathbb{C}`.* For
$`1 < \#\kappa`, there exists an s-finite kernel $`l` of type {lean}`Kernel (skewAdjoint ℂ) (κ → ℂ)`
disintegrating Lebesgue measure on $`\mathbb{C}^{\kappa}` along $`1` at
{name}`TauCeti.HermitianPlace.complex` such that every fibre $`l \beta` assigns to the box
$`\{y \mid \forall i,\ \|y(i)\| \le R\}` mass at most
$`\frac{2 \pi^{\#\kappa} (\#\kappa R^2)^{\#\kappa - 1}}{(\#\kappa - 1)!}`. -/
theorem exists_isDisintegration_complex_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hκ : 1 < Fintype.card κ) :
    ∃ l : Kernel (skewAdjoint ℂ) (κ → ℂ), IsSFiniteKernel l ∧
      complex.IsDisintegration (1 : Matrix κ κ ℂ) volume l ∧
      ∀ (β : skewAdjoint ℂ) (R : ℝ), l β {y : κ → ℂ | ∀ i : κ, ‖y i‖ ≤ R} ≤
        ENNReal.ofReal (2 * π ^ Fintype.card κ * (Fintype.card κ * R ^ 2) ^ (Fintype.card κ - 1) /
          (Fintype.card κ - 1)!) := by
  have : Nonempty κ := Fintype.card_pos_iff.mp (zero_lt_one.trans hκ)
  let k : κ := Classical.arbitrary κ
  let _ : MeasurableSpace (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ)) := borel _
  have : BorelSpace (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ)) := ⟨rfl⟩
  have : CompactSpace (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ)) :=
    isCompact_iff_compactSpace.mp (Matrix.unitaryGroupOf_one (n := κ) (R := ℂ) ▸
      Matrix.GeneralLinearGroup.isCompact_unitarySubgroup)
  let μ : Measure (Matrix.unitaryGroupOf (1 : Matrix κ κ ℂ)) := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_haarMeasure_top
  have : μ.IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure μ
  refine ⟨μ.complexSphereKernel k, inferInstance,
    μ.isDisintegration_complexSphereKernel hκ k, fun β R ↦ ?_⟩
  have hbox : {y : κ → ℂ | ∀ i : κ, ‖y i‖ ≤ R} = Metric.closedBall (0 : κ → ℂ) R := by
    ext y; simp [closedBall_pi']
  rw [hbox]
  simpa only [measure_univ, mul_one] using μ.complexSphereKernel_closedBall_le k β R

end TauCeti.HermitianPlace
