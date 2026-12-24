/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Cut
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Transfer
import scripts.DocRoles

set_option doc.verso true

/-!
# Cutting the kernel of a cylinder operator glued into the end of a PSS-plane operator

At the ends of the unit families of the pair-of-pants product and at the long-neck end of the
comparison family of multiplicative PSS, a PSS plane breaks off a Floer cylinder at its end. The
Fredholm index of the linearized operators is additive under this degeneration, and the linear part
of the argument compares the kernel of the operator glued along a long neck with the kernels of the
two pieces. This file proves the upper bound: for long necks the kernel of a cylinder operator glued
into the end of a PSS-plane operator is at most as large as the kernels of the pieces together. The
lower bound is
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Gluing.Kernel")}`TauCeti.Floer.PSSPlane.exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing`.

The setting is that of {module -checked}`TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Gluing`.
The operator $`D` of the plane acts from $`W^{1,2}(\mathbb{C}, V)` to $`L^2(\mathbb{C}, W)` through
an essentially bounded coefficient field $`M` on the conformal jets of the cylindrical weight
$`\rho` ({name}`TauCeti.Floer.PSSPlane.cylindricalWeight`), the operator $`D_N` of the cylinder
through an essentially bounded coefficient field $`N`, and their ends match along the end lift
$`\varphi(s, t) = \exp(2\pi (s + i t))`. They are stabilized by bounded linear maps
$`\iota_1 : S_1 \to L^2(\mathbb{C})` and $`\iota_2 : S_2 \to L^2`, the sections $`\iota_1 \sigma`
vanishing beyond the height $`\log \|w\| / 2\pi = T` and the sections $`\iota_2 \sigma` for
$`s < -T`. A first-order operator $`D'` on the plane whose coefficient field is close to $`M` below
the height $`R` and to the translated cylinder field $`N(s - 2R, t)` beyond it is stabilized by the
glued stabilizer $`j_R` ({name}`TauCeti.ConformalBandChart.endGluedStabilizer`).

The result is that of a domain with a conformal band chart,
{name}`TauCeti.ConformalBandChart.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le`,
for the end lift as a band chart of the plane ({name}`TauCeti.Floer.PSSPlane.endLiftBandChart`) and
the far-end transfer with the end cutoff at the height $`1`
({name}`TauCeti.Floer.PSSPlane.farEndTransfer`). Its hypotheses on the chart hold for the end lift:
it is smooth ({name}`TauCeti.Floer.PSSPlane.contDiff_endLiftBandChart_chart`), it leaves every
compact subset of the plane as $`s \to +\infty`, since $`|\varphi(s, t)| = \exp (2\pi s)`
({name}`TauCeti.Floer.PSSPlane.exists_forall_le_fst_endLiftBandChart_chart_notMem`), and on the part
$`s \ge 0` of the end the conformal scale $`r` and the weight satisfy $`r \sqrt{\rho} \ge 1`
({name}`TauCeti.Floer.PSSPlane.one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight`). Near the
pole $`r \sqrt{\rho}` tends to $`0`, which is why sections of the plane are read along the end lift
only with a cutoff vanishing there.

## Main results

* {forward}`TauCeti.Floer.PSSPlane.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le`:
  for long necks the kernel of the stabilized glued operator is finite-dimensional, of dimension at
  most $`\dim E_1 + \dim E_2`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Chapter 10,
  on linear gluing and the kernel of the glued operator through cutting.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory
open TauCeti.Complex (realChart)
open scoped ENNReal Topology

namespace TauCeti.Floer.PSSPlane

open StripSobolev

variable {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]

/-- *The kernel of a cylinder operator glued into the end of a PSS-plane operator is at most as
large as the kernels of the pieces.* Let $`D` be a first-order operator on the plane, realized from
$`W^{1,2}(\mathbb{C}, V)` to $`L^2(\mathbb{C}, W)` through an essentially bounded coefficient field
{lean}`M` on the conformal jets of the cylindrical weight, and let $`D_N` be a first-order operator
on the cylinder $`\mathbb{R} \times S^1` with an essentially bounded coefficient field {lean}`N`.
Suppose that their ends match: read along the end lift $`\varphi(s, t) = \exp(2\pi (s + i t))`, the
coefficient field of $`D` converges to $`G(t)` as $`s \to +\infty`, and $`N(s, t)` converges to
$`G(t)` as $`s \to -\infty`, uniformly in $`t`. Let $`\iota_1 : S_1 \to L^2(\mathbb{C})` and
$`\iota_2 : S_2 \to L^2` be bounded linear maps, the sections $`\iota_1 \sigma_1` vanishing beyond
the height $`\log \|w\| / 2\pi = T` and the sections $`\iota_2 \sigma_2` for $`s < -T`, such that
the stabilized operators $`A_1 (\xi, \sigma) = D \xi + \iota_1 \sigma` and
$`A_2 (\xi, \sigma) = D_N \xi + \iota_2 \sigma` have bounded linear right inverses and
finite-dimensional kernels $`E_1` and $`E_2`.

Then there are $`\delta > 0` and $`R_0` such that for every $`R \ge R_0` and every first-order
operator $`D'` on the plane whose essentially bounded coefficient field $`M'` is within $`\delta` of
{lean}`M` where the height $`\log \|w\| / 2\pi` is below $`R` and, read along $`\varphi`, within
$`\delta` of the translate $`N(s - 2R, t)` where $`s \ge R`, almost everywhere, the kernel $`E'` of
the stabilized operator $`(\xi, \sigma_1, \sigma_2) \mapsto D' \xi + j_R (\sigma_1, \sigma_2)` with
the glued stabilizer
$`j_R (\sigma_1, \sigma_2) = \iota_1 \sigma_1 + (\iota_2 \sigma_2)(\cdot - 2R, \cdot)`
({name}`TauCeti.ConformalBandChart.endGluedStabilizer`) is finite-dimensional, with
$`\dim E' \le \dim E_1 + \dim E_2`. -/
theorem exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict (univ : Set (ℝ × ℝ))))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (realChart positive.cylindricalEndLift (s, t))).comp
      (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ)))}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
      T < (endLiftCoord z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod ι₁).comp Q₁ =
        ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ (((jetOperator 2 stripMeasure N).comp
      (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker] :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict (univ : Set (ℝ × ℝ))) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
        (endLiftCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (realChart positive.cylindricalEndLift ζ)).comp
            (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      FiniteDimensional ℝ (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M').comp
        (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
          (endLiftBandChart.endGluedStabilizer ι₁ ι₂ R)).ker ∧
      Module.finrank ℝ (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M').comp
        (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
          (endLiftBandChart.endGluedStabilizer ι₁ ι₂ R)).ker ≤
        Module.finrank ℝ (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
          (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod ι₁).ker +
          Module.finrank ℝ (((jetOperator 2 stripMeasure N).comp
            (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V)
  simpa only [endLiftBandChart_chart, endLiftBandChart_bandCoord, endBandCoord_apply] using
    endLiftBandChart.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le
      continuous_cylindricalWeight.measurable contDiff_endLiftBandChart_chart
      (fun K _ hK ↦ exists_forall_le_fst_endLiftBandChart_chart_notMem K hK)
      coe_farEndTransfer (memLp_transferCoeff_endCutoff 1) (hτ 1)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      (fun _ hζ ↦ one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight (by linarith)) hM hN
      (by simpa only [endLiftBandChart_chart] using hMG) hNG
      (by simpa only [endLiftBandChart_bandCoord, endBandCoord_apply] using hι₁) hι₂ hQ₁ hQ₂

end TauCeti.Floer.PSSPlane
