/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Cut
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Transfer
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction
import scripts.DocRoles

set_option doc.verso true

/-!
# Cutting the kernel of a cylinder operator glued into an end of a pair-of-pants operator

At the boundary of a one-dimensional moduli space of Floer pairs of pants, a pair of pants breaks
off a Floer cylinder at one of its three ends. The Fredholm index of the linearized operator is
additive under this degeneration, and the linear part of the argument compares the kernel of the
operator glued along a long neck with the kernels of the two pieces. This file proves the upper
bound: for long necks the kernel of the glued operator is at most as large as the kernels of the
pieces together.

The setting is that of
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing`. The operator $`D`
of the pair of pants $`S = \mathbb{C} \setminus \{0, 1\}` acts from $`W^{1,2}_0(S, V)` to
$`L^2(S, W)` through an essentially bounded coefficient field $`M`, the operator $`D_N` of the
cylinder $`\mathbb{R} \times S^1` through an essentially bounded coefficient field $`N`, and their
ends match at the end $`q`. They are stabilized by bounded linear maps $`\iota_1 : S_1 \to L^2(S)`
and $`\iota_2 : S_2 \to L^2`, with kernels $`E_1` and $`E_2` of the stabilized operators
$`A_1 (\xi, \sigma) = D \xi + \iota_1 \sigma` and $`A_2 (\xi, \sigma) = D_N \xi + \iota_2 \sigma`. A
first-order operator $`D'` on $`S` whose coefficient field is close to $`M` below the height $`R` of
the end $`q` and to the translated cylinder field $`N(s - 2R, t)` beyond it is stabilized by the
glued stabilizer $`j_R` ({name}`TauCeti.ConformalBandChart.endGluedStabilizer`), with kernel $`E'`
of $`A' (\xi, \sigma_1, \sigma_2) = D' \xi + j_R (\sigma_1, \sigma_2)`.

The result is that of a domain with a conformal band chart,
{name}`TauCeti.ConformalBandChart.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le`,
which cuts an element of $`E'` into a piece on $`S` and a piece on the cylinder read along the end
chart, for the positive end chart of $`q` as a band chart
({name}`TauCeti.Floer.positiveEndBandChart`) and the far-end transfer
({name}`TauCeti.Floer.farEndTransfer`). Its hypotheses on the chart hold for the end chart: it is
smooth ({name}`TauCeti.Floer.contDiff_positiveEndBandChart_chart`), it leaves every compact subset
of $`S` as $`|s| \to \infty`
({name}`TauCeti.Floer.exists_forall_le_abs_positiveEndBandChart_chart_notMem`), and its conformal
scale $`r` and the cylindrical weight satisfy $`r \sqrt{\rho} \ge 2\pi` on the whole end
({name}`TauCeti.Floer.two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight`).

The reverse inequality comes from pregluing the kernels of the pieces
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.Kernel")}`TauCeti.Floer.exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing`,
in {module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.Kernel`); together
they make the index additive when a cylinder is glued into an end.

## Main results

* {forward}`TauCeti.Floer.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le`: for long
  necks the kernel of the stabilized glued operator is finite-dimensional, of dimension at most
  $`\dim E_1 + \dim E_2`.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Chapter 10,
  on linear gluing and the kernel of the glued operator through cutting.
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture Module
open scoped ENNReal Topology

namespace TauCeti.Floer

open StripSobolev

variable {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]

/-- *The kernel of a cylinder operator glued into an end of a pair-of-pants operator is at most as
large as the kernels of the pieces.* Let $`D` be a first-order operator on the pair of pants
$`S = \mathbb{C} \setminus \{0, 1\}`, realized from $`W^{1,2}_0(S, V)` to $`L^2(S, W)` through an
essentially bounded coefficient field {lean}`M` on the conformal jets of the cylindrical weight, and
let $`D_N` be a first-order operator on the cylinder $`\mathbb{R} \times S^1` with an essentially
bounded coefficient field {lean}`N`. Suppose that their ends match at the end {lean}`q` of $`S`:
read along the positive end chart $`\varphi'_q`, the coefficient field of $`D` converges to $`G(t)`
as $`s \to +\infty`, and $`N(s, t)` converges to $`G(t)` as $`s \to -\infty`, uniformly in $`t`. Let
$`\iota_1 : S_1 \to L^2(S)` and $`\iota_2 : S_2 \to L^2` be bounded linear maps, the sections
$`\iota_1 \sigma_1` vanishing beyond the height {lean}`T` of the end {lean}`q` and the sections
$`\iota_2 \sigma_2` for $`s < -T`, such that the stabilized operators
$`A_1 (\xi, \sigma) = D \xi + \iota_1 \sigma` and $`A_2 (\xi, \sigma) = D_N \xi + \iota_2 \sigma`
have bounded linear right inverses and finite-dimensional kernels $`E_1` and $`E_2`.

Then there are $`\delta > 0` and $`R_0` such that for every $`R \ge R_0` and every first-order
operator $`D'` on $`S` whose essentially bounded coefficient field $`M'` is within $`\delta` of
{lean}`M` where the height on the end {lean}`q` is below $`R` and, read along $`\varphi'_q`, within
$`\delta` of the translate $`N(s - 2R, t)` where $`s \ge R`, almost everywhere, the kernel $`E'` of
the stabilized operator $`(\xi, \sigma_1, \sigma_2) \mapsto D' \xi + j_R (\sigma_1, \sigma_2)` with
the glued stabilizer
$`j_R (\sigma_1, \sigma_2) = \iota_1 \sigma_1 + (\iota_2 \sigma_2)(\cdot - 2R, \cdot)`
({name}`TauCeti.ConformalBandChart.endGluedStabilizer`) is finite-dimensional, with
$`\dim E' \le \dim E_1 + \dim E_2`. -/
theorem exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le (q : Puncture)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (volume.restrict thricePuncturedSphereReal))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart q (s, t))).comp
      ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T < (positiveEndCoord q z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ
      (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker] :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict thricePuncturedSphereReal) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
        (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      FiniteDimensional ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
          ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)).ker ∧
      finrank ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
          ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)).ker ≤
        finrank ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
          (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
            ι₁).ker +
          finrank ℝ
            (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod
              ι₂).ker := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V) q
  simpa only [positiveEndBandChart_chart, positiveEndBandChart_bandCoord, endBandCoord_apply] using
    (positiveEndBandChart q).exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le
      measurable_cylindricalWeight (contDiff_positiveEndBandChart_chart q)
      (fun _ ↦ exists_forall_le_fst_positiveEndBandChart_chart_notMem q)
      (coe_farEndTransfer q) (memLp_transferCoeff_endCutoff q le_rfl) (hτ 1 le_rfl)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      (fun ζ _ ↦ one_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ) hM hN
      (by simpa only [positiveEndBandChart_chart] using hMG) hNG
      (by simpa only [positiveEndBandChart_bandCoord, endBandCoord_apply] using hι₁) hι₂ hQ₁ hQ₂

end TauCeti.Floer
