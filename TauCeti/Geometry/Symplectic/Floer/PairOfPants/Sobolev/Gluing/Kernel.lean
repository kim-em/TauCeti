/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Kernel
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernels of a cylinder operator glued into an end of a pair-of-pants operator

At the boundary of a one-dimensional moduli space of Floer pairs of pants, a pair of pants breaks
off a Floer cylinder at one of its three ends, and gluing reverses the breaking. The glued solutions
near a broken configuration are parametrized by the kernels of the linearized operators of the
pieces, through the gluing map of the stabilized kernels
({name}`TauCeti.ConformalBandChart.endGluingKerMap`). This file proves, for first-order operators on
the pair of pants $`S = \mathbb{C} \setminus \{0, 1\}` into one of whose ends the operator of a
cylinder is glued, that this map is injective for long necks, so that the kernel of the glued
operator is at least as large as the kernels of the pieces together.

The setting is that of {module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing`. The
operator $`D` of the pair of pants acts from $`W^{1,2}_0(S, V)` to $`L^2(S, W)` through an
essentially bounded coefficient field $`M`, the operator $`D_N` of the cylinder through an
essentially bounded coefficient field $`N`, and their ends match at the end $`q`. They are
stabilized by bounded linear maps $`\iota_1 : S_1 \to L^2(S)` and $`\iota_2 : S_2 \to L^2`, the
sections $`\iota_2 \sigma` vanishing for $`s < -T`, with finite-dimensional kernels $`E_1` and
$`E_2` of the stabilized operators $`(\xi, \sigma) \mapsto D \xi + \iota_1 \sigma` and
$`(\xi, \sigma) \mapsto D_N \xi + \iota_2 \sigma`. A first-order operator $`D'` on $`S` whose
coefficient field is close to $`M` below the height $`R` of the end $`q` and to the translated
cylinder field $`N(s - 2R, t)` beyond it is stabilized by the glued stabilizer $`j_R`
({name}`TauCeti.ConformalBandChart.endGluedStabilizer`), with kernel $`E'`.

Both results are those of a domain with a conformal band chart,
{name}`TauCeti.ConformalBandChart.exists_forall_ge_forall_endGluingKerMap_injective` and
{name}`TauCeti.ConformalBandChart.exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing`,
for the positive end chart of $`q` ({name}`TauCeti.Floer.positiveEndBandChart`) and the far-end
transfer with the end cutoff at the height $`1` ({name}`TauCeti.Floer.farEndTransfer`). On the end
chart the conformal scale $`r` and the cylindrical weight satisfy $`r \sqrt{\rho} \ge 2\pi`
({name}`TauCeti.Floer.two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight`), so the
transfer with the cutoff $`1` loses at most a factor $`2`.

The reverse inequality, which makes the gluing map an isomorphism and the index additive, needs the
cutting of the kernel of the glued operator into pieces on the pair of pants and on the cylinder; it
is in {module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.Cut`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.Cut")}`TauCeti.Floer.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le`).

## Main results

* {forward}`TauCeti.Floer.exists_forall_ge_forall_endGluingKerMap_injective`: the gluing map is
  injective for long necks and uniformly bounded right inverses.
* {forward}`TauCeti.Floer.exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing`: for long
  necks the kernel of the stabilized glued operator has dimension at least $`\dim E_1 + \dim E_2`.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Chapter 10,
  on linear gluing and the kernel of the glued operator through pregluing.
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
open scoped ENNReal Topology

namespace TauCeti.Floer

open StripSobolev

variable {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]

/-- *The gluing map at an end is injective for long necks.* Let $`D` be a first-order operator on
the pair of pants $`S = \mathbb{C} \setminus \{0, 1\}`, realized from $`W^{1,2}_0(S, V)` to
$`L^2(S, W)` through an essentially bounded coefficient field {lean}`M` on the conformal jets of the
cylindrical weight, and let $`D_N` be a first-order operator on the cylinder
$`\mathbb{R} \times S^1` with an essentially bounded coefficient field {lean}`N`, whose ends match
at the end {lean}`q` of $`S`: read along the positive end chart $`\varphi'_q`, the coefficient field
of $`D` converges to $`G(t)` as $`s \to +\infty`, and $`N(s, t)` converges to $`G(t)` as
$`s \to -\infty`, uniformly in $`t`. Let $`\iota_1 : S_1 \to L^2(S)` and $`\iota_2 : S_2 \to L^2` be
bounded linear maps, the sections $`\iota_2 \sigma_2` vanishing for $`s < -T`, and suppose that the
kernels $`E_1` and $`E_2` of the stabilized operators
$`(\xi, \sigma) \mapsto D \xi + \iota_1 \sigma` and
$`(\xi, \sigma) \mapsto D_N \xi + \iota_2 \sigma` are finite-dimensional.

Then for every bound {lean}`B` and every bound {lean}`C` there are $`\delta > 0` and $`R_0` such
that for every $`R \ge R_0` and every first-order operator $`D'` on $`S` whose coefficient field
$`M'` is bounded by {lean}`B`, is within $`\delta` of {lean}`M` where the height $`s` on the end
{lean}`q` is below $`R`, and, read along $`\varphi'_q`, is within $`\delta` of the translate
$`N(s - 2R, t)` where $`s \ge R`, almost everywhere, the gluing map $`E_1 \times E_2 \to E'`
({name}`TauCeti.ConformalBandChart.endGluingKerMap`) along the far-end transfer
{name}`TauCeti.Floer.farEndTransfer`, into the kernel $`E'` of the stabilized operator
$`(\xi, \sigma_1, \sigma_2) \mapsto D' \xi + j_R (\sigma_1, \sigma_2)`, along any right inverse of
norm at most {lean}`C`, is injective. Right inverses bounded independently of $`R` exist when the
stabilized pieces are onto
({name}`exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`). -/
theorem exists_forall_ge_forall_endGluingKerMap_injective (q : Puncture)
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
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    [FiniteDimensional ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ (((jetOperator 2 stripMeasure N).comp
      (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker]
    (B C : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict thricePuncturedSphereReal) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
        (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∀ (Q : Lp W 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator 2
          (volume.restrict thricePuncturedSphereReal) M').comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
              ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → Function.Injective
          ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N hQ) := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V) q
  simpa only [positiveEndBandChart_chart, positiveEndBandChart_bandCoord, endBandCoord_apply] using
    (positiveEndBandChart q).exists_forall_ge_forall_endGluingKerMap_injective
    (coe_farEndTransfer q) (memLp_transferCoeff_endCutoff q le_rfl) (hτ 1 le_rfl)
    (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
    (fun ζ _ ↦ one_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ) hM hN
    (by simpa only [positiveEndBandChart_chart] using hMG) hNG hι₂ B C

variable [CompleteSpace W] in
/-- *The kernel of the glued operator contains a copy of the kernels of the pieces.* Under the
hypotheses of {name}`exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`, suppose
that the kernels $`E_1` and $`E_2` of the stabilized operators of the pair of pants and of the
cylinder are finite-dimensional. Then for every bound {lean}`B` there are $`\delta > 0` and $`R_0`
such that for every $`R \ge R_0` and every $`D'` as there whose stabilized operator
$`(\xi, \sigma_1, \sigma_2) \mapsto D' \xi + j_R (\sigma_1, \sigma_2)` has a finite-dimensional
kernel $`E'`, $`\dim E_1 + \dim E_2 \le \dim E'`: the gluing map along a right inverse bounded
independently of $`R` is injective ({name}`exists_forall_ge_forall_endGluingKerMap_injective`). -/
theorem exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing (q : Puncture)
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
    [FiniteDimensional ℝ (((jetOperator 2 stripMeasure N).comp
      (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker]
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict thricePuncturedSphereReal) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
        (positiveEndCoord q z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      FiniteDimensional ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
          ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)).ker →
      Module.finrank ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
          (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
            ι₁).ker +
        Module.finrank ℝ (((jetOperator 2 stripMeasure N).comp
          (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker ≤
      Module.finrank ℝ (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
          ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)).ker := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V) q
  simpa only [positiveEndBandChart_chart, positiveEndBandChart_bandCoord, endBandCoord_apply] using
    (positiveEndBandChart q).exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing
    (coe_farEndTransfer q) (memLp_transferCoeff_endCutoff q le_rfl) (hτ 1 le_rfl)
    (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
    (fun ζ _ ↦ one_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ) hM hN
    (by simpa only [positiveEndBandChart_chart] using hMG) hNG hι₂ hQ₁ hQ₂ B

end TauCeti.Floer
