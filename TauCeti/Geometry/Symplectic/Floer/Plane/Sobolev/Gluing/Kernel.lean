/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Kernel
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Transfer
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernels of a cylinder operator glued into the end of a PSS-plane operator

At the ends of the unit families of the pair-of-pants product and at the long-neck end of the
comparison family of multiplicative PSS, a PSS plane breaks off a Floer cylinder at its end, and
gluing reverses the breaking. The glued planes near a broken configuration are parametrized by the
kernels of the linearized operators of the pieces, through the gluing map of the stabilized kernels
({name}`TauCeti.ConformalBandChart.endGluingKerMap`). This file proves, for first-order operators on
the plane into whose end the operator of a cylinder is glued, that this map is injective for long
necks, so that the kernel of the glued operator is at least as large as the kernels of the pieces
together.

The setting is that of {module -checked}`TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Gluing`.
The operator $`D` of the plane acts from $`W^{1,2}(\mathbb{C}, V)` to $`L^2(\mathbb{C}, W)` through
an essentially bounded coefficient field $`M` on the conformal jets of the cylindrical weight
$`\rho` ({name}`TauCeti.Floer.PSSPlane.cylindricalWeight`), the operator $`D_N` of the cylinder
through an essentially bounded coefficient field $`N`, and their ends match along the end lift
$`\varphi(s, t) = \exp(2\pi (s + i t))`. They are stabilized by bounded linear maps
$`\iota_1 : S_1 \to L^2(\mathbb{C})` and $`\iota_2 : S_2 \to L^2`, the sections $`\iota_2 \sigma`
vanishing for $`s < -T`, with finite-dimensional kernels $`E_1` and $`E_2` of the stabilized
operators $`(\xi, \sigma) \mapsto D \xi + \iota_1 \sigma` and
$`(\xi, \sigma) \mapsto D_N \xi + \iota_2 \sigma`. A first-order operator $`D'` on the plane whose
coefficient field is close to $`M` below the height $`\log \|w\| / 2\pi = R` and to the translated
cylinder field $`N(s - 2R, t)` beyond it is stabilized by the glued stabilizer $`j_R`
({name}`TauCeti.ConformalBandChart.endGluedStabilizer`), with kernel $`E'`.

Both results are those of a domain with a conformal band chart,
{name}`TauCeti.ConformalBandChart.exists_forall_ge_forall_endGluingKerMap_injective` and
{name}`TauCeti.ConformalBandChart.exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing`,
for the end lift as a band chart of the plane ({name}`TauCeti.Floer.PSSPlane.endLiftBandChart`) and
the far-end transfer with the end cutoff at the height $`1`
({name}`TauCeti.Floer.PSSPlane.farEndTransfer`), whose jet coefficient is that of the cutoff $`1`
beyond the height $`2` ({name}`TauCeti.Floer.PSSPlane.transferCoeff_endCutoff_of_add_one_le`). Near
the pole the conformal scale $`r` of the end lift tends to $`0` while the weight stays bounded, but
on the part $`s \ge 0` of the end $`r \sqrt{\rho} \ge 1`
({name}`TauCeti.Floer.PSSPlane.one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight`), so the
transfer with the cutoff $`1` loses at most a factor $`2` where the cylinder piece of the pregluing
lives.

## Main results

* {forward}`TauCeti.Floer.PSSPlane.exists_forall_ge_forall_endGluingKerMap_injective`: the gluing
  map is injective for long necks and uniformly bounded right inverses.
* {forward}`TauCeti.Floer.PSSPlane.exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing`:
  for long necks the kernel of the stabilized glued operator has dimension at least
  $`\dim E_1 + \dim E_2`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Chapter 10,
  on linear gluing and the kernel of the glued operator through pregluing.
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

/-- *The gluing map at the end of a PSS plane is injective for long necks.* Let $`D` be a
first-order operator on the plane, realized from $`W^{1,2}(\mathbb{C}, V)` to $`L^2(\mathbb{C}, W)`
through an essentially bounded coefficient field {lean}`M` on the conformal jets of the cylindrical
weight, and let $`D_N` be a first-order operator on the cylinder $`\mathbb{R} \times S^1` with an
essentially bounded coefficient field {lean}`N`. Suppose that their ends match: read along the end
lift $`\varphi(s, t) = \exp(2\pi (s + i t))`, the coefficient field of $`D` converges to $`G(t)` as
$`s \to +\infty`, and $`N(s, t)` converges to $`G(t)` as $`s \to -\infty`, uniformly in $`t`. Let
$`\iota_1 : S_1 \to L^2(\mathbb{C})` and $`\iota_2 : S_2 \to L^2` be bounded linear maps, the
sections $`\iota_2 \sigma_2` vanishing for $`s < -T`, and suppose that the kernels $`E_1` and $`E_2`
of the stabilized operators $`(\xi, \sigma) \mapsto D \xi + \iota_1 \sigma` and
$`(\xi, \sigma) \mapsto D_N \xi + \iota_2 \sigma` are finite-dimensional.

Then for every bound {lean}`B` and every bound {lean}`C` there are $`\delta > 0` and $`R_0` such
that for every $`R \ge R_0` and every first-order operator $`D'` on the plane whose coefficient
field $`M'` is bounded by {lean}`B`, is within $`\delta` of {lean}`M` where the height
$`\log \|w\| / 2\pi` is below $`R`, and, read along $`\varphi`, is within $`\delta` of the translate
$`N(s - 2R, t)` where $`s \ge R`, almost everywhere, the gluing map $`E_1 \times E_2 \to E'`
({name}`TauCeti.ConformalBandChart.endGluingKerMap`) along the far-end transfer
{name}`TauCeti.Floer.PSSPlane.farEndTransfer`, into the kernel $`E'` of the stabilized operator
$`(\xi, \sigma_1, \sigma_2) \mapsto D' \xi + j_R (\sigma_1, \sigma_2)`, along any right inverse of
norm at most {lean}`C`, is injective. Right inverses bounded independently of $`R` exist when the
stabilized pieces are onto
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Gluing")}`TauCeti.Floer.PSSPlane.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`).
-/
theorem exists_forall_ge_forall_endGluingKerMap_injective
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict (univ : Set (ℝ × ℝ))))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (realChart positive.cylindricalEndLift (s, t))).comp
      (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ)))}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    [FiniteDimensional ℝ (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ (((jetOperator 2 stripMeasure N).comp
      (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker]
    (B C : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict (univ : Set (ℝ × ℝ))) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
        (endLiftCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (realChart positive.cylindricalEndLift ζ)).comp
            (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∀ (Q : Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
          ConformalSobolev.H1 V univ cylindricalWeight × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ)))
          M').comp (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
            (endLiftBandChart.endGluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → Function.Injective (endLiftBandChart.endGluingKerMap farEndTransfer M N hQ) := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V)
  simpa only [endLiftBandChart_chart, endLiftBandChart_bandCoord, endBandCoord_apply] using
    endLiftBandChart.exists_forall_ge_forall_endGluingKerMap_injective
      coe_farEndTransfer (memLp_transferCoeff_endCutoff 1) (hτ 1)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      (fun _ hζ ↦ one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight (by linarith)) hM hN
      (by simpa only [endLiftBandChart_chart] using hMG) hNG hι₂ B C

variable [CompleteSpace W] in
/-- *The kernel of an operator glued into the end of a PSS plane contains a copy of the kernels of
the pieces.* Under the hypotheses of
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Gluing")}`TauCeti.Floer.PSSPlane.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`,
suppose that the kernels $`E_1` and $`E_2` of the stabilized operators of the plane and of the
cylinder are finite-dimensional. Then for every bound {lean}`B` there are $`\delta > 0` and $`R_0`
such that for every $`R \ge R_0` and every $`D'` as there whose stabilized operator
$`(\xi, \sigma_1, \sigma_2) \mapsto D' \xi + j_R (\sigma_1, \sigma_2)` has a finite-dimensional
kernel $`E'`, $`\dim E_1 + \dim E_2 \le \dim E'`: the gluing map along a right inverse bounded
independently of $`R` is injective
({name}`TauCeti.Floer.PSSPlane.exists_forall_ge_forall_endGluingKerMap_injective`). -/
theorem exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict (univ : Set (ℝ × ℝ))))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (realChart positive.cylindricalEndLift (s, t))).comp
      (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict (univ : Set (ℝ × ℝ)))}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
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
      (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker]
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict (univ : Set (ℝ × ℝ))) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
        (endLiftCoord z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (realChart positive.cylindricalEndLift ζ)).comp
            (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      FiniteDimensional ℝ (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M').comp
        (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
          (endLiftBandChart.endGluedStabilizer ι₁ ι₂ R)).ker →
      Module.finrank ℝ (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
          (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod ι₁).ker +
        Module.finrank ℝ (((jetOperator 2 stripMeasure N).comp
          (CylinderSobolev.H1 V).subtypeL).coprod ι₂).ker ≤
      Module.finrank ℝ (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M').comp
        (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
          (endLiftBandChart.endGluedStabilizer ι₁ ι₂ R)).ker := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_endCutoff_le (V := V)
  simpa only [endLiftBandChart_chart, endLiftBandChart_bandCoord, endBandCoord_apply] using
    endLiftBandChart.exists_forall_ge_finrank_add_finrank_le_finrank_ker_endGluing
      coe_farEndTransfer (memLp_transferCoeff_endCutoff 1) (hτ 1)
      (fun _ hζ ↦ transferCoeff_endCutoff_of_add_one_le hζ)
      (fun _ hζ ↦ one_le_endLiftBandChart_scale_mul_sqrt_cylindricalWeight (by linarith)) hM hN
      (by simpa only [endLiftBandChart_chart] using hMG) hNG hι₂ hQ₁ hQ₂ B

end TauCeti.Floer.PSSPlane
