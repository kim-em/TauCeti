/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Index
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Cylinder

set_option doc.verso true

/-!
# Gluing a cylinder operator into the input end of an operator on the capped surface

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at $`0`, whose domain is the capped surface
$`\mathbb{C} \setminus \{1\}` ({name}`TauCeti.Floer.cappedDomain`) with the cylindrical weight
$`\rho` ({name}`TauCeti.Floer.cappedCylindricalWeight`). At the boundary of its one-dimensional
moduli spaces a member $`u` breaks off a Floer cylinder $`v` at the input end at $`1`. Gluing
reverses the breaking by a Newton iteration starting from a pre-glued map, whose linear input is a
right inverse of the linearized operator along the pre-glued map, bounded independently of the neck
length, and whose moduli count needs the index of that operator and the identification of its
kernel. This file proves these linear statements for first-order operators on the capped surface
into whose input end the operator of a cylinder is glued.

The operator $`D` of the capped surface is realized from
$`W^{1,2}_0(\mathbb{C} \setminus \{1\}, V)` to $`L^2(\mathbb{C} \setminus \{1\}, W)` through an
essentially bounded coefficient field $`M` on the conformal jets of $`\rho`, as for
{name}`TauCeti.SymplecticForm.floerConformalSobolevOperator`, and the operator $`D_N` of the
cylinder from $`W^{1,2}(\mathbb{R} \times S^1, V)` to $`L^2` through an essentially bounded
coefficient field $`N` ({name}`TauCeti.jetOperator`). Their ends match: read along the positive end
chart $`\varphi'_1` of the end at $`1` ({name}`TauCeti.Floer.positiveEndChart`) with the jet
coefficient of the transfer along the band chart of the capped surface
({name}`TauCeti.ConformalBandChart.transferCoeff` for {name}`TauCeti.Floer.cappedBandChart`), the
coefficient field of $`D` converges to $`G(t)` as the height $`s \to +\infty`, and $`N(s, t)`
converges to $`G(t)` as $`s \to -\infty`, uniformly in $`t`. A first-order operator $`D'` on the
capped surface is _glued along the neck $`R`_ when its coefficient field is close to $`M` below
the height $`R` of the end at $`1` and, read along $`\varphi'_1`, to the translated cylinder field
$`N(s - 2R, t)` beyond it.

* *The far-end transfer.* Sections of the cylinder are moved to the capped surface by the
  transfer along $`\varphi'_1` with the end cutoff of the end at $`1` at the height $`1`
  ({name}`TauCeti.Floer.endCutoff`), which vanishes below the height $`0` and is $`1` beyond the
  height $`2` ({name}`TauCeti.Floer.cappedFarEndTransfer`). Its jet coefficient is bounded,
  uniformly in the height of the cutoff, since the conformal scale $`r = 2\pi |w - 1|` of the
  chart satisfies $`r \sqrt{\rho} \le 8\pi`
  ({name}`TauCeti.Floer.cappedBandChart_scale_mul_sqrt_le`) and $`|w - 1| \, \|d\beta\|` is
  bounded for the end cutoffs $`\beta`
  ({name}`TauCeti.Floer.exists_endCutoff_bound`). Beyond the height $`2` it is the jet coefficient
  of the transfer with the cutoff $`1`
  ({name}`TauCeti.Floer.transferCoeff_cappedBandChart_endCutoff_of_add_one_le`).
* *Right inverses.* If the pieces, or their stabilized operators, have bounded right inverses,
  then so do the glued operators, with a bound independent of $`R`
  ({forward}`TauCeti.Floer.exists_forall_ge_exists_rightInverse_coprod_jetOperator_cappedEndGluing`,
  {forward}`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_cappedEndGluing`).
* *The kernel.* If $`D` and $`D_N` have bounded right inverses and finite-dimensional kernels,
  then for every long neck and every right inverse $`Q` of a glued operator $`D'` of bounded
  norm, the pregluing of the kernels of $`D` and $`D_N` followed by the projection
  $`p \mapsto p - Q(D' p)` is a bijection $`\ker D \times \ker D_N \simeq \ker D'`
  ({forward}`exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective_cappedEndGluing`).
* *The index.* If $`D` and $`D_N` are Fredholm, every operator glued along a long neck is
  Fredholm with
  $`\operatorname{ind} D' = \operatorname{ind} D + \operatorname{ind} D_N`
  ({forward}`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_cappedEndGluing_eq`).
  Here the chart leaves every compact subset of the capped surface as $`s \to +\infty`
  ({name}`TauCeti.Floer.exists_forall_le_fst_cappedBandChart_chart_notMem`) and
  $`r \sqrt{\rho} \ge 1` ({name}`TauCeti.Floer.one_le_cappedBandChart_scale_mul_sqrt`).

These are the gluing theorems for a cylinder glued into the end of any domain with a conformal band
chart,
{name}`TauCeti.ConformalBandChart.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`
and
{name}`TauCeti.ConformalBandChart.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`,
for the band chart {name}`TauCeti.Floer.cappedBandChart`. They are the counterparts for the capped
surface of the gluing theorems at an end of the pair of pants
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing")}`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.Index")}`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`)
and at the end of a PSS plane
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Gluing")}`TauCeti.Floer.PSSPlane.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`).

## Main results

* {forward}`TauCeti.Floer.exists_forall_ge_exists_rightInverse_coprod_jetOperator_cappedEndGluing`:
  the stabilized operators glued from an operator on the capped surface and a cylinder operator
  have right inverses bounded independently of the neck length.
* {forward}`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_cappedEndGluing`: the
  same without stabilizers, for pieces with right inverses.
* {forward}`exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective_cappedEndGluing`:
  the kernel of an operator glued from onto pieces along a long neck is glued from their kernels.
* {forward}`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_cappedEndGluing_eq`:
  an operator glued from Fredholm pieces along a long neck is Fredholm, of index
  $`\operatorname{ind} D + \operatorname{ind} D_N`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Section 3.1
  (stabilizing a Fredholm operator) and Chapter 10 (uniformly bounded right inverses of glued
  Cauchy–Riemann operators).
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal

namespace TauCeti.Floer

open StripSobolev

/-! ### Gluing at the input end -/

section Gluing

variable {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]

/-- *Gluing a stabilized cylinder operator into the input end of a stabilized operator on the capped
surface.* Let $`D` be a first-order operator on the capped surface $`\mathbb{C} \setminus \{1\}`,
realized from $`W^{1,2}_0(\mathbb{C} \setminus \{1\}, V)` to $`L^2(\mathbb{C} \setminus \{1\}, W)`
through an essentially bounded coefficient field {lean}`M` on the conformal jets of the cylindrical
weight $`\rho` of the capped surface, and let $`D_N` be a first-order operator on the cylinder
$`\mathbb{R} \times S^1` with an essentially bounded coefficient field {lean}`N`. Suppose that their
ends match at the end at $`1`: read along the positive end chart $`\varphi'_1` with the jet
coefficient of the transfer, the coefficient field of $`D` converges to $`G(t)` as $`s \to +\infty`,
and $`N(s, t)` converges to $`G(t)` as $`s \to -\infty`, uniformly in $`t`. Let
$`\iota_1 : S_1 \to L^2(\mathbb{C} \setminus \{1\})` and $`\iota_2 : S_2 \to L^2` be bounded linear
maps, the sections $`\iota_2 \sigma_2` vanishing for $`s < -T`, and suppose that the stabilized
operators $`(\xi, \sigma) \mapsto D \xi + \iota_1 \sigma` and
$`(\xi, \sigma) \mapsto D_N \xi + \iota_2 \sigma` have bounded linear right inverses {lean}`Q₁` and
{lean}`Q₂`.

Then for every bound {lean}`B` there are $`\delta > 0`, $`R_0` and $`C` such that for every
$`R \ge R_0` and every first-order operator $`D'` on the capped surface whose coefficient field
$`M'` is bounded by {lean}`B`, is within $`\delta` of {lean}`M` where the height $`s` of the end at
$`1` is below $`R`, and, read along $`\varphi'_1`, is within $`\delta` of the translate
$`N(s - 2R, t)` where $`s \ge R`, almost everywhere, the stabilized operator
$`(\xi, \sigma_1, \sigma_2) \mapsto D' \xi + j_R (\sigma_1, \sigma_2)` with the glued stabilizer
$`j_R (\sigma_1, \sigma_2) = \iota_1 \sigma_1 + (\iota_2 \sigma_2)(\cdot - 2R, \cdot)`
({name}`TauCeti.ConformalBandChart.endGluedStabilizer`) has a bounded linear right inverse of norm
at most $`C`. -/
theorem exists_forall_ge_exists_rightInverse_coprod_jetOperator_cappedEndGluing
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict cappedDomain))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart one (s, t))).comp
      (cappedBandChart.transferCoeff cappedCylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict cappedDomain)}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict cappedDomain) →L[ℝ]
      ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict cappedDomain) M).comp
      (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).coprod ι₁).comp Q₁ =
        ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict cappedDomain) →
      (∀ᵐ z ∂(volume.restrict cappedDomain), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict cappedDomain),
        (positiveEndCoord one z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart one ζ)).comp
            (cappedBandChart.transferCoeff cappedCylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ Q : Lp W 2 (volume.restrict cappedDomain) →L[ℝ]
          ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight × (S₁ × S₂),
        (((jetOperator 2 (volume.restrict cappedDomain) M').comp
          (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).coprod
            (cappedBandChart.endGluedStabilizer ι₁ ι₂ R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_cappedBandChart_endCutoff_le (V := V)
  simpa only [cappedBandChart_chart, cappedBandChart_bandCoord, endBandCoord_apply] using
    cappedBandChart.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing
      coe_cappedFarEndTransfer (memLp_transferCoeff_cappedBandChart_endCutoff le_rfl)
      (hτ 1 le_rfl) (fun _ hζ ↦ transferCoeff_cappedBandChart_endCutoff_of_add_one_le hζ) hM hN
      (by simpa only [cappedBandChart_chart] using hMG) hNG hι₂ hQ₁ hQ₂ B

/-- *Gluing a cylinder operator into the input end of an operator on the capped surface.* Let $`D`
be a first-order operator on the capped surface $`\mathbb{C} \setminus \{1\}`, realized from
$`W^{1,2}_0(\mathbb{C} \setminus \{1\}, V)` to $`L^2(\mathbb{C} \setminus \{1\}, W)` through an
essentially bounded coefficient field {lean}`M` on the conformal jets of the cylindrical weight of
the capped surface, and let $`D_N` be a first-order operator on the cylinder
$`\mathbb{R} \times S^1` with an essentially bounded coefficient field {lean}`N`. Suppose that their
ends match at the end at $`1`: read along the positive end chart $`\varphi'_1` with the jet
coefficient of the transfer, the coefficient field of $`D` converges to $`G(t)` as $`s \to +\infty`,
and $`N(s, t)` converges to $`G(t)` as $`s \to -\infty`, uniformly in $`t`. Suppose that $`D` and
$`D_N` have bounded linear right inverses {lean}`Q₁` and {lean}`Q₂`.

Then for every bound {lean}`B` there are $`\delta > 0`, $`R_0` and $`C` such that for every
$`R \ge R_0`, every first-order operator $`D'` on the capped surface whose coefficient field $`M'`
is bounded by {lean}`B`, is within $`\delta` of {lean}`M` where the height $`s` of the end at $`1`
is below $`R`, and, read along $`\varphi'_1`, is within $`\delta` of the translate $`N(s - 2R, t)`
where $`s \ge R`, almost everywhere, has a bounded linear right inverse of norm at most $`C`. So the
operators obtained by gluing the cylinder into the input end of the capped surface along a neck of
length $`2R` have right inverses bounded independently of $`R`. This is the case of zero stabilizers
in {name}`TauCeti.Floer.exists_forall_ge_exists_rightInverse_coprod_jetOperator_cappedEndGluing`. -/
theorem exists_forall_ge_exists_rightInverse_jetOperator_cappedEndGluing
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict cappedDomain))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart one (s, t))).comp
      (cappedBandChart.transferCoeff cappedCylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {Q₁ : Lp W 2 (volume.restrict cappedDomain) →L[ℝ]
      ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight}
    (hQ₁ : ((jetOperator 2 (volume.restrict cappedDomain) M).comp
      (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).comp Q₁ =
        ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V}
    (hQ₂ : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict cappedDomain) →
      (∀ᵐ z ∂(volume.restrict cappedDomain), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict cappedDomain),
        (positiveEndCoord one z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart one ζ)).comp
            (cappedBandChart.transferCoeff cappedCylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ Q : Lp W 2 (volume.restrict cappedDomain) →L[ℝ]
          ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight,
        ((jetOperator 2 (volume.restrict cappedDomain) M').comp
          (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_cappedBandChart_endCutoff_le (V := V)
  simpa only [cappedBandChart_chart, cappedBandChart_bandCoord, endBandCoord_apply] using
    cappedBandChart.exists_forall_ge_exists_rightInverse_jetOperator_endGluing
      coe_cappedFarEndTransfer (memLp_transferCoeff_cappedBandChart_endCutoff le_rfl)
      (hτ 1 le_rfl) (fun _ hζ ↦ transferCoeff_cappedBandChart_endCutoff_of_add_one_le hζ) hM hN
      (by simpa only [cappedBandChart_chart] using hMG) hNG hQ₁ hQ₂ B

/-- *The gluing isomorphism of the kernels at the input end of the capped surface.* Let $`D` and
$`D_N` be as in
{name}`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_cappedEndGluing`, onto with
right inverses {lean}`Q₁` and {lean}`Q₂` and with finite-dimensional kernels, as for regular pieces.
Then for every bound {lean}`B` and every bound {lean}`C` there are $`\delta > 0` and $`R_0` such
that for every $`R \ge R_0`, every operator $`D'` glued along the neck $`R` as there, with
coefficient field bounded by {lean}`B`, and every right inverse $`Q` of $`D'` with $`\|Q\| \le C`,
the map sending $`(\xi_1, \xi_2) \in \ker D \times \ker D_N` to $`p - Q(D'(p))`, for the pregluing
$`p = \xi_1 + \operatorname{transfer}(\beta_R \xi_2(\cdot - 2R, \cdot))`
({name}`TauCeti.ConformalBandChart.endPreglue` along the far-end transfer
{name}`TauCeti.Floer.cappedFarEndTransfer`, with the zero stabilizers on {name}`Unit`), is a
bijection onto $`\ker D'`. -/
theorem exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective_cappedEndGluing
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict cappedDomain))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart one (s, t))).comp
      (cappedBandChart.transferCoeff cappedCylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {Q₁ : Lp W 2 (volume.restrict cappedDomain) →L[ℝ]
      ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight}
    (hQ₁ : ((jetOperator 2 (volume.restrict cappedDomain) M).comp
      (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).comp Q₁ =
        ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V}
    (hQ₂ : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict cappedDomain) M).comp
      (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker]
    (B C : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict cappedDomain) →
      (∀ᵐ z ∂(volume.restrict cappedDomain), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict cappedDomain),
        (positiveEndCoord one z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart one ζ)).comp
            (cappedBandChart.transferCoeff cappedCylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∀ (Q : Lp W 2 (volume.restrict cappedDomain) →L[ℝ]
          ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight)
        (hQ : Function.RightInverse Q
          ((jetOperator 2 (volume.restrict cappedDomain) M').comp
          (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL)),
        ‖Q‖ ≤ C →
        Function.Bijective fun k :
            ((jetOperator 2 (volume.restrict cappedDomain) M).comp
            (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).ker ×
            ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker ↦
          ((jetOperator 2 (volume.restrict cappedDomain) M').comp
            (ConformalSobolev.H1 V cappedDomain
              cappedCylindricalWeight).subtypeL).projKerOfRightInverse Q hQ
              (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) cappedFarEndTransfer R
                (((k.1 : _), ()), ((k.2 : _), ()))).1 := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_cappedBandChart_endCutoff_le (V := V)
  simpa only [cappedBandChart_chart, cappedBandChart_bandCoord, endBandCoord_apply] using
    cappedBandChart.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective (a := 2)
      measurable_cappedCylindricalWeight (cappedBandChart_chart ▸ contDiff_positiveEndChart one 2)
      (fun _ ↦ exists_forall_le_fst_cappedBandChart_chart_notMem) coe_cappedFarEndTransfer
      (memLp_transferCoeff_cappedBandChart_endCutoff le_rfl) (hτ 1 le_rfl)
      (fun _ hζ ↦ transferCoeff_cappedBandChart_endCutoff_of_add_one_le (by linarith))
      (fun ζ _ ↦ one_le_cappedBandChart_scale_mul_sqrt ζ) hM hN
      (by simpa only [cappedBandChart_chart] using hMG) hNG hQ₁ hQ₂ B C

/-- *Index additivity for a cylinder glued into the input end of the capped surface.* Let $`D` be a
first-order operator on the capped surface $`\mathbb{C} \setminus \{1\}`, from
$`W^{1,2}_0(\mathbb{C} \setminus \{1\}, V)` to $`L^2(\mathbb{C} \setminus \{1\}, W)`, with an
essentially bounded coefficient field {lean}`M` on the conformal jets of the cylindrical weight of
the capped surface, and $`D_N` a first-order operator on the cylinder $`\mathbb{R} \times S^1`, from
$`W^{1,2}` to $`L^2`, with an essentially bounded coefficient field {lean}`N`, whose ends match at
the end at $`1`: read along the positive end chart $`\varphi'_1` with the jet coefficient of the
transfer, the coefficient field of $`D` converges to $`G(t)` as $`s \to +\infty`, and $`N(s, t)`
converges to $`G(t)` as $`s \to -\infty`, uniformly in $`t`. Suppose that $`D` and $`D_N` are
Fredholm.

Then for every bound {lean}`B` there are $`\delta > 0` and $`R_0` such that for every $`R \ge R_0`
and every first-order operator $`D'` on the capped surface whose coefficient field $`M'` is bounded
by {lean}`B`, is within $`\delta` of {lean}`M` where the height of the end at $`1` is below $`R`,
and, read along $`\varphi'_1`, is within $`\delta` of the translate $`N(s - 2R, t)` where
$`s \ge R`, almost everywhere, $`D'` is Fredholm and
$`\operatorname{ind}(D') = \operatorname{ind}(D) + \operatorname{ind}(D_N)`. -/
theorem exists_forall_ge_isFredholm_and_index_jetOperator_cappedEndGluing_eq [CompleteSpace V]
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict cappedDomain))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart one (s, t))).comp
      (cappedBandChart.transferCoeff cappedCylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    (hD : ((jetOperator 2 (volume.restrict cappedDomain) M).comp
      (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).IsFredholm)
    (hDN : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).IsFredholm)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict cappedDomain) →
      (∀ᵐ z ∂(volume.restrict cappedDomain), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict cappedDomain),
        (positiveEndCoord one z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart one ζ)).comp
            (cappedBandChart.transferCoeff cappedCylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ((jetOperator 2 (volume.restrict cappedDomain) M').comp
        (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).IsFredholm ∧
      ((jetOperator 2 (volume.restrict cappedDomain) M').comp
        (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).index =
        ((jetOperator 2 (volume.restrict cappedDomain) M).comp
          (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).index +
        ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).index := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_cappedBandChart_endCutoff_le (V := V)
  simpa only [cappedBandChart_chart, cappedBandChart_bandCoord, endBandCoord_apply] using
    cappedBandChart.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq (a := 2)
      measurable_cappedCylindricalWeight (cappedBandChart_chart ▸ contDiff_positiveEndChart one 2)
      (fun _ ↦ exists_forall_le_fst_cappedBandChart_chart_notMem) coe_cappedFarEndTransfer
      (memLp_transferCoeff_cappedBandChart_endCutoff le_rfl) (hτ 1 le_rfl)
      (fun _ hζ ↦ transferCoeff_cappedBandChart_endCutoff_of_add_one_le (by linarith))
      (fun ζ _ ↦ one_le_cappedBandChart_scale_mul_sqrt ζ) hM hN
      (by simpa only [cappedBandChart_chart] using hMG) hNG hD hDN B

end Gluing

end TauCeti.Floer
